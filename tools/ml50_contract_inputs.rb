# frozen_string_literal: true

require_relative "ml50_profile_replay"
require "ripper"

module ML50
  module ContractInputs
    module_function

    PROFILES = { "ruby" => "rubyProfile", "go" => "goProfile", "python" => "pythonProfile",
                 "typescript" => "tsProfile" }.freeze

    # An independent syntax witness for the common integer expression grammar.
    # Ripper is separate from the adapters' Prism, Python ast and infix parsers.
    def source_term(text)
      unless /\A(?:unit|qty|[0-9()+* \t-])+\z/.match?(text) && !text.include?("--")
        raise "outside shared arithmetic syntax"
      end
      source_node(Ripper.sexp(text))
    end

    def source_node(node)
      case node
      in [:program | :paren, [child]]
        source_node(child)
      in [:@int, digits, _] if /\A(?:0|[1-9][0-9]*)\z/.match?(digits)
        "(.number #{digits})"
      in [:vcall, [:@ident, name, _]] if %w[unit qty].include?(name)
        "(.param #{name.dump})"
      in [:unary, :-@, child]
        "(.neg #{source_node(child)})"
      in [:binary, left, op, right] if %i[+ - *].include?(op)
        operation = { :+ => "add", :- => "sub", :* => "mul" }.fetch(op)
        "(.apply .#{operation} #{source_node(left)} #{source_node(right)})"
      else
        raise "unsupported integer source node"
      end
    end

    def term(node)
      fields = { "var" => %w[kind name], "lit" => %w[kind value], "bin" => %w[kind lhs op rhs],
                 "neg" => %w[expr kind] }
      raise "unexpected expression fields" unless node.keys.sort == fields.fetch(node.fetch("kind"))
      case node.fetch("kind")
      when "var"
        name = node.fetch("name")
        raise "unexpected parameter" unless %w[unit qty].include?(name)
        "(.var #{name.dump})"
      when "lit"
        n = node.fetch("value")
        raise "unexpected literal" unless n.is_a?(Integer) && n.between?(0, 32767)
        "(.lit (.int #{n}))"
      when "neg"
        "(.neg #{term(node.fetch('expr'))})"
      when "bin"
        op = node.fetch("op")
        raise "unexpected operator" unless %w[add sub mul].include?(op)
        "(.bin .#{op} #{term(node.fetch('lhs'))} #{term(node.fetch('rhs'))})"
      else
        raise "unexpected expression"
      end
    end

    def generate(contracts)
      source = +"import ML50.ContractInputs\nopen ML50 ML50.ContractInputs\n"
      rows = []
      PROFILES.each do |language, profile|
        %w[S2M M2S].each do |direction|
          id = "ML50.#{language.upcase}.#{direction}.C1"
          contract = contracts.fetch(id)
          importing = direction == "S2M"
          expected = importing ? "source_to_model" : "model_to_source"
          raise "contract mismatch" unless contract.values_at("language", "direction") == [language, expected]
          paths = contract.fetch("required_inputs")
          raise "expected one input" unless paths.size == 1
          bytes = File.binread(paths.first)
          packet = importing ? Adapters.parse_to_ir(language, bytes.strip, types: Adapters::FEE_TYPES) : JSON.parse(bytes)
          emitted = Adapters.emit_from_ir(language, packet)
          replay = Adapters.parse_to_ir(language, emitted, types: Adapters::FEE_TYPES)
          target = importing ? "policy" : "model"
          formula = importing ? "u * q + 7" : "u * q - 2 * q + 3"
          [packet, replay].each_with_index do |record, index|
            raise "language mismatch" unless record.fetch("language") == language && record.fetch("types") == Adapters::FEE_TYPES
            profile_id = Adapters.profile_for(language)
            raise "profile mismatch" unless record.fetch("profile_id") == profile_id && /\A[a-z0-9_]+\z/.match?(profile_id)
            expr = term(record.fetch("ir"))
            witness = source_term(importing && index.zero? ? bytes.strip : emitted)
            name = "fixture_#{language}_#{direction}_#{index}"
            type = "∀ (u q : Int), u.natAbs ≤ 32767 → q.natAbs ≤ 32767 → ∀ fuel : Nat, " \
                   "eval #{profile} (fuel + 4) (inputs u q) #{expr} = .ok (.int (#{formula}))"
            source << "example : #{profile}.id = #{profile_id.dump} := rfl\n"
            source << "example : IntegerImport.Source.lower #{witness} = #{expr} := rfl\n"
            source << "example : IntegerImport.Source.Safe #{profile} (fun _ => 0) (inputs 0 0) #{witness} := by\n" \
                      "  simp only [IntegerImport.Source.Safe, IntegerImport.Fits, #{profile}, intBounds]\n" \
                      "  repeat' first | apply And.intro | rfl | exact True.intro | decide\n"
            import_type = "∀ (ρ : String → Int) (env : Env), IntegerImport.Source.Safe #{profile} ρ env #{witness} → " \
                          "∀ fuel : Nat, IntegerImport.Source.depth #{witness} ≤ fuel → " \
                          "eval #{profile} fuel env #{expr} = .ok (.int (IntegerImport.Source.value ρ #{witness}))"
            source << "theorem import_#{name} : #{import_type} := " \
                      "fun ρ env => IntegerImport.sound #{profile} ρ env #{witness}\n#print axioms import_#{name}\n"
            source << "theorem #{name} : #{type} := #{target}_eval #{profile}\n#print axioms #{name}\n"
            rows << { "criterion" => id, "stage" => index.zero? ? "input" : "reparsed",
                      "input" => paths.first, "input_sha256" => Digest::SHA256.hexdigest(bytes),
                      "emitted_sha256" => Digest::SHA256.hexdigest(emitted), "packet_sha256" => record.fetch("sha256"),
                      "source_term" => witness, "import_type" => import_type, "import_theorem" => "import_#{name}",
                      "theorem" => name, "type" => type }
          end
        end
      end
      [source, rows]
    end

    def verify(source, rows)
      Tempfile.create(["contract_inputs", ".lean"]) do |file|
        file.binmode
        file.write(source)
        file.close
        output, status = Open3.capture2e("lake", "env", "lean", "-DwarningAsError=true", file.path)
        raise output.lines.first(24).join unless status.success?
        rows.each do |row|
          row["axioms"] = ProfileReplay.dependencies(output, row.fetch("theorem"))
          row["import_axioms"] = ProfileReplay.dependencies(output, row.fetch("import_theorem"))
          raise "unexpected integer import axiom closure" unless row["import_axioms"] == ["propext"]
        end
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  Dir.chdir(ML50::ProfileReplay::ROOT)
  contracts = JSON.parse(File.read("ml50/evidence_contracts.json")).fetch("criteria")
  source, rows = ML50::ContractInputs.generate(contracts)
  commit, status = Open3.capture2("git", "rev-parse", "HEAD")
  abort "missing HEAD" unless status.success? && commit.strip.match?(/\A[0-9a-f]{40}\z/)
  lean, status = Open3.capture2("lake", "env", "lean", "--version")
  abort "missing Lean" unless status.success?
  ML50::ContractInputs.verify(source, rows)
  puts JSON.pretty_generate(
    "commit" => commit.strip, "lean" => lean.strip, "ruby" => RUBY_DESCRIPTION,
    "command" => "lake build ML50.ContractInputs && ruby tools/ml50_contract_inputs.rb",
    "source_sha256" => Digest::SHA256.hexdigest(source), "observations" => rows,
    "scope" => "Integer IR for two fixed expressions, absolute inputs <= 32767 and fuel >= 4.",
    "import_scope" => "Resolved integer arithmetic AST, all variables bound to matching integers, all intermediates within profile bounds, fuel at least expression depth.",
    "safe_witness" => { "unit" => 0, "qty" => 0 },
    "tcb" => ["Lean kernel", "Ruby IR to Lean translation", "Ripper shared arithmetic syntax witness"],
    "outside_proof" => ["Native runtimes", "Parser and emitter correctness", "General import soundness", "Signed zero"],
    "release_evidence" => false
  )
end
