# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "ripper"
require "tmpdir"

module RailsFormal
  # Translation validation for the Lean -> Core -> Ruby frontend/emitter path and
  # for the Ruby -> Lean -> Ruby round trip. It does not claim a proof of the
  # frontend or printer: it records the acceptance conditions, checks the
  # emitted Ruby structure and a real evaluation, rejects mutated artifacts, and
  # keeps the refinement-erasure boundary explicit.
  module FrontendEmitterValidation
    ROOT = File.expand_path("../..", __dir__)
    RUNTIME = File.join(ROOT, "LeanRuby", "Emit", "lean_runtime.rb")
    ARITHMETIC_GENERATED_METHOD = {
      in_range?: :in_range,
      differs?: :differs,
      exactly_one?: :exactly_one,
      same_text?: :same_text,
      same_flag?: :same_flag
    }.freeze
    class ValidationError < StandardError; end

    module_function

    def lean_root
      ENV["LEAN_RUBY_ROOT"] || ROOT
    end

    def lean_env
      { "PATH" => "#{File.expand_path('~/.elan/bin')}:#{ENV.fetch('PATH', '')}" }
    end

    def capture(*command, chdir: lean_root)
      Open3.capture3(lean_env, *command, chdir: chdir)
    end

    # Ruby keywords mirrored from `LeanRuby.Emit.Naming.rubyKeywords`. The
    # printer maps a keyword-shaped base to `<name>_val`.
    LEAN_RUBY_KEYWORDS = %w[
      BEGIN END alias and begin break case class def defined? do else elsif end ensure false
      for if in module next nil not or redo rescue retry return self super then true undef
      unless until when while yield __FILE__ __LINE__ __ENCODING__
    ].freeze

    # Mirror of `LeanRuby.Emit.Naming.toSnakeCase` (without the reserved-method
    # table, which is handled by suffix matching below). Keeping this in sync
    # lets structural validation recognise printer renames such as `then'` ->
    # `then_val` and `private` -> `private_fn`.
    def snake_case(name)
      output = +""
      previous_lower = false
      name.each_char do |character|
        code = character.ord
        if character == "." || character == "-" || character == " "
          output << "_"
          previous_lower = false
        elsif code >= 128
          output << "u#{code.to_s(16)}"
          previous_lower = true
        elsif character.match?(/[A-Z]/)
          output << "_" if previous_lower
          output << character.downcase
          previous_lower = false
        elsif character.match?(/[A-Za-z0-9_]/)
          output << character
          previous_lower = character.match?(/[a-z]/) ? true : false
        else
          output << "_"
          previous_lower = false
        end
      end
      base = output.split("_").reject(&:empty?).join("_")
      base = "fn" if base.empty?
      base = "m_#{base}" if base.match?(/\A[0-9]/)
      LEAN_RUBY_KEYWORDS.include?(base) ? "#{base}_val" : base
    end

    def parse_report(text)
      line_value = ->(label) { text[/^#{Regexp.escape(label)}[^:]*: (.*)$/, 1].to_s.split(", ").reject(&:empty?) }
      uncertified = []
      section = nil
      text.each_line do |line|
        section =
          if line.start_with?("Uncertified theorems")
            :uncertified
          elsif line.start_with?("Skipped declarations")
            :skipped
          elsif line.start_with?("Types with Prop invariants")
            :prop
          elsif !line.start_with?("  ")
            nil
          else
            section
          end
        next unless line.start_with?("  ")

        case section
        when :uncertified
          if (match = line.match(/^  (.+?) \(depends on (.*)\)$/))
            uncertified << { name: match[1], axioms: match[2].split(", ") }
          end
        when :skipped
          if (match = line.match(/^  (.+?): (.*)$/))
            uncertified << { name: match[1], reason: match[2], skipped: true }
          end
        end
      end
      skipped = uncertified.select { |item| item[:skipped] }.map { |item| item.reject { |key, _| key == :skipped } }
      {
        "modules" => line_value.call("Modules"),
        "exported" => line_value.call("Exported functions"),
        "helpers" => line_value.call("Lowered helpers"),
        "program_declarations" => line_value.call("Core program declarations"),
        "adts" => line_value.call("ADTs / Structures"),
        "erased_theorems" => line_value.call("Erased theorems"),
        "uncertified_theorems" => uncertified.reject { |item| item[:skipped] },
        "skipped_declarations" => skipped,
        "unenforced_prop_invariants" => line_value.call("Types with Prop invariants"),
        "unproved_semantic_obligations" => line_value.call("Unproved semantic obligations")
      }
    end

    def refinement_contract
      path = File.join(ROOT, "rails_formal", "assurance", "refinement_erasure_contract.json")
      File.file?(path) ? JSON.parse(File.read(path, encoding: "utf-8")) : {}
    end

    def program_binding(report)
      exported = report.fetch("exported")
      helpers = report.fetch("helpers")
      program = report.fetch("program_declarations")
      reported = exported + helpers
      duplicates = program.tally.select { |_name, count| count > 1 }.keys.sort
      {
        "status" => (reported.sort == program.sort && duplicates.empty? ? "passed" : "failed"),
        "reported_declaration_count" => reported.length,
        "core_program_declaration_count" => program.length,
        "duplicate_core_program_declarations" => duplicates,
        "missing_from_report" => program - reported,
        "missing_from_core_program" => reported - program
      }
    end

    # The human-readable Lean report is also an input to this independent gate.
    # Refuse truncated or reformatted output instead of treating absent sections
    # as legitimate empty inventories.
    def report_format_errors(text)
      counted_sections = {
        "Exported functions" => "exported",
        "Lowered helpers" => "helpers",
        "Core program declarations" => "program_declarations",
        "ADTs / Structures" => "adts",
        "Erased theorems" => "erased_theorems",
        "Uncertified theorems" => "uncertified_theorems",
        "Skipped declarations" => "skipped_declarations",
        "Types with Prop invariants not enforced at the Ruby boundary" => "unenforced_prop_invariants",
        "Unproved semantic obligations" => "unproved_semantic_obligations"
      }
      errors = []
      report = parse_report(text)
      counted_sections.each do |label, key|
        line = text.lines.find { |candidate| candidate.start_with?("#{label} (") }
        unless line && (match = line.match(/\A#{Regexp.escape(label)} \((\d+)\):/))
          errors << "missing or malformed #{label} section"
          next
        end
        errors << "#{label} count does not match listed names" unless match[1].to_i == report.fetch(key).length
      end
      errors << "missing Modules section" unless text.lines.any? { |line| line.start_with?("Modules:") }
      errors
    end

    def acceptance(module_name)
      output, error, status = capture("lake", "exe", "lean_ruby", "report", "--module", module_name)
      unless status.success?
        return { "module" => module_name, "status" => "rejected", "stage" => "report",
                 "error" => "#{error}#{output}".lines.first(20).join.strip }
      end

      report = parse_report(output)
      violations = []
      violations.concat(report_format_errors(output))
      binding = program_binding(report)
      violations << "exported/helper declaration inventory does not match the Core program" unless binding.fetch("status") == "passed"
      violations << "skipped declarations: #{report['skipped_declarations'].map { _1['name'] }.join(', ')}" unless report["skipped_declarations"].empty?
      violations << "uncertified theorems: #{report['uncertified_theorems'].map { _1['name'] }.join(', ')}" unless report["uncertified_theorems"].empty?
      unless report.fetch("unproved_semantic_obligations").empty?
        violations << "unproved semantic obligations: #{report.fetch('unproved_semantic_obligations').join(', ')}"
      end
      allowed = Array(refinement_contract.dig("allowed", module_name))
      unapproved = report.fetch("unenforced_prop_invariants") - allowed
      violations << "unenforced Prop invariants not in refinement contract: #{unapproved.join(', ')}" unless unapproved.empty?
      report.merge(
        "module" => module_name,
        "status" => violations.empty? ? "accepted" : "rejected",
        "acceptance_predicate" => "LeanRuby.Frontend.TranspileReport.accepted",
        "semantic_premise" => "LeanRuby.Frontend.LCNFRefinesCore",
        "program_binding_premise" => "LeanRuby.Frontend.ReportDescribesProgram",
        "program_binding" => binding,
        "semantic_composition_theorem" => "LeanRuby.Frontend.accepted_pipeline_success",
        "violations" => violations,
        "allowed_prop_invariants" => allowed,
        "unapproved_prop_invariants" => unapproved,
        "report_sha256" => Digest::SHA256.hexdigest(output)
      )
    end

    def transpile(module_name, out:, ruby_module: nil)
      args = ["lake", "exe", "lean_ruby", "transpile", "--module", module_name, "--out", out]
      args += ["--ruby-module", ruby_module] if ruby_module
      output, error, status = capture(*args)
      unless status.success? && File.file?(out)
        raise ValidationError, "transpile failed for #{module_name}: #{(error + output).lines.first(20).join.strip}"
      end

      { "module" => module_name, "status" => "emitted", "path" => out, "sha256" => Digest::SHA256.file(out).hexdigest }
    end

    def syntax_ok?(path)
      _output, _error, status = Open3.capture3(RbConfig.ruby, "-c", path)
      status.success?
    end

    def sexp_of(source)
      sexp = Ripper.sexp(source)
      raise ValidationError, "generated Ruby did not parse with Ripper" unless sexp

      sexp
    end

    def collect_defs(source)
      names = []
      walk = lambda do |node|
        next unless node.is_a?(Array)

        if node.first == :def && node[1].is_a?(Array) && node[1].first == :@ident
          names << node[1][1]
        end
        node.each { |child| walk.call(child) }
      end
      walk.call(sexp_of(source))
      names
    end

    # First-level parameter identifiers. Generated methods have only required
    # positional parameters; named locals in the body are not part of `params`.
    def def_params(def_node)
      params = def_node[2]
      return [] unless params.is_a?(Array)

      names = []
      walk = lambda do |node|
        next unless node.is_a?(Array)

        names << node[1] if node.first == :@ident
        node.each { |child| walk.call(child) }
      end
      walk.call(params)
      names
    end

    def def_body(def_node)
      def_node[3]
    end

    def positional_params(node)
      params = node[2]
      params = params[1] if params.first == :paren
      return unless params.first == :params && params.drop(2).all?(&:nil?)

      required = Array(params[1])
      return unless required.all? { |param| param.first == :@ident }

      required.map { |param| param[1] }
    end

    def parameter_reads(node, names)
      return [] unless node.is_a?(Array)
      if node.first == :var_ref && node[1].first == :@ident
        return names.include?(node[1][1]) ? [node[1][1]] : []
      end

      node.flat_map { |child| parameter_reads(child, names) }
    end

    def delegates_to_worker?(node, worker)
      names = positional_params(node)
      body = def_body(node)
      return false unless names && body.first == :bodystmt && !body[3] && !body[4]

      statements = body[1]
      # Generated guards rebind one argument at a time. Disallow unrelated
      # writes, early returns and guards that read another parameter.
      return false unless statements[0...-1].all? do |statement|
        kind, target, value = statement
        next false unless kind == :assign && target.first == :var_field && target[1].first == :@ident

        name = target[1][1]
        names.include?(name) && parameter_reads(value, names).uniq == [name]
      end
      kind, call, args = statements.last
      return false unless kind == :method_add_arg && call.first == :fcall && call[1][1] == worker
      return false unless args&.first == :arg_paren
      return names.empty? if args[1].nil?

      list = args[1]
      return false unless list.first == :args_add_block && list[2] == false && list[1].length == names.length

      list[1].zip(names).all? do |arg, name|
        arg.first == :var_ref && arg[1].first == :@ident && arg[1][1] == name
      end
    end

    def method_table(source)
      table = {}
      duplicates = []
      walk = lambda do |node|
        next unless node.is_a?(Array)

        if node.first == :def && node[1].is_a?(Array) && node[1].first == :@ident
          name = node[1][1]
          duplicates << name if table.key?(name)
          table[name] = node
        end
        node.each { |child| walk.call(child) }
      end
      walk.call(sexp_of(source))
      [table, duplicates.uniq]
    end

    # RubyAST -> generated-source structural correspondence. The printer is not
    # proved, so this validates the shape a proof would need: every exported Lean
    # function has a wrapper and a private worker with the same arity, and the
    # wrapper delegates to that worker (guards may precede the call).
    def wrapper_correspondence(source, exported:)
      table, duplicates = method_table(source)
      used = {}
      method_names = {}
      missing_wrappers = []
      missing_workers = []
      arity_mismatches = []
      not_delegating = []
      exported.each do |lean_name|
        base = snake_case(lean_name.split(".").last)
        candidates = table.keys.reject do |candidate|
          candidate.start_with?("_impl_", "_step_", "_guard_") || used.key?(candidate)
        end.select { |candidate| candidate == base || candidate.start_with?("#{base}_") }
        wrapper = candidates.find { |candidate| table.key?("_impl_#{candidate}") } || candidates.first
        if wrapper.nil?
          missing_wrappers << lean_name
          next
        end
        used[wrapper] = true
        method_names[lean_name] = wrapper
        worker = table["_impl_#{wrapper}"]
        if worker.nil?
          missing_workers << lean_name
          next
        end

        wrapper_node = table.fetch(wrapper)
        wrapper_arity = def_params(wrapper_node).length
        worker_arity = def_params(worker).length
        if wrapper_arity != worker_arity
          arity_mismatches << { "method" => wrapper, "wrapper" => wrapper_arity, "worker" => worker_arity }
        end
        not_delegating << wrapper unless positional_params(worker) && delegates_to_worker?(wrapper_node, "_impl_#{wrapper}")
      end
      {
        "duplicate_methods" => duplicates,
        "method_names" => method_names,
        "missing_wrappers" => missing_wrappers,
        "missing_workers" => missing_workers,
        "arity_mismatches" => arity_mismatches,
        "wrappers_not_delegating" => not_delegating,
        "status" => duplicates.empty? && missing_wrappers.empty? && missing_workers.empty? &&
          arity_mismatches.empty? && not_delegating.empty? ? "passed" : "failed"
      }
    end

    def structural_validation(path, exported:)
      source = File.read(path, encoding: "utf-8")
      defs = collect_defs(source)
      expected = exported.map { |name| snake_case(name.split(".").last) }
      correspondence = wrapper_correspondence(source, exported: exported)
      missing = exported.reject { |name| correspondence.fetch("method_names").key?(name) }
      {
        "status" => syntax_ok?(path) && missing.empty? && correspondence.fetch("status") == "passed" ? "passed" : "failed",
        "ruby_syntax" => syntax_ok?(path),
        "public_methods" => defs.reject { |name| name.start_with?("_impl_", "_step_", "_guard_") },
        "expected_exports" => expected,
        "missing_exports" => missing,
        "wrapper_correspondence" => correspondence,
        "sha256" => Digest::SHA256.hexdigest(source)
      }
    end

    # The printer must be a function of the `RProgram`: transpiling the same
    # module twice must produce byte-identical output. This is a determinism
    # check, not a proof that the printed text means the same as the AST.
    def printer_determinism(module_name, ruby_module: nil)
      Dir.mktmpdir("frontend-determinism") do |directory|
        first = File.join(directory, "first.rb")
        second = File.join(directory, "second.rb")
        first_report = transpile(module_name, ruby_module: ruby_module, out: first)
        second_report = transpile(module_name, ruby_module: ruby_module, out: second)
        {
          "module" => module_name,
          "status" => first_report.fetch("sha256") == second_report.fetch("sha256") ? "deterministic" : "nondeterministic",
          "first_sha256" => first_report.fetch("sha256"),
          "second_sha256" => second_report.fetch("sha256")
        }
      end
    end

    def prepare_runtime(directory)
      target = File.join(directory, "lean_runtime.rb")
      FileUtils.cp(RUNTIME, target) unless File.exist?(target)
      target
    end

    def run_vector(path, ruby_module, method_name, args)
      directory = File.dirname(File.expand_path(path))
      prepare_runtime(directory)
      script = <<~RUBY
        require "json"
        require #{File.expand_path(path).inspect}
        def decode(value)
          if value.is_a?(Hash) && value.key?("tag")
            case value.fetch("tag")
            when "some"
              raise ArgumentError, "invalid Some fields" unless value.keys.sort == %w[tag value]
              LeanRuntime::Option::Some.new(value: decode(value.fetch("value")))
            when "none"
              raise ArgumentError, "invalid None fields" unless value.keys == ["tag"]
              LeanRuntime::Option::None.new
            else
              raise ArgumentError, "unknown Option tag"
            end
          elsif value.is_a?(Array)
            value.map { |item| decode(item) }
          else
            value
          end
        end
        def encode(value)
          case value
          when LeanRuntime::Option::None then { "tag" => "none" }
          when LeanRuntime::Option::Some then { "tag" => "some", "value" => encode(value.value) }
          when Array then value.map { |item| encode(item) }
          else value
          end
        end
        mod = Object.const_get(#{ruby_module.inspect})
        result = mod.public_send(#{method_name.to_sym.inspect}, *decode(JSON.parse(ARGV.fetch(0))))
        puts JSON.generate(encode(result))
      RUBY
      output, error, status = Open3.capture3(RbConfig.ruby, "-e", script, JSON.generate(args))
      raise ValidationError, "generated Ruby failed: #{error.lines.first(12).join.strip}" unless status.success?

      JSON.parse(output)
    end

    def evaluation_matches?(path, ruby_module, method_name, args, expected)
      run_vector(path, ruby_module, method_name, args).eql?(expected)
    rescue ValidationError, JSON::ParserError
      false
    end

    def classify_failure(message)
      text = message.to_s
      return :resource_limit if text.match?(/StackDepthError|MAX_NAT_BITS|MAX_INPUT_SIZE|timeout|fuel exhausted|out of fuel/i)
      if text.match?(/Fin\b.*(?:bound|exceed)|exceeds Fin|index .*less than|negative Integer|non-negative Integer|out of domain|not in range|exceeds MAX_INPUT_SIZE/i)
        return :input_out
      end
      if text.match?(/must be (?:an? )?(?:Array \(Lean List\)|Integer \(Lean Int\)|non-negative Integer \(Lean Nat\)|valid UTF-8 String \(Lean String\)|Boolean \(Lean Bool\)|LeanRuntime::Option)|got #<|expected .* but got|type mismatch/i)
        return :type_violation
      end
      return :acceptance_violation if text.match?(/arity|passes .* arguments|unbound variable|not lowered|unknown module prefix/i)
      return :unsupported_syntax if text.match?(/higher-order|unsupported (?:syntax|construct|block|method)|not supported/i)
      return :unsupported_type if text.match?(/unsupported type/i)
      return :runtime_failure if text.match?(/RuntimeError|NoMethodError|ArgumentError|Exception|raised/i)

      :unknown
    end

    def oracle_expected(vectors)
      Dir.mktmpdir("frontend-oracle") do |directory|
        path = File.join(directory, "vectors.json")
        File.write(path, JSON.generate(vectors))
        output, error, status = capture("lake", "exe", "lean_oracle", "--input", path)
        raise ValidationError, "lean_oracle failed: #{error.lines.first(12).join.strip}" unless status.success?

        JSON.parse(output)
      end
    end

    # Emitter evaluation validation on the same finite rows used by the Lean
    # oracle (Lean runtime + evalCore + evalRuby must already agree there).
    def emitter_differential
      vectors = {
        "list_and_option" => [
          { "kind" => "nat_list", "xs" => [1, 2, 3] },
          { "kind" => "nat_list", "xs" => [] },
          { "kind" => "int_filter", "xs" => [-2, -1, 0, 1, 2] },
          { "kind" => "int_divmod", "a" => -7, "b" => 3 },
          { "kind" => "nat_divmod", "a" => 7, "b" => 3 },
          { "kind" => "nat_shr", "a" => 16, "b" => 2 },
          { "kind" => "opt_add", "opt" => 4, "y" => 5 },
          { "kind" => "opt_add", "opt" => nil, "y" => 5 },
          { "kind" => "safe_div_opt", "a" => 8, "b" => 2 },
          { "kind" => "safe_div_opt", "a" => 8, "b" => 0 },
          { "kind" => "greet", "name" => "Ada", "vip" => true },
          { "kind" => "string_size", "s" => "aé日" }
        ]
      }
      expected = oracle_expected(vectors)
      requested_kinds = vectors.fetch("list_and_option").map { |vector| vector.fetch("kind") }.tally
      oracle_rows = Array(expected["list_and_option"])
      returned_kinds = oracle_rows.map { |vector| vector["kind"] }.tally
      unless returned_kinds == requested_kinds
        return {
          "status" => "incomplete_oracle_coverage",
          "requested_vectors" => vectors.fetch("list_and_option").length,
          "returned_vectors" => oracle_rows.length,
          "requested_kind_counts" => requested_kinds,
          "returned_kind_counts" => returned_kinds,
          "mismatches" => []
        }
      end
      Dir.mktmpdir("frontend-emitter") do |directory|
        path = File.join(directory, "list_and_option.rb")
        transpile("Examples.ListAndOption", ruby_module: "ListAndOption", out: path)
        misses = []
        oracle_rows.each do |vector|
          actual =
            case vector.fetch("kind")
            when "nat_list" then run_vector(path, "ListAndOption", "sum_list", [vector.fetch("xs")])
            when "int_filter" then run_vector(path, "ListAndOption", "filter_positive", [vector.fetch("xs")])
            when "int_divmod" then run_vector(path, "ListAndOption", "int_div_mod_sum", [vector["a"], vector["b"]])
            when "nat_divmod" then run_vector(path, "ListAndOption", "nat_div_mod_sum", [vector["a"], vector["b"]])
            when "nat_shr" then run_vector(path, "ListAndOption", "nat_shift_right", [vector["a"], vector["b"]])
            when "opt_add"
              opt = vector["opt"].nil? ? { "tag" => "none" } : { "tag" => "some", "value" => vector["opt"] }
              run_vector(path, "ListAndOption", "option_add", [opt, vector["y"]])
            when "safe_div_opt"
              run_vector(path, "ListAndOption", "safe_divide_opt", [vector["a"], vector["b"]])
            when "greet" then run_vector(path, "ListAndOption", "greet_user", [vector["name"], vector["vip"]])
            when "string_size"
              [
                run_vector(path, "ListAndOption", "string_length", [vector["s"]]),
                run_vector(path, "ListAndOption", "string_byte_size", [vector["s"]])
              ]
            end
          wanted =
            case vector.fetch("kind")
            when "nat_list" then vector["sum"]
            when "int_filter" then vector["filtered"]
            when "int_divmod", "nat_divmod", "nat_shr" then vector["result"]
            when "opt_add" then vector["result"]
            when "safe_div_opt" then vector["result"]
            when "greet" then vector["result"]
            when "string_size" then [vector["length"], vector["utf8_byte_size"]]
            end
          misses << { "vector" => vector, "expected" => wanted, "actual" => actual } unless actual.eql?(wanted)
        end
        {
          "status" => misses.empty? ? "validated" : "disagree",
          "vectors" => expected.fetch("list_and_option").length,
          "mismatches" => misses
        }
      end
    end

    STANDARD_AXIOMS = %w[propext Classical.choice Quot.sound].freeze

    def proof_check(theorem: "imported_sound", module_name: "LeanRuby.RubyImport.LiftProofs",
                    expected_type: nil)
      Dir.mktmpdir("frontend-proof-check") do |directory|
        path = File.join(directory, "ProofCheck.lean")
        File.write(path, "import #{module_name}\nopen LeanRuby.RubyImport\n" \
                         "#check #{theorem}\n#print axioms #{theorem}\n")
        output, error, status = capture("lake", "env", "lean", path)
        text = "#{output}#{error}"
        check_line = text.lines.find { |line| line.include?(theorem) && line.include?(" : ") }
        signature = text.lines.drop_while { |line| !line.include?(theorem) }
                        .take_while { |line| !line.start_with?("'") }.join.strip
        theorem_present = !check_line.nil? && !text.match?(/unknown (?:identifier|constant).*#{Regexp.escape(theorem)}/i)
        axioms = text[/depends on axioms: \[(.*?)\]/m, 1]&.split(",")&.map(&:strip)
        zero_axioms = text.include?("does not depend on any axioms")
        safe = zero_axioms || (axioms && (axioms - STANDARD_AXIOMS).empty?)
        type_matches = expected_type.nil? || signature.include?(expected_type)
        {
          "status" => status.success? && safe && theorem_present && type_matches ? "verified" : "failed",
          "theorem" => "#{module_name}.#{theorem}",
          "signature" => signature,
          "expected_type" => expected_type,
          "type_matches" => type_matches,
          "theorem_present" => theorem_present,
          "axioms" => axioms || (zero_axioms ? [] : nil),
          "kernel_checked" => status.success? && safe && theorem_present,
          "output_sha256" => Digest::SHA256.hexdigest(text),
          "output" => text.lines.first(12).join.strip
        }
      end
    end

    ROUND_TRIP_THEOREMS = %w[
      readback_compile_expr
      ruby_lean_ruby_round_trip
      lean_ruby_lean_round_trip
    ].freeze

    # Kernel-check the round-trip theorem names, their types, and their axiom
    # closures. This binds the Lean side of the round trip, but it does not
    # replace the generated-source digest or the PBT vector evidence.
    def lean_round_trip_certificate(module_name: "LeanRuby.CoreToRuby.RoundTrip",
                                    theorems: ROUND_TRIP_THEOREMS)
      Dir.mktmpdir("frontend-roundtrip-certificate") do |directory|
        path = File.join(directory, "RoundTripCheck.lean")
        checks = theorems.map { |name| "#check #{name}\n#print axioms #{name}\n" }.join
        File.write(path, "import #{module_name}\nopen LeanRuby.CoreToRuby\n#{checks}")
        output, error, status = capture("lake", "env", "lean", path)
        text = "#{output}#{error}"
        rows = theorems.map do |name|
          check_line = text.lines.find { |line| line.include?(name) && line.include?(" : ") }
          axioms = text[/'[^']*#{Regexp.escape(name)}' depends on axioms: \[(.*?)\]/m, 1]&.split(",")&.map(&:strip)
          zero = text.match?(/'[^']*#{Regexp.escape(name)}' does not depend on any axioms/m)
          safe = zero || (axioms && (axioms - STANDARD_AXIOMS).empty?)
          {
            "theorem" => "#{module_name}.#{name}",
            "signature" => check_line.to_s.strip,
            "present" => !check_line.nil?,
            "axioms" => axioms || (zero ? [] : nil),
            "kernel_checked" => status.success? && !check_line.nil? && safe,
            "standard_axioms" => safe == true
          }
        end
        verified = status.success? && rows.all? { |row| row.fetch("kernel_checked") }
        {
          "status" => verified ? "verified" : "failed",
          "module" => module_name,
          "theorems" => rows,
          "source_sha256" => Digest::SHA256.hexdigest(File.read(path, encoding: "utf-8")),
          "output_sha256" => Digest::SHA256.hexdigest(text),
          "trust_boundary" => [
            "RubySem is a hand-written model of MRI.",
            "The importer validates its own reading; the printer is not proved.",
            "The atomic readback subset excludes ambiguously encoded literals/primitives and let/cases/call."
          ]
        }
      end
    end

    # Re-runs the Ruby importer on the same fixture. A successful run includes
    # the import-time `compileProg core = reading` validation, and the emitted
    # file must match the committed `ImportedExamples` module byte for byte.
    def import_regeneration(source:, rbs:, committed:)
      raise ValidationError, "missing import fixture #{source}" unless File.file?(source)
      raise ValidationError, "missing RBS #{rbs}" unless File.file?(rbs)
      raise ValidationError, "missing committed Lean #{committed}" unless File.file?(committed)

      Dir.mktmpdir("frontend-import") do |directory|
        regenerated = File.join(directory, "Regenerated.lean")
        output, error, status = capture("lake", "exe", "lean_ruby", "import-ruby",
                                        "--source", source, "--rbs", rbs, "--out", regenerated)
        unless status.success?
          return { "status" => "rejected", "error" => "#{error}#{output}".lines.first(12).join.strip }
        end
        same = File.read(regenerated, encoding: "utf-8") == File.read(committed, encoding: "utf-8")
        {
          "status" => same ? "matched" : "drifted",
          "committed_sha256" => Digest::SHA256.file(committed).hexdigest,
          "regenerated_sha256" => Digest::SHA256.file(regenerated).hexdigest
        }
      end
    end

    # The explicit round-trip contract consumed by the report and by tests.
    def round_trip_contract
      {
        "schema_version" => 1,
        "directions" => {
          "ruby_to_lean_to_ruby" => "import-ruby lowers the source, checks compileProg core = reading, then emits and runs the reading",
          "lean_to_ruby_to_lean" => "compileExpr emits Ruby AST, readbackExpr returns the atomic subset, and Lean proves readbackExpr (compileExpr e) = some e"
        },
        "common_subset" => {
          "lean_to_ruby_to_lean" => "AtomicExpr: variables, injective Int/Bool/String literals, and injective primitives with atomic leaves",
          "ruby_to_lean_to_ruby" => "the importer-accepted arithmetic fixture; the importer's acceptance check is the subset gate",
          "excluded" => [
            "Nat vs Int and unit vs erased literals (not injective in the Ruby AST)",
            "ambiguous primitives (nat/int add, mul, le, lt, eq; bool/string eq)",
            "let/cases/call readback in the Lean theorem (covered by PBT, not the kernel readback)"
          ]
        },
        "allowed_inputs" => "integer/string/bool arguments accepted by the generated runtime guards; out-of-type inputs are rejected before evaluation",
        "observations" => [
          "return value",
          "raised exception",
          "ordered effect list recorded by the fixture harness",
          "termination or an explicit resource-limit error"
        ],
        "trust_assumptions" => [
          "RubySem is a hand-written model of MRI; it is checked against real Ruby by PBT, not proved.",
          "The importer's reading is validated by compileProg core = reading; the Ruby parser is trusted.",
          "The printer is not proved; the generated source digest binds the tested artifact.",
          "Lean kernel checking covers the theorem statements and proofs, not the Ruby runtime."
        ],
        "out_of_scope" => [
          "gems, ActiveRecord, SQL, HTTP, wall-clock, randomness, threads",
          "higher-order functions and arbitrary Ruby syntax",
          "Fin/Subtype runtime witnesses not registered in the erasure contract"
        ]
      }
    end

    # Ruby -> Lean -> Ruby observation equality on the neutral arithmetic
    # fixture. The imported_sound theorem is kernel-checked and bound by source
    # digest; it is not a proof that MRI executes the original Ruby as RubySem.
    def round_trip_arithmetic(seed: 20_261_210, trials: 80)
      original = File.join(lean_root, "import_examples", "arithmetic.rb")
      rbs = File.join(lean_root, "import_examples", "arithmetic.rbs")
      proof = File.join(lean_root, "LeanRuby", "RubyImport", "LiftProofs.lean")
      committed = File.join(lean_root, "ImportedExamples", "Arithmetic.lean")
      raise ValidationError, "missing fixture #{original}" unless File.file?(original)
      raise ValidationError, "missing proof binding #{proof}" unless File.read(proof, encoding: "utf-8").include?("imported_sound")

      Dir.mktmpdir("frontend-roundtrip") do |directory|
        generated = File.join(directory, "arithmetic_rt.rb")
        emitted = transpile("ImportedExamples.Arithmetic", ruby_module: "ArithmeticRT", out: generated)
        frontend_acceptance = acceptance("ImportedExamples.Arithmetic")
        structure = structural_validation(generated, exported: frontend_acceptance.fetch("exported"))
        prepare_runtime(directory)
        require original
        require generated
        random = Random.new(seed)
        vectors = arithmetic_vectors(random, trials)
        mismatches = []
        vectors.each do |vector|
          method_name, args = vector
          generated_name = ARITHMETIC_GENERATED_METHOD.fetch(method_name, method_name)
          expected = Arithmetic.public_send(method_name, *args)
          actual = ArithmeticRT.public_send(generated_name, *args)
          mismatches << { "method" => method_name.to_s, "args" => args, "expected" => expected, "actual" => actual } unless expected.eql?(actual)
        end
        regeneration = import_regeneration(source: original, rbs: rbs, committed: committed)
        samples = vectors.first(5).map do |method_name, args|
          generated_name = ARITHMETIC_GENERATED_METHOD.fetch(method_name, method_name)
          {
            "method" => method_name.to_s,
            "args" => args,
            "expected" => Arithmetic.public_send(method_name, *args),
            "actual" => ArithmeticRT.public_send(generated_name, *args)
          }
        end
        proof_report = proof_check(theorem: "imported_sound", module_name: "LeanRuby.RubyImport.LiftProofs",
                                   expected_type: "evalRuby")
        certificate = lean_round_trip_certificate
        source_sha = Digest::SHA256.file(original).hexdigest
        imported_sha = Digest::SHA256.file(committed).hexdigest
        binding = {
          "source_sha256" => source_sha,
          "generated_sha256" => emitted.fetch("sha256"),
          "imported_lean_sha256" => imported_sha,
          "proof_file_sha256" => Digest::SHA256.file(proof).hexdigest,
          "theorem" => "LeanRuby.RubyImport.imported_sound",
          "theorem_signature" => proof_report["signature"],
          "theorem_axioms" => proof_report["axioms"],
          "round_trip_theorems" => certificate.fetch("theorems").map do |row|
            { "theorem" => row.fetch("theorem"), "axioms" => row.fetch("axioms") }
          end
        }
        binding["binding_sha256"] = Digest::SHA256.hexdigest(JSON.generate(binding.sort.to_h))
        status = if !mismatches.empty? || structure.fetch("status") != "passed" || regeneration.fetch("status") != "matched"
          "disagree"
        elsif frontend_acceptance.fetch("status") != "accepted"
          "incomplete"
        elsif proof_report.fetch("status") != "verified" || certificate.fetch("status") != "verified"
          "unproven"
        else
          "validated"
        end
        {
          "status" => status,
          "source" => original,
          "source_sha256" => source_sha,
          "generated_sha256" => emitted.fetch("sha256"),
          "observational_equivalence" => "LeanRuby.CoreToRuby.ObservationalEq",
          "round_trip_contract" => round_trip_contract,
          "structure" => structure,
          "frontend_acceptance" => frontend_acceptance,
          "import_regeneration" => regeneration,
          "proof_theorem" => "LeanRuby.RubyImport.imported_sound",
          "proof_sha256" => Digest::SHA256.file(proof).hexdigest,
          "proof_check" => proof_report,
          "round_trip_certificate" => certificate,
          "proof_binding" => binding,
          "seed" => seed,
          "vectors" => vectors.length,
          "sample_vectors" => samples,
          "mismatches" => mismatches.first(20)
        }
      end
    end

    # One artifact group for the #10 R5 neutral fixtures: arithmetic PBT,
    # branch/list/Option emitter differential, erasure boundary, and the
    # kernel-checked round-trip theorems. The seed and digests are recorded so a
    # later CI job can bind the same inputs.
    def round_trip_suite(seed: 20_261_210, trials: 20)
      arithmetic = round_trip_arithmetic(seed: seed, trials: trials)
      emitter = emitter_differential
      erasure = erasure_boundary_report
      certificate = arithmetic.fetch("round_trip_certificate")
      status = if arithmetic.fetch("status") == "validated" && emitter.fetch("status") == "validated" &&
                   erasure.fetch("status") == "accepted" && certificate.fetch("status") == "verified"
        "validated"
      else
        "incomplete"
      end
      {
        "schema_version" => 1,
        "kind" => "rails_formal_round_trip_suite",
        "status" => status,
        "seed" => seed,
        "trials" => trials,
        "contract" => round_trip_contract,
        "arithmetic" => arithmetic,
        "emitter_list_option" => emitter,
        "erasure" => erasure,
        "certificate" => certificate,
        "artifacts" => {
          "arithmetic_source_sha256" => arithmetic.fetch("source_sha256"),
          "arithmetic_generated_sha256" => arithmetic.fetch("generated_sha256"),
          "arithmetic_proof_sha256" => arithmetic.fetch("proof_sha256"),
          "certificate_source_sha256" => certificate.fetch("source_sha256")
        },
        "limitations" => [
          "PBT and finite-row checks are not universal proofs.",
          "Fin/Subtype remain unsupported by this frontend; the erasure report classifies rejection, not a runtime witness.",
          "MRI, the Ruby parser/printer, Quint, and Z3 remain trusted boundaries."
        ]
      }
    end

    def arithmetic_vectors(random, trials)
      list = []
      trials.times do
        list << [:sign, [random.rand(-100..100)]]
        list << [:distance, [random.rand(-100..100), random.rand(-100..100)]]
        list << [:clamp_percent, [random.rand(-200..200)]]
        list << [:hours_part, [random.rand(-500..500)]]
        list << [:minutes_part, [random.rand(-500..500)]]
        list << [:parity_label, [random.rand(-100..100)]]
        list << [:prefix_for, [random.rand(-30..30), ["kg", "m", ""].sample(random: random)]]
        list << [:in_range?, [random.rand(-50..50), random.rand(-50..50), random.rand(-50..50)]]
        list << [:differs?, [random.rand(-10..10), random.rand(-10..10)]]
        list << [:exactly_one?, [random.rand(2).zero?, random.rand(2).zero?]]
        list << [:shadowed, [random.rand(-50..50)]]
        list << [:describe, [random.rand(-50..50)]]
        list << [:text_size, [["", "a", "日本", "aé日"].sample(random: random)]]
        list << [:greeting, [["Ada", "Grace", ""].sample(random: random)]]
        list << [:same_text?, [["a", "b", "日"].sample(random: random), ["a", "b", "日"].sample(random: random)]]
        list << [:same_flag?, [random.rand(2).zero?, random.rand(2).zero?]]
        list << [:negated, [random.rand(-100..100)]]
        list << [:cubic, [random.rand(-20..20)]]
        list << [:unless_example, [random.rand(0..20)]]
        list << [:combined, [random.rand(-50..50)]]
      end
      list
    end

    # A guarded generated method must reject values outside the Lean type. The
    # message is classified with the same taxonomy as the frontend failures so a
    # type error is not confused with a resource limit or an unsupported feature.
    def failure_probe(path, ruby_module, method_name, args)
      value = run_vector(path, ruby_module, method_name, args)
      { "status" => "accepted", "value" => value,
        "classification" => classify_failure("").to_s }
    rescue ValidationError => error
      { "status" => "rejected", "classification" => classify_failure(error.message).to_s,
        "message" => error.message.lines.first(6).join.strip }
    end

    # Erased `Prop`/`Fin`/`Subtype` fields must not appear as runtime checks or
    # constructor fields. This checks the generated text; the contract check in
    # `refinement_erasure_report` checks that every erased invariant is listed.
    def erased_field_absence(path, forbidden:)
      source = File.read(path, encoding: "utf-8")
      present = forbidden.select { |name| source.match?(/\b#{Regexp.escape(name)}\b/) }
      {
        "status" => present.empty? ? "passed" : "failed",
        "forbidden" => forbidden,
        "present" => present,
        "sha256" => Digest::SHA256.hexdigest(source)
      }
    end

    # Machine-readable failure taxonomy. A resource limit or type violation is
    # never reported as a successful translation or an unsupported syntax.
    def failure_boundary_report
      cases = {
        "unsupported_type" => "unsupported type `Float` in verified Lean -> Ruby subset",
        "unsupported_syntax" => "higher-order function type is unsupported in verified Ruby subset",
        "acceptance_violation" => "call to `foo` passes 1 arguments, expected 2",
        "resource_limit" => "LeanRuntime::StackDepthError",
        "input_out" => "total must be a non-negative Integer (Lean Nat), got a negative Integer",
        "type_violation" => "xs must be an Array (Lean List), got #<String bytesize=10>",
        "runtime_failure" => "RuntimeError: boom"
      }
      observed = cases.to_h { |expected, message| [expected, classify_failure(message).to_s] }
      {
        "status" => observed.all? { |expected, actual| expected == actual } ? "classified" : "mismatch",
        "observed" => observed
      }
    end

    def refinement_erasure_report(contract: nil, modules: %w[Examples.EdgeCases Examples.NestedStructs])
      contract ||= refinement_contract
      reports = modules.map do |module_name|
        allowed = Array(contract.dig("allowed", module_name))
        accepted = acceptance(module_name)
        unenforced = accepted["unenforced_prop_invariants"] || []
        unapproved = unenforced - allowed
        {
          "module" => module_name,
          "unenforced_prop_invariants" => unenforced,
          "allowed" => allowed,
          "unapproved" => unapproved,
          "status" => accepted.fetch("status") == "accepted" && unapproved.empty? ? "accepted" : "rejected",
          "acceptance" => accepted
        }
      end
      {
        "modules" => reports,
        "unenforced_prop_invariants" => reports.flat_map { |report| report.fetch("unenforced_prop_invariants") },
        "unapproved" => reports.flat_map { |report| report.fetch("unapproved") },
        "status" => reports.all? { |report| report.fetch("status") == "accepted" } ? "accepted" : "rejected"
      }
    end

    # Failure classes that must remain distinct at the erasure boundary. A
    # `Fin`/`Subtype` value has no generated runtime witness in this frontend;
    # the test proves the rejection class, not a runtime check that does not
    # exist.
    def erasure_boundary_cases
      expected = {
        "nat_negative" => :input_out,
        "fin_upper_bound" => :input_out,
        "type_violation" => :type_violation,
        "unsupported_fin_type" => :unsupported_type,
        "unsupported_subtype" => :unsupported_type,
        "resource_limit" => :resource_limit,
        "unsupported_syntax" => :unsupported_syntax
      }
      messages = {
        "nat_negative" => "total must be a non-negative Integer (Lean Nat), got a negative Integer",
        "fin_upper_bound" => "index 10 exceeds Fin 10 bound",
        "type_violation" => "xs must be an Array (Lean List), got #<String bytesize=10>",
        "unsupported_fin_type" => "unsupported type `Fin 10` in verified Lean -> Ruby subset",
        "unsupported_subtype" => "unsupported type `Subtype` in verified Ruby subset",
        "resource_limit" => "LeanRuntime::StackDepthError",
        "unsupported_syntax" => "higher-order function type is unsupported in verified Ruby subset"
      }
      observed = messages.to_h { |name, message| [name, classify_failure(message).to_s] }
      wanted = expected.transform_values(&:to_s)
      {
        "status" => observed == wanted ? "classified" : "mismatch",
        "expected" => wanted,
        "observed" => observed
      }
    end

    # Erasure-boundary report. Prop invariants are checked against the existing
    # erasure contract. When the contract carries structured
    # `constraints` entries (kind prop/fin/subtype), every one must name a type,
    # an input boundary, and either a runtime guard or an approval; an
    # unregistered unenforced invariant rejects the report. Fin/Subtype without
    # such a witness remain explicitly unsupported rather than silently widened.
    def erasure_boundary_report(contract: nil, modules: %w[Examples.EdgeCases Examples.NestedStructs])
      contract ||= refinement_contract
      prop = refinement_erasure_report(contract: contract, modules: modules)
      constraints = Array(contract["constraints"])
      constraint_rows = constraints.map do |entry|
        entry = entry.is_a?(Hash) ? entry : {}
        kind = entry["kind"].to_s
        problems = []
        problems << "unknown constraint kind #{kind.inspect}" unless %w[prop fin subtype].include?(kind)
        problems << "missing type" if entry["type"].to_s.strip.empty?
        problems << "missing input boundary" if entry["input_boundary"].to_s.strip.empty?
        if %w[fin subtype].include?(kind) && entry["runtime_guard"].to_s.strip.empty? && entry["approval"].to_s.strip.empty?
          problems << "Fin/Subtype needs a runtime guard or an approval contract"
        end
        {
          "kind" => kind,
          "type" => entry["type"],
          "predicate" => entry["predicate"],
          "input_boundary" => entry["input_boundary"],
          "runtime_guard" => entry["runtime_guard"],
          "approval" => entry["approval"],
          "status" => problems.empty? ? "registered" : "rejected",
          "problems" => problems
        }
      end
      registered_types = constraint_rows.select { |row| row.fetch("status") == "registered" }.map { |row| row["type"] }
      unregistered = if constraints.empty?
        []
      else
        prop.fetch("unenforced_prop_invariants") - registered_types
      end
      boundary = erasure_boundary_cases
      rejected_constraints = constraint_rows.reject { |row| row.fetch("status") == "registered" }
      status = if prop.fetch("status") == "accepted" && boundary.fetch("status") == "classified" &&
                   unregistered.empty? && rejected_constraints.empty?
        "accepted"
      else
        "rejected"
      end
      {
        "schema_version" => 1,
        "kind" => "rails_formal_erasure_boundary",
        "status" => status,
        "prop" => prop,
        "constraints" => constraint_rows,
        "registered_types" => registered_types,
        "unregistered" => unregistered,
        "boundary_cases" => boundary,
        "problems" => (
          prop.fetch("unapproved").map { |name| "unapproved Prop invariant: #{name}" } +
          unregistered.map { |name| "unregistered erased constraint: #{name}" } +
          rejected_constraints.flat_map { |row| row.fetch("problems").map { |problem| "#{row['type']}: #{problem}" } } +
          (boundary.fetch("status") == "classified" ? [] : ["failure classes did not match"])
        ),
        "limitations" => [
          "The contract records a boundary; it does not prove that an erased invariant is enforced at runtime.",
          "Fin and Subtype remain unsupported by the frontend in this branch; out-of-range witnesses are classified, not generated.",
          "A missing or unregistered constraint rejects the module instead of widening the runtime type."
        ]
      }
    end
  end
end
