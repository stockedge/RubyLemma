# frozen_string_literal: true
require_relative "gen05"

module RailsFormal
  module GenJoint
    module_function

    def expression(node)
      op, a, b = node
      case op
      when "var" then ".var"
      when "bound" then "(.lit x#{Integer(a)})"
      when "lit" then "(.lit (#{Integer(a)} : Int))"
      when "neg", "magnitude" then "(.#{op} #{expression(a)})"
      when "fork", "minimum", "maximum", "add", "sub", "mul", "bitAnd", "bitOr", "rem", "quot"
        name = op == "fork" ? "forkJoin" : op
        "(.#{name} #{expression(a)} #{expression(b)})"
      else raise ArgumentError, "unsupported instruction"
      end
    end

    def instructions(stream)
      terms = stream.map do |op|
        if Integer === op
          ".push (#{op} : Int)"
        elsif Array === op && op.first == "bound"
          ".push x#{Integer(op.last)}"
        elsif %w[arg plus minus times minimum maximum bitAnd bitOr modulo divide negate magnitude].include?(op)
          ".#{op}"
        else
          raise ArgumentError, "invalid opcode"
        end
      end
      "[#{terms.join(', ')}]"
    end

    def check(report, additional = [])
      result = verify(report, additional)
      report["joint"] = result
      return if result["status"] == "proved"
      report["status"] = "partial" if report["status"] == "proved"
      report["issues"] << {"reason"=>"joint: #{result['reason']}"}
    end

    def verify(report, additional = [])
      require_relative "gen_app"
      groups = report.fetch("groups")
      return failure("incomplete evidence") unless report["status"] == "proved" && groups.any?
      # Reconstruct each contract before using any persisted Lean text. A
      # digest beside the saved source cannot bind it to today's predicate.
      groups = groups.map do |group|
        rows = group.fetch("expectations")
        candidate = group.fetch("candidate")
        unless group["status"] == "proved" && Hash === candidate && Array === rows && !rows.empty? &&
               rows.all? { |r| Hash === r && r["target"] == group["target"] &&
                 Array === r["input"] && r["input"].size == 1 && Integer === r["input"].first &&
                 Integer === r["actual"] && GenConstraint.holds?(r,r["actual"]) }
          return failure("current expectations do not match the observed target")
        end
        evidence = rows.map { |row| row.except("implementation") }
        proof = GenApp.prove(evidence,candidate.except("approval_status","payload_sha256"),nil)
        return failure("contract replay unavailable","blocked") if proof["status"] == "blocked"
        unless proof["status"] == "proved" && proof["candidate"] == candidate &&
               proof.fetch("lean_source") == group.fetch("lean_source") &&
               proof.fetch("lean_sha256") == group.fetch("lean_sha256")
          return failure("saved contract does not match current expectations and candidate")
        end
        group.merge(proof)
      end
      extras = []
      additional.each do |mapping|
        return failure("empty additional candidates") unless Hash === mapping && !mapping.empty?
        mapping.each do |key, proposal|
          matches = groups.select { |g| [g["target"],g["id"]].include?(key) }
          return failure("unknown or ambiguous additional target") unless matches.one? && Hash === proposal
          group = matches.first
          proof = GenApp.prove(group["expectations"].map { |r| r.except("implementation") }, proposal, nil)
          return failure("additional candidate failed its original examples") unless proof["status"] == "proved"
          extras << group.merge(proof)
        end
      end
      groups = groups + extras
      models = {}
      groups.each do |g|
        rows = g.fetch("expectations")
        bindings = rows.map { |row| row["implementation"] }.uniq
        unless g["inputs"] == ["Int"] && g["output"] == "Int" && bindings.one? && bindings.first &&
               rows.all? { |r| Integer === r["actual"] && r["input_projection"] == "arguments" }
          return failure("missing, ambiguous, or unsupported implementation for #{g['target']}")
        end
        previous = models[g["target"]]
        return failure("inconsistent target binding") if previous && previous != bindings.first
        models[g["target"]] = bindings.first
      end
      source = generate(groups, models)
      out, err, status, timeout = Gen05.run_lean(source)
      return failure("Lean unavailable", "blocked") unless status
      return failure("Lean timeout") if timeout
      unless status.success? && !out.include?("declaration uses 'sorry'")
        return failure("joint proof not established").merge("diagnostic"=>(out + err)[0,2000])
      end
      {"status"=>"proved", "scope"=>"normalized_cruby_integer_bytecode",
       "additional"=>additional, "contracts"=>groups.size, "targets"=>models.keys, "lean_source"=>source, "sha256"=>Digest::SHA256.hexdigest(source)}
    rescue ArgumentError, KeyError, TypeError, Gen08::InputError => e
      failure(e.message)
    end

    def failure(reason, status = "unknown")
      {"status"=>status, "reason"=>reason}
    end

    def generate(groups, models)
      lines = [File.read(File.expand_path("../../Rails/GenRuby.lean", __dir__), encoding: "UTF-8")]
      models.values.each_with_index do |model,i|
        lines << "-- binding #{Digest::SHA256.hexdigest(JSON.generate(model))}"
        lines << "def program#{i} : GenRuby.Expr := #{expression(model.fetch('expression'))}"
        first, second = model.fetch("instructions")
        lines << "def code#{i} (s : Bool) : List GenRuby.Op :="
        lines << "  if s then #{instructions(first)} else #{instructions(second)}"
        lines << "theorem binding#{i} (s : Bool) : code#{i} s = GenRuby.emit s program#{i} [] := by"
        lines << "  cases s <;> rfl"
        lines << "def impl#{i} : Int → Int := GenRuby.compile program#{i}"
        if model["expression"].first == "fork"
          _, a, b = model["expression"]
          tasks = "GenRuby.Finishes x (GenRuby.emit true #{expression(a)} []) [] " \
                  "(GenRuby.emit true #{expression(b)} []) []"
          lines << "theorem join_exists#{i} (x : Int) : #{tasks} (impl#{i} x) :="
          lines << "  GenRuby.join_exists #{expression(a)} #{expression(b)} x"
          lines << "theorem join_unique#{i} (x z : Int) (h : #{tasks} z) : z = impl#{i} x :="
          lines << "  GenRuby.all_interleavings #{expression(a)} #{expression(b)} x z h"
        end
      end
      claims = []
      witnesses = []
      groups.each_with_index do |g,i|
        j = models.keys.index(g.fetch("target"))
        g.fetch("expectations").each_with_index do |row,k|
          x = Integer(row.fetch("input").fetch(0))
          y = Integer(row.fetch("actual"))
          lines << "theorem runtime_agrees_#{i}_#{k} (s : Bool) :"
          lines << "    GenRuby.run (#{x} : Int) (code#{j} s) [] = some [(#{y} : Int)] := by"
          lines << "  cases s <;> decide"
        end
        lines << "namespace Contract#{i}"
        lines << g.fetch("lean_source").lines.reject { |l| l.start_with?("#print", "#check") }.join
        lines << "theorem implemented : Candidate impl#{j} := by"
        lines << "  intro x h"
        lines << "  simp [impl#{j}, program#{j}, GenRuby.compile, rule, Pre] at * <;> grind"
        lines << "theorem observed : OriginalRSpec impl#{j} := generalization_sound _ implemented"
        lines << "end Contract#{i}"
        claims << "Contract#{i}.Candidate f#{j} ∧ Contract#{i}.OriginalRSpec f#{j}"
        witnesses.concat(["Contract#{i}.implemented", "Contract#{i}.observed"])
      end
      vars = models.size.times.map { |j| "f#{j}" }
      links = models.size.times.map do |j|
        "(∀ s x, GenRuby.run x (code#{j} s) [] = some [f#{j} x])"
      end
      proofs = models.size.times.map { |j| "fun s x => by rw [binding#{j}]; exact GenRuby.bytecode_correct program#{j} s x" }
      values = models.size.times.map { |j| "impl#{j}" }
      lines << "theorem joint_realization : ∃ #{vars.join(' ')} : Int → Int,"
      lines << "    #{(links + claims).join(" ∧\n    ")} :="
      lines << "  ⟨#{(values + proofs + witnesses).join(",\n    ")}⟩"
      lines << "#print axioms joint_realization"
      lines.join("\n") + "\n"
    end
  end
end
