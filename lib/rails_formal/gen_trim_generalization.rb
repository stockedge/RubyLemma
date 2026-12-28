# frozen_string_literal: true

require_relative "gen_trim_counterexample"

module RailsFormal
  module GenTrimGeneralization
    module_function

    def propose(rows, count, feedback = [])
      require_relative "gen_opencode"
      data = rows.map { |r| r.values_at("inputs", "positive", "expected") }
      prompt = <<~PROMPT
        No tools. Infer an integer output from [inputs, equality, expected] rows.
        False equality means output must DIFFER from expected.
        Return ONLY raw JSON. For affine rules use an array of #{count} coefficient arrays.
        Each array is [intercept, slope for first integer input, ...] in input order.
        Use one array per Boolean input combination, lexicographic false before true.
        If affine rules cannot fit, use {"polynomial":[branch,...]} instead.
        Each branch is an array of monomials [coefficient, exponent for first integer input, ...].
        Example with two integer inputs: [[1,1,1],[3,0,0]] represents x*y+3 in one branch.
        For one integer x, x+c needs TWO monomials [[1,1],[c,0]], whereas [[c,1]] means c*x.
        Substitute the supplied inputs and check the output of each branch before answering.
        Include every exponent, even zero. Total degree <= 16, at most 64 monomials per branch.
        For threshold rules prefer {"piecewise":[tree,...]} over polynomial interpolation.
        Each tree is a monomial list as above or {"lt":[i,k],"then":tree,"else":tree}
        meaning integer input i (zero based, skip Boolean inputs) < integer k. Maximum depth 8.
        Example for one input x: {"piecewise":[{"lt":[0,0],"then":[[-1,1]],"else":[[1,1]]}]}.
        Prefer simple small integer coefficients. Rows: #{JSON.generate(data)}
      PROMPT
      unless feedback.empty?
        prompt += <<~RETRY
          Revise the rule. Lean proved these counterexamples [inputs, required output, incorrect prediction]:
          #{JSON.generate(feedback)}
          Satisfy every required output as well as the original rows.
        RETRY
      end
      parts = GenOpencode.new.invoke(prompt).lines.filter_map do |line|
        event = JSON.parse(line)
        raise ArgumentError unless Hash === event && !%w[tool_use error].include?(event["type"])
        event.dig("part", "text") if event["type"] == "text"
      end
      JSON.parse(parts.join)
    end

    def signature(inputs)
      inputs.map { |v| Integer === v ? :int : :bool }
    end

    def check(builder, rows, source, dir, key, opts)
      types = signature(rows.first.fetch("inputs"))
      args = builder.return_arguments(types) { |position| "a#{position}" }
      return {"status"=>"unknown", "reason"=>"signature"} unless args && types.count(:bool) <= 5 &&
        rows.all? { |r| signature(r["inputs"]) == types }
      unless opts[:trim_provider]
        return check_source(rows, source, dir, key, opts[:trim_candidate], args,
          correspondence: builder.correspondence_shape)
      end
      refine_candidates(rows, 2**types.count(:bool), opts.fetch(:trim_refinements, 0)) do |table, index|
        attempt_key = index.zero? ? key : "#{key}_retry#{index}"
        check_source(rows, source, dir, attempt_key, table, args, correspondence: builder.correspondence_shape)
      end
    rescue SystemCallError => e
      {"status"=>"blocked", "reason"=>e.class.name}
    rescue ArgumentError, JSON::ParserError, TypeError
      {"status"=>"unknown", "reason"=>"proposal_rejected"}
    end

    def refine_candidates(rows, count, limit, provider = method(:propose))
      attempts = []
      feedback = []
      stop = "limit"
      (limit + 1).times do |index|
        begin
          table = provider.call(rows, count, feedback)
        rescue SystemCallError, ArgumentError, JSON::ParserError, TypeError => e
          raise if attempts.empty?
          stop = e.is_a?(SystemCallError) ? "provider_blocked" : "proposal_rejected"
          break
        end
        if attempts.any? { |attempt| attempt["coefficients"] == table }
          stop = "repeated_candidate"
          break
        end
        result = yield(table, index)
        attempts << result
        witness = result["counterexample"]
        unless witness && witness["status"] == "proved" && witness.dig("proof","status") == "proved"
          stop = "no_proved_counterexample"
          break
        end
        break if index == limit
        entry = witness.values_at("inputs", "actual", "predicted")
        if feedback.include?(entry)
          stop = "repeated_counterexample"
          break
        end
        feedback << entry
      end
      attempts.last.merge("attempts"=>attempts, "refinement_stop"=>stop)
    end

    def polynomial_terms(table, flags, ints)
      count = 2**flags.size
      return unless Hash === table && table.keys == ["polynomial"]

      assignments = table["polynomial"]
      return unless Array === assignments && assignments.size == count

      valid = assignments.all? do |terms|
        Array === terms && terms.size.between?(1, 64) && terms.all? do |term|
          Array === term && term.size == ints.size + 1 &&
            term.all? { |n| Integer === n && n.abs.bit_length <= 256 } &&
            term.drop(1).none?(&:negative?) && term.drop(1).sum <= 16
        end
      end
      return unless valid

      assignments.map do |terms|
        terms.map do |coefficient, *powers|
          factors = ["(#{coefficient} : Int)"]
          ints.zip(powers).each { |i, power| factors.concat(["a#{i}"] * power) }
          factors.join(" * ")
        end.join(" + ")
      end
    end

    def piecewise_terms(table, flags, ints)
      return unless Hash === table && table.keys == ["piecewise"]

      assignments = table["piecewise"]
      return unless Array === assignments && assignments.size == 2**flags.size

      nodes = 0
      assignments.map do |root|
        visit = lambda do |tree, depth|
          nodes += 1
          return if nodes > 255

          if Array === tree
            polynomial_terms({"polynomial"=>[tree]}, [], ints)&.first
          elsif Hash === tree && tree.keys.sort == %w[else lt then]
            lt = tree["lt"]
            return unless Array === lt && lt.size == 2 &&
              Integer === lt[0] && lt[0].between?(0, ints.size - 1) &&
              Integer === lt[1] && lt[1].abs.bit_length <= 256 &&
              depth < 8

            left = visit.call(tree["then"], depth + 1)
            right = visit.call(tree["else"], depth + 1)
            return unless left && right

            "(if a#{ints[lt[0]]} < (#{lt[1]} : Int) then #{left} else #{right})"
          end
        end
        visit.call(root, 0)
      end.then { |terms| terms.all? ? terms : nil }
    end

    def affine_terms(table, flags, ints)
      valid = Array === table && table.size == 2**flags.size && table.all? do |coeffs|
        Array === coeffs && coeffs.size == ints.size + 1 &&
          coeffs.all? { |c| Integer === c && c.abs.bit_length <= 256 }
      end
      return unless valid

      table.map do |coeffs|
        (["(#{coeffs.first} : Int)"] + ints.zip(coeffs.drop(1)).map { |i,c| "(#{c}) * a#{i}" }).join(" + ")
      end
    end

    def check_source(rows, source, dir, key, table, args, correspondence: nil)
      types = signature(rows.first.fetch("inputs"))
      flags, ints = types.each_index.partition { |i| types[i] == :bool }
      result = {"status"=>"unknown", "scope"=>"affine_trim_model"}
      if Hash === table && table.key?("piecewise")
        result["scope"] = "piecewise_trim_model"
        terms = piecewise_terms(table, flags, ints)
      elsif Hash === table
        result["scope"] = "polynomial_trim_model"
        terms = polynomial_terms(table, flags, ints)
      else
        terms = affine_terms(table, flags, ints)
      end
      return result.merge("reason"=>"invalid_coefficients") unless terms

      flags.reverse_each do |i|
        terms = terms.each_slice(2).map { |no, yes| "(if a#{i} then #{yes} else #{no})" }
      end
      params = types.each_index.map { |i| "(a#{i} : #{types[i] == :int ? 'Int' : 'Bool'})" }.join(" ")
      names = types.each_index.map { |i| "a#{i}" }.join(" ")
      definition = "def trimPrediction #{params} : Int := #{terms.first}\n"
      domain = types.map { |type| type == :int ? "Int" : "Bool" }.push("Option Int").join(" -> ")
      examples = rows.each_with_index.map do |row, i|
        inputs = row["inputs"].map { |v| "(#{v})" }.join(" ")
        expected = "(#{row.fetch('expected')} : Int)"
        claim = row["positive"] ? "rule #{inputs} = some #{expected}" :
          "(rule #{inputs}).any (fun v => v != #{expected}) = true"
        <<~LEAN
          theorem trimInstance#{i} (rule : #{domain})
              (law : forall #{params}, rule #{names} = some (trimPrediction #{names})) :
              #{claim} := by
            rw [law]
            decide
        LEAN
      end
      result["coefficients"] = table
      result["examples"] = GenAudit.verify(dir, "trim_instances_#{key}.lean",
        "import Std\n" + definition + examples.join("\n") + "\n")
      split = flags.map { |i| "cases a#{i} <;> " }.join
      tactics = if correspondence && result["scope"] == "piecewise_trim_model"
        arity, count = correspondence
        pattern = Array.new(count, "h").reduce { |a,b| "(#{a} | #{b})" }
        <<~LEAN
          rcases trimCorrespondence #{args.take(arity).join(' ')} with #{pattern}
          all_goals
            have guard := h.1
            unfold trimReturn
            rw [h.2.2]
            conv => lhs; whnf
            simp [trimPrediction] <;> grind
        LEAN
      else
        <<~LEAN
          #{split}conv => lhs; whnf
          all_goals simp [trimPrediction] <;> (first | omega | grind)
        LEAN
      end
      universal = <<~LEAN
        #{definition}
        theorem trimGeneral #{params} : trimReturn #{args.join(' ')} = some (trimPrediction #{names}) := by
        #{tactics.gsub(/^/, "  ")}
      LEAN
      result["universal"] = GenAudit.verify(dir, "trim_general_#{key}.lean", source + "\n" + universal)
      if result.dig("universal", "status") == "unknown"
        result["counterexample"] = GenTrimCounterexample.find(rows, table, source + "\n" + definition, dir, key, args)
      end
      result
    end
  end
end
