# frozen_string_literal: true
require_relative "gen_audit"
require_relative "gen_trim_counterexample"

module RailsFormal
  module GenNestedLaw
    module_function

    def propose(samples)
      require_relative "gen_opencode"
      prompt = <<~PROMPT
        No tools. Infer a simple integer predicate from [inputs, boolean] examples.
        Return ONLY raw JSON. Prefer [intercept, slope0, ...] for a linear score >= 0.
        For equality or products use {"eq":[terms]} for score = 0 or {"ge":[terms]} for score >= 0.
        Each term is [coefficient, zero-based input index, ...] multiplying the indexed values.
        Combine predicates using {"and":[predicate,...]} or {"or":[predicate,...]} (2-8 children).
        Sum all terms. [2] means constant 2, [3,0,0] means 3 times the first input squared.
        Use 1-32 terms of degree at most 4, integer coefficients of magnitude <= 1000000.
        Check every example before answering. Examples: #{JSON.generate(samples)}
      PROMPT
      parts = GenOpencode.new.invoke(prompt).lines.filter_map do |line|
        event = JSON.parse(line)
        raise ArgumentError unless Hash === event && !%w[tool_use error].include?(event["type"])
        event.dig("part", "text") if event["type"] == "text"
      end
      JSON.parse(parts.join)
    end

    def infer(rows, certificates, dir)
      statuses = rows.each_with_index.filter_map do |row,id|
        next unless row["samples"]
        next "unknown" unless row.dig("observation_check","status") == "proved"
        row["law"] = refine(certificates.fetch(id),row.fetch("samples"),row.fetch("captures").size+1,dir,id)
        row["law"]["status"]
      end
      return "blocked" if statuses.include?("blocked")
      !statuses.empty? && statuses.all?("proved") ? "proved" : "unknown"
    end

    def witness(samples, source, dir, id)
      # Cover adjacent boundary points before spending the budget on distant probes.
      seeds = samples.map(&:first).uniq.sort
      limit = GenTrimCounterexample::LIMIT
      seen = seeds.to_h { |seed| [seed,true] }
      vectors = []
      seeds.each do |seed|
        seed.each_index do |i|
          [-1,1].each do |delta|
            v = seed.dup
            v[i] += delta
            next if seen[v]
            seen[v] = true
            vectors << v
            break if vectors.size == limit
          end
          break if vectors.size == limit
        end
        break if vectors.size == limit
      end
      if vectors.size < limit
        extra = GenTrimCounterexample.probes(seeds.map { |v| {"inputs"=>v} },nil)
        vectors.concat(extra.reject { |v| seen[v] }.take(limit-vectors.size))
      end
      # Scaling can separate polynomial fits from order relations beyond a local boundary.
      scaled = seeds.first(limit).map { |seed| seed.map { |v| 2*v } }.uniq - seeds
      near = vectors.take(2*limit/3)
      vectors = (near + scaled + vectors).uniq.take(limit)
      check_vectors(vectors,source,dir,id)
    end

    # A dormant model guard may intersect a candidate boundary far from any
    # observation. Literals are probe hints only, never new observations.
    def model_boundary_vectors(text,samples,candidate,limit)
      return [] if samples.empty? || limit <= 0
      model = text.partition("theorem nestedMatcherTranslation").last.partition(":= by").first
      hints = model.scan(/\((-?\d{1,128}) : Int\)/).flatten.map(&:to_i).uniq.take(limit)
      return [] if hints.empty?
      seen = samples.to_h { |inputs,_| [inputs,true] }
      points = []
      budget = limit * 8
      terms = GenLawBoundary.leaves(candidate)
      # Avoid letting an earlier exceptional branch mask all later guards.
      guards = model.scan(/\bx(\d*) = \((-?\d{1,128}) : Int\)/).map { |i,k| [i.to_i,k.to_i] }.uniq.take(limit)
      guards.select! { |i,_| i < samples.first.first.size }
      seeds = samples.map(&:first).uniq.sort_by do |seed|
        [guards.count { |i,k| seed[i] == k },seed]
      end.take(limit)
      require_relative "gen_affine_guards"
      roots = GenAffineGuards.roots(model).select { |i,_| i < seeds.first.size }
      (roots - guards).each do |axis,value|
        guards.each do |fixed,hint|
          next if fixed == axis
          point = seeds.first.dup
          point[fixed] = hint
          point[axis] = value
          next if seen[point]
          seen[point] = true
          points << point
          return points if points.size == limit
        end
      end
      indices = seeds.first.each_index.take(limit)
      probes = (guards + hints.product(indices).map(&:reverse)).uniq
      seeds.each do |seed|
        [0,-1,1].each do |offset|
          probes.each do |fixed,hint|
            base = seed.dup
            base[fixed] = hint + offset
            unless seen[base]
              seen[base] = true
              points << base
              return points if points.size == limit
            end
            terms.each do |poly|
              return points if (budget -= 1) < 0
              axes = poly.flat_map { |term| term.drop(1) }.uniq - [fixed]
              axes.each do |axis|
                step = Array.new(seed.size,0)
                step[axis] = 1
                GenLawBoundary.crossings(GenLawBoundary.along_line(poly,base,step)).each do |root|
                  [root,root-1,root+1].each do |delta|
                    point = base.dup
                    point[axis] += delta
                    next if seen[point]
                    seen[point] = true
                    points << point
                    return points if points.size == limit
                  end
                end
              end
            end
          end
        end
      end
      points
    end

    def check_vectors(vectors,source,dir,id)
      calls = vectors.map do |vector|
        values = vector.map { |value| "(#{value})" }
        [
          "nestedModel #{values.join(' ')}",
          "inferredLaw #{values.join(' ')}"
        ]
      end
      pairs = calls.map { |model, law| "(#{model}, #{law})" }.join(", ")
      search = <<~LEAN
        #eval ([#{pairs}] : List (Prod (Option Bool) Bool)).zipIdx.forM fun ((v,p),i) => do
          if let some a := v then
            if a != p then IO.println s!"WITNESS {i} {a} {p}"
      LEAN
      out, _, status, timeout = Gen05.run_lean(source + "\n" + search)
      return { "status" => "blocked" } unless status
      return { "status" => "unknown", "reason" => "search_failed" } unless status.success? && !timeout

      match = out.match(/^WITNESS (\d+) (true|false) (true|false)\r?$/)
      index, actual, predicted = match.captures[0].to_i, match.captures[1] == "true", match.captures[2] == "true" if match
      unless match && index < calls.size && actual != predicted
        return { "status" => "unknown", "reason" => "no_witness", "tested" => vectors.size }
      end

      model, law = calls.fetch(index)
      proof = <<~LEAN
        theorem inferredCounterexample :
            And (#{model} = some (#{actual} : Bool))
              (And (#{law} = (#{predicted} : Bool)) (Not (#{model} = some (#{law})))) := by
          rw [nestedMatcherTranslation]
          decide
      LEAN
      check = GenAudit.verify(dir, "inferred_counterexample_#{id}.lean", source + "\n" + proof)
      result = { "status" => check.fetch("status"), "proof" => check, "tested" => vectors.size }
      return result unless check["status"] == "proved"

      result.merge("inputs" => vectors.fetch(index), "actual" => actual, "predicted" => predicted)
    end

    def refine(text,samples,arity,dir,id)
      history = []
      working = samples.dup
      3.times do |attempt|
        begin
          coefficients = block_given? ? yield(working.dup) : propose(working)
        rescue StandardError => error
          return {"status"=>error.is_a?(SystemCallError) ? "blocked" : "unknown",
                  "reason"=>"proposal_failed","error"=>error.class.name,"history"=>history}
        end
        key = attempt.zero? ? id : "#{id}_refine_#{attempt}"
        result = check(text,working,arity,coefficients,dir,key)
        evidence = result["counterexample"]
        unless attempt < 2 && evidence && evidence["status"] == "proved"
          return result.merge("history"=>history)
        end
        history << result
        working << evidence.values_at("inputs","actual")
      end
    end

    def predicate(candidate, vars, depth = 0)
      return nil unless Array === vars &&
        vars.all? { |var| String === var && /\Ax[0-9]+\z/.match?(var) }

      if Hash === candidate && candidate.size == 1 && %w[and or].include?(candidate.keys.first)
        gate, children = candidate.first
        return nil unless depth < 3 && Array === children && children.size.between?(2,8)
        terms = children.map { |child| predicate(child,vars,depth+1) }
        return nil if terms.any?(&:nil?)
        return terms.reduce { |a,b| "(#{gate == "and" ? "And" : "Or"} #{a} #{b})" }
      end
      if Array === candidate && candidate.size == vars.size + 1
        relation = "ge"
        monomials = candidate.each_with_index.map { |c,i| i.zero? ? [c] : [c,i-1] }
      elsif Hash === candidate && candidate.size == 1
        relation, monomials = candidate.first
        return nil unless %w[eq ge].include?(relation) && Array === monomials && monomials.size.between?(1,32)
      else
        return nil
      end

      terms = monomials.map do |term|
        return nil unless Array === term && term.size.between?(1,5)
        coefficient, *indices = term
        return nil unless Integer === coefficient && coefficient.abs <= 1_000_000
        return nil unless indices.all? { |i| Integer === i && i.between?(0,vars.size-1) }
        next "(#{coefficient})" if indices.empty?
        product = indices.map { |i| vars.fetch(i) }.join(" * ")
        "((#{coefficient}) * (#{product}))"
      end
      expression = terms.join(" + ")
      relation == "eq" ? "((#{expression} : Int) = 0)" : "((#{expression} : Int) >= 0)"
    end

    def check(text,samples,arity,coefficients,dir,id)
      unknown = {"status"=>"unknown","reason"=>"invalid_law_or_observations"}
      return unknown unless Integer === arity && arity > 0
      return unknown unless Array === samples && !samples.empty?
      vars = (0...arity).map { |i| "x#{i}" }
      proposition = predicate(coefficients,vars)
      return unknown unless proposition
      binder = "(#{vars.join(" ")} : Int)"
      law = "def inferredLaw #{binder} : Bool := decide #{proposition}"
      args = vars.map { |var| "(#{var})" }.join(" ")
      instance_claims = samples.each_with_index.map do |sample, i|
        return unknown unless Array === sample && sample.size == 2
        inputs, observed = sample
        return unknown unless Array === inputs && inputs.size == arity &&
          inputs.all? { |value| Integer === value } && (observed == true || observed == false)
        input_args = inputs.map { |value| "(#{value})" }.join(" ")
        "theorem inferredInstance#{i} : inferredLaw #{input_args} = #{observed} := by\n  unfold inferredLaw\n  decide"
      end

      instance_text = text + "\n" + law + "\n" + instance_claims.join("\n") + "\n"
      instances = GenAudit.verify(dir, "inferred_instances_#{id}.lean", instance_text)
      return {"status"=>instances["status"],"instances"=>instances} unless instances["status"] == "proved"

      universal = "theorem inferredUniversal #{binder} : nestedModel #{args} = some (inferredLaw #{args}) := by\n" \
        "  rw [nestedMatcherTranslation]\n" \
        "  unfold inferredLaw\n" \
        "  apply congrArg some\n" \
        "  apply Bool.eq_iff_iff.mpr\n" \
        "  simp <;> first | omega | (simp only [Int.mul_comm, Int.mul_assoc, Int.mul_left_comm] <;> omega)\n"
      audit = GenAudit.verify(dir, "inferred_universal_#{id}.lean", instance_text + universal)
      if audit["status"] == "unknown"
        evidence = witness(samples,instance_text,dir,id)
        if evidence["reason"] == "no_witness"
          require_relative "gen_law_boundary"
          limit = GenTrimCounterexample::LIMIT
          [1,4,:coupled,:guard,:joint,:curved,:model].each do |degree|
            points = if Integer === degree
              GenLawBoundary.vectors(samples,coefficients,limit,degree: degree)
            elsif degree == :model
              model_boundary_vectors(text,samples,coefficients,limit)
            elsif degree == :curved
              GenLawBoundary.curved_vectors(samples,coefficients,limit)
            else
              GenLawBoundary.coupled_vectors(samples,coefficients,limit,guards: degree == :guard,joint: degree == :joint)
            end
            next if points.empty?
            evidence = check_vectors(points,instance_text,dir,"#{id}_boundary_#{degree}")
            audit["boundary_search"] = evidence
            break unless evidence["reason"] == "no_witness"
          end
        end
        audit["counterexample"] = evidence
        audit["status"] = "blocked" if audit["counterexample"]["status"] == "blocked"
      end
      audit.merge("instances" => instances, "coefficients" => coefficients)
    end
  end
end
