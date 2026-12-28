# frozen_string_literal: true
require_relative "gen_nested_law"

module RailsFormal
  # Proposal generation only. GenNestedLaw still proves or rejects every candidate.
  module GenBoundaryProposal
    module_function

    # This bounded search supplies a hint only. A model need not be monotone.
    def transition_distance(text,linear,inputs,actual,fixed,avoid:[])
      axes = inputs.each_index.select { |i| i != fixed && linear[i+1].abs == 1 }
      axis = (axes - avoid).first || axes.first
      return unless axis
      direction = linear[axis+1] * (actual ? -1 : 1)
      args = inputs.map { |x| "(#{x})" }
      args[axis] = "(#{args[axis]} + (#{direction}) * (d : Int))"
      query = <<~LEAN
        #eval show IO Unit from do
          let atDistance := fun (d : Nat) => nestedModel #{args.join(" ")}
          let mut lo := 0
          let mut hi := 1
          for _ in [:22] do
            if atDistance hi != some #{actual} then break
            lo := hi
            hi := hi * 2
          if atDistance hi != some #{!actual} then return
          for _ in [:22] do
            if hi <= lo + 1 then break
            let mid := (lo + hi) / 2
            match atDistance mid with
            | none => return
            | some v => if v == #{actual} then lo := mid else hi := mid
          IO.println s!"GUARD_DISTANCE {hi}"
      LEAN
      out,_,status,timeout = Gen05.run_lean(text+"\n"+query)
      return unless status&.success? && !timeout
      matches = out.scan(/^GUARD_DISTANCE ([1-9]\d{0,6})\r?$/)
      matches.first.first.to_i if matches.one?
    end

    # Equality guards on a single axis are disjoint. Keep the base rule for
    # every other input and avoid nesting another gate for each repair.
    def combine(linear,axis,rules)
      required = [linear]
      alternatives = []
      rules.sort.each do |k,shifted|
        constant = shifted.drop(1).all?(&:zero?)
        if constant ? shifted.first >= 0 : shifted.first > linear.first
          on_guard = {"eq"=>[[1,axis],[-k]]}
          alternatives << {"and"=>[on_guard,shifted]}
        else
          below = {"ge"=>[[-1,axis],[k-1]]}
          above = {"ge"=>[[1,axis],[-k-1]]}
          required << {"or"=>[below,above,shifted]}
        end
      end
      base = required.one? ? linear : {"and"=>required}
      alternatives.empty? ? base : {"or"=>[base,*alternatives]}
    end

    # The order in the translation is only a proposal hint. Lean checks the
    # intersection too, including when no observation exercises both guards.
    def ordered_candidate(linear,ordered)
      excluded = []
      arms = ordered.map do |axis,k,rule|
        match = {"eq"=>[[1,axis],[-k]]}
        arm = {"and"=>[*excluded,match,rule]}
        excluded << {"or"=>[{"ge"=>[[-1,axis],[k-1]]},{"ge"=>[[1,axis],[-k-1]]}]}
        arm
      end
      {"or"=>[*arms,{"and"=>[*excluded,linear]}]}
    end

    def equality_guards(text)
      statement = text.partition("theorem nestedMatcherTranslation").last.partition(":= by").first
      statement.scan(/\bx(\d*) = \((-?\d{1,7}) : Int\)/).map { |i,k| [i.to_i,k.to_i] }.uniq
    end

    def fits?(ordered,linear,rows)
      rows.all? do |point,expected|
        chosen = ordered.find { |index,value,_| point[index] == value }
        rule = chosen ? chosen.last : linear
        (rule.first + point.zip(rule.drop(1)).sum { |x,c| x*c } >= 0) == expected
      end
    end

    # Bezout coefficients give a step through all attainable scores while
    # keeping guarded coordinates unchanged.
    def score_step(slopes,fixed)
      direction = Array.new(slopes.size,0)
      stride = 0
      slopes.each_with_index do |c,i|
        next if fixed.include?(i) || c.zero?
        a,b = stride,c.abs
        u,v,w,z = 1,0,0,1
        until b.zero?
          q = a.div(b)
          a,b = b,a-q*b
          u,v = v,u-q*v
          w,z = z,w-q*z
        end
        direction.map! { |d| d*u }
        direction[i] = w*(c<=>0)
        stride = a
        break if stride == 1
      end
      [stride,direction] if stride.positive?
    end

    def batch(text,linear,rows,guards)
      return unless guards.size.between?(1,7)
      slopes = linear.drop(1)
      fixed = guards.map(&:first)
      return unless fixed.all? { |i| i.between?(0,slopes.size-1) }
      unit = slopes.each_index.find { |i| !fixed.include?(i) && slopes[i].abs == 1 }
      common_step = score_step(slopes,fixed)
      upper_bounds = []
      seed = slopes.each_index.map do |i|
        (0..guards.size).find { |v| !guards.include?([i,v]) }
      end
      probes = guards.each_with_index.map do |(axis,k),index|
        stride,direction = common_step || score_step(slopes,[axis])
        stride,direction = 1,Array.new(slopes.size,0) unless stride
        point = seed.dup
        point[axis] = k
        base = point.zip(slopes).sum { |x,c| x*c }
        # Earlier guards can override isolated points on this line. Round
        # down past them in descending order, including adjacent exclusions.
        excluded = guards.take(index).filter_map do |j,value|
          d = direction[j]
          next if d.zero?
          step,remainder = (value-point[j]).divmod(d)
          step if remainder.zero?
        end.uniq.sort.reverse
        upper = -(base-1_000_000).div(stride)
        upper += 1 while excluded.include?(upper)
        forward = base + upper*stride
        if forward == 1_000_000
          upper += 1
          upper += 1 while excluded.include?(upper)
        end
        upper_bounds << [forward,base + upper*stride]
        lets = ["let t := (score - (#{base})) / #{stride}"]
        excluded.each { |n| lets << "let t := if t == (#{n}) then t - 1 else t" }
        args = point.zip(direction).map do |x,d|
          d.zero? ? "(#{x})" : "((#{x}) + (#{d}) * t)"
        end
        "fun (score : Int) => #{lets.join('; ')}; nestedModel #{args.join(' ')}"
      end
      query = <<~LEAN
        #eval show IO Unit from do
          for (probe,forward,reverse) in [#{probes.zip(upper_bounds).map { |f,(a,b)| "((#{f}), (#{a} : Int), (#{b} : Int))" }.join(", ")}] do
            let mut lo : Int := -1000001
            let some low := probe lo | return
            let mut hi := if low then reverse else forward
            let some high := probe hi | return
            if low == high then
              if probe 0 != some low || probe (-1000000000000000) != some low ||
                 probe 1000000000000000 != some low then return
              IO.println s!"INTERCEPT {low}"
              continue
            for _ in [:#{(1_000_001+upper_bounds.flatten.max).bit_length}] do
              if hi <= lo + 1 then break
              let mid := (lo + hi) / 2
              match probe mid with
              | none => return
              | some v => if v == low then lo := mid else hi := mid
            if low then IO.println s!"INTERCEPT reverse {hi - 1}"
            else IO.println s!"INTERCEPT {-hi}"
      LEAN
      out,_,status,timeout = Gen05.run_lean(text+"\n"+query)
      return unless status&.success? && !timeout
      hints = out.scan(/^INTERCEPT (true|false|(?:reverse )?-?\d{1,7})\r?$/).flatten
      return unless hints.size == guards.size
      reversed = hints.any? { |h| h.start_with?("reverse ") }
      return if unit && guards.size < 3 && !reversed && (hints & %w[true false]).empty?
      ordered = guards.zip(hints).map do |(i,k),hint|
        rule = case hint
               when /\Areverse / then [[Integer(hint.split.last),1_000_000].min,*slopes.map(&:-@)]
               when "true" then [0,*Array.new(slopes.size,0)]
               when "false" then [-1,*Array.new(slopes.size,0)]
               else [[hint.to_i,-1_000_000].max,*slopes]
               end
        [i,k,rule]
      end
      return unless fits?(ordered,linear,rows)
      candidate = if fixed.uniq.one? && !reversed
        combine(linear,fixed.first,ordered.to_h { |_,k,rule| [k,rule] })
      else
        ordered_candidate(linear,ordered)
      end
      candidate if GenNestedLaw.predicate(candidate,slopes.each_index.map { |i| "x#{i}" })
    end

    # An apparently constant arm may have a single exceptional equality.
    # Retain the base predicate off the guard, including unseen inputs.
    def equality_repair(text,linear,guard,inputs,actual)
      require_relative "gen_affine_guards"
      statement = text.partition("theorem nestedMatcherTranslation").last.partition(":= by").first
      axis,k = guard
      root = GenAffineGuards.roots(statement).find { |i,v| i != axis && inputs[i] == v }
      return unless root
      i,v = root
      equal = ->(j,n) { {"eq"=>[[1,j],[-n]]} }
      unequal = ->(j,n) { {"or"=>[{"ge"=>[[1,j],[-n-1]]},{"ge"=>[[-1,j],[n-1]]}]} }
      on = actual ? equal.call(i,v) : unequal.call(i,v)
      candidate = {"or"=>[{"and"=>[equal.call(axis,k),on]},
                          {"and"=>[unequal.call(axis,k),linear]}]}
      candidate if GenNestedLaw.predicate(candidate,inputs.each_index.map { |j| "x#{j}" })
    end

    def adjust(text,linear,witness,rows:nil,search:false,repairs:{},search_batch:false)
      inputs,actual = witness
      return unless Array === linear && linear.size == inputs.size+1 && linear.all?(Integer)
      score = linear.first + inputs.zip(linear.drop(1)).sum { |x,c| x*c }
      guards = equality_guards(text)
      matching = guards.select { |index,k| inputs[index] == k }
      return if matching.empty? || (!matching.one? && !rows)
      if rows && guards.one?
        candidate = equality_repair(text,linear,guards.first,inputs,actual)
        return candidate if candidate
      end
      return if (score >= 0) == actual

      if rows && repairs.empty? && search_batch
        grouped = batch(text,linear,rows,guards)
        return grouped if grouped
      end
      axis,k = matching.first
      mixed = !repairs.empty? && !repairs.key?(axis)
      return if mixed && !rows
      shifted = linear.dup
      distance = search ? transition_distance(text,linear,inputs,actual,axis,avoid:guards.map(&:first)) : 1
      return unless distance
      # A rising score first passes at zero. A falling score first fails at -1.
      shifted[0] += (actual ? distance-1 : -distance) - score
      rules = repairs.fetch(axis,{}).merge(k=>shifted)
      proposed = repairs.merge(axis=>rules)
      ordered = guards.filter_map do |index,value|
        rule = proposed.dig(index,value)
        [index,value,rule] if rule
      end
      return unless ordered.size == proposed.values.sum(&:size)
      return if rows && !fits?(ordered,linear,rows)
      candidate = proposed.size == 1 ? combine(linear,axis,rules) : ordered_candidate(linear,ordered)
      vars = inputs.each_index.map { |i| "x#{i}" }
      return unless GenNestedLaw.predicate(candidate,vars)
      repairs[axis] = rules
      candidate
    end

    # Create one proposal callback per matcher and refinement run.
    def for_model(text,&provider)
      proposal_size = nil
      provider ||= GenNestedLaw.method(:propose)
      linear = nil
      repairs = {}
      lambda do |rows|
        # The existing loop appends only independently proved counterexamples.
        if proposal_size && rows.size > proposal_size
          repair = adjust(text,linear,rows.last,rows:rows,search:!repairs.empty?,
                          repairs:repairs,search_batch:rows.size == proposal_size+1)
          next repair if repair
        end
        repairs.clear
        proposal_size = rows.size
        linear = provider.call(rows)
      end
    end

    def refine(text,samples,arity,dir,id,&provider)
      GenNestedLaw.refine(text,samples,arity,dir,id,&for_model(text,&provider))
    end
  end
end
