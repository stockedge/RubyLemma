# frozen_string_literal: true

module RailsFormal
  module GenWalBounds
    private

    # Choose proof obligations only. Lean recomputes the interval from the
    # actual plans and checks any guard implication used by the second rule.
    # Track net deltas separately from extrema reached before commit.
    def write_range(ops,k)
      low = high = trough = peak = 0
      ops.each do |op|
        if GenWalPlan::Branch === op
          a,b,c,d = write_range(op.yes,k)
          e,f,g,h = write_range(op.no,k)
          trough = [trough,low+c,low+g].min
          peak = [peak,high+d,high+h].max
          low += [a,e].min
          high += [b,f].max
        elsif op.first == k
          low += op.last
          high += op.last
          trough = [trough,low].min
          peak = [peak,high].max
        end
      end
      [low,high,trough,peak]
    end

    def int64_safe?(k)
      ranges = @tx.map { |ops| write_range(ops,k) }
      low = @initial[k] + ranges.sum { |a,*| [0,a].min }
      high = @initial[k] + ranges.sum { |_,b,*| [0,b].max }
      # The active plan cannot also appear among the prior commits.
      ranges.all? do |a,b,trough,peak|
        low - [0,a].min + trough >= -2**63 && high - [0,b].max + peak < 2**63
      end
    end

    def guarded_limits(k)
      return unless @guards&.any?
      ranges = @tx.map { |ops| write_range(ops,k) }
      low = @initial[k] + ranges.sum { |a,*| [0,a].min }
      high = @initial[k] + ranges.sum { |_,b,*| [0,b].max }
      ranges.each_with_index.map do |(a,b,trough,peak),i|
        before_low = low - [0,a].min
        before_high = high - [0,b].max
        enabled_low = [before_low,-2**63,@guards[i]&.lower&.[](k)].compact.max
        enabled_high = [before_high,2**63-1,@guards[i]&.upper&.[](k)].compact.min
        if enabled_low <= enabled_high
          return if enabled_low + trough < -2**63 || enabled_high + peak >= 2**63
        end
        [before_low,before_high,trough,peak]
      end
    end

    def guarded_writes_lean(k,limits)
      code = (<<~LEAN).gsub(/^/, "  ")
        by
          apply guarded_order_int64 initial boundPlans #{k} (by unfold signed64; decide +kernel) _ pre post p h n
          intro q member x valid lower upper m
          simp only [boundPlans, List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with #{(["rfl"] * limits.size).join(" | ")}
      LEAN
      limits.each_with_index do |(low,high,trough,peak),i|
        code << (<<~LEAN).gsub(/^/, "    ")
          next =>
            have low : initial #{k} + sumBy (loss #{k}) boundPlans - loss #{k} guardedPlan#{i} = (#{low} : Int) := by decide +kernel
            have high : initial #{k} + sumBy (gain #{k}) boundPlans - gain #{k} guardedPlan#{i} = (#{high} : Int) := by decide +kernel
            rw [low] at lower
            rw [high] at upper
            cases g : guard#{i} x with
            | false => simpa [guardedPlan#{i}, writes, g, execute] using valid
            | true =>
              have bounds := plan_peaks #{k} plan#{i} x m
              have peaks : planPeaks #{k} plan#{i} = (#{trough}, #{peak}) := by decide +kernel
              rw [peaks] at bounds
              simp only [guardedPlan#{i}, writes, g, ite_true]
              unfold signed64 at valid \u22a2
              simp [guard#{i}] at g <;> omega
        LEAN
      end
      code
    end

    # Each endpoint can use either a permutation budget or an inductive
    # guard. A missing guard on one debit invalidates only the lower proof.
    def endpoint_facts(k,repeated:false)
      ranges = @tx.map { |ops| write_range(ops,k) }
      budget = [@initial[k] + ranges.sum { |a,_| [0,a].min },
                @initial[k] + ranges.sum { |_,b| [0,b].max }]
      limits = [@initial[k],@initial[k]]
      ranges.each_with_index do |(a,b),i|
        guard = @guards && @guards[i]
        if a.negative? && limits[0]
          lower = guard&.lower&.[](k)
          limits[0] = lower && [limits[0],lower+a].min
        end
        if b.positive? && limits[1]
          upper = guard&.upper&.[](k)
          limits[1] = upper && [limits[1],upper+b].max
        end
      end
      return [nil,limits] if repeated
      [budget,[[budget[0],limits[0]].compact.max,[budget[1],limits[1]].compact.min]]
    end

    # Compute candidate bounds only. Lean checks the signed linear
    # combination and every input interval against the original plans.
    def propagated_endpoints(repeated:false)
      ranges = @keys.each_index.map { |k| endpoint_facts(k,repeated:repeated).last }
      reasons = @keys.map { [[],[]] }
      stable = @checks.each_index.select { |j| invariant_preserved?(@checks[j].first) }
      # Bound the search even for cyclic relations. Every improvement
      # depends only on already established facts, never the desired bounds.
      @keys.size.times do
        changed = false
        stable.each do |j|
          slots,target = @checks[j]
          terms = slots.map do |k,w|
            a,b = ranges[k]
            a,b = b,a if w.negative?
            [k,w,a && a*w,b && b*w]
          end
          lows = terms.map { |t| t[2] }
          highs = terms.map { |t| t[3] }
          low,high = lows.compact.sum,highs.compact.sum
          missing_low,missing_high = lows.count(nil),highs.count(nil)
          terms.each do |k,w,a,b|
            # The target itself needs no prior bound, but every other
            # term must have the endpoint used in this direction.
            min = missing_high == (b.nil? ? 1 : 0) ? target-high+(b || 0) : nil
            max = missing_low == (a.nil? ? 1 : 0) ? target-low+(a || 0) : nil
            min,max = [max && -max,min && -min] if w.negative?
            endpoints = [min && -((-min).div(w.abs)),max && max.div(w.abs)]
            endpoints.each_with_index do |value,side|
              next unless value
              prior = ranges[k][side]
              next if prior && (side.zero? ? value <= prior : value >= prior)
              deps = [j]
              slots.each do |other,c|
                next if other == k
                needed = c.positive? == w.positive? ? 1-side : side
                deps |= reasons[other][needed]
              end
              reasons[k][side] = deps
              ranges[k][side] = value
              changed = true
            end
          end
        end
        break unless changed
      end
      [ranges,reasons]
    end

    def endpoint_lean(k,used,repeated:false)
      code = +""
      rule = repeated ? "schedule" : "order"
      premise = repeated ? "pre allowed" : "pre post h"
      rows = [k] | used.flat_map { |j| @checks.fetch(j).first.keys }
      rows.each do |row|
        budget,limits = endpoint_facts(row,repeated:repeated)
        if budget
          code << "  have budget#{row} := any_plan_order initial boundPlans #{row} (#{budget[0]}) (#{budget[1]}) (by decide +kernel) (by decide +kernel) pre post h\n"
        end
        limits.each_with_index do |value,side|
          next if value.nil? || (budget && value == budget[side])
          rel = side.zero? ? ">=" : "<="
          code << <<~LEAN.lines.map { |line| "  " + line }.join
            have limit#{row}_#{side} : runPlans initial pre #{row} #{rel} (#{value} : Int) := by
              apply property_plan_#{rule} initial boundPlans (fun x => x #{row} #{rel} (#{value} : Int)) (by decide +kernel) _ #{premise}
              intro p hp s hs
              simp only [boundPlans, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with #{(["rfl"] * @tx.size).join(" | ")}
          LEAN
          code << plan_step_lean(row).gsub(/^/, "  ")
        end
      end
      used.each do |j|
        slots,_ = @checks.fetch(j)
        keys = lean_keys(slots)
        code << "  have relation#{j} := (total_plan_#{rule} #{keys} initial boundPlans (by decide +kernel) #{premise}).trans initialTotal#{j}\n"
        terms = slots.map { |row,w| "(#{w} : Int) * runPlans initial pre #{row}" }
        code << "  change #{terms.join(' + (')} + 0#{')' * (terms.size-1)} = _ at relation#{j}\n"
      end
      code << "  omega\n"
    end

    def plan_step_lean(k)
      code = +""
      @tx.each_with_index do |ops,i|
        a,b = write_range(ops,k)
        code << (<<~LEAN).gsub(/^/, "  ")
            next =>
              have hr := plan_range #{k} plan#{i} s
              have hl : planLow #{k} plan#{i} = (#{a} : Int) := by decide +kernel
              have hu : planHigh #{k} plan#{i} = (#{b} : Int) := by decide +kernel
              rw [hl, hu] at hr
              cases g : guard#{i} s <;> simp [guardedPlan#{i}, runPlan, g, execute] <;>
                simp [guard#{i}] at g <;> omega
        LEAN
      end
      code
    end

    def bound_strategies
      propagated = nil
      @bounds.to_h do |k,lo,hi|
        ranges = @tx.map { |ops| write_range(ops,k) }
        budget = @initial[k] + ranges.sum { |a,_| [0,a].min } >= lo &&
          @initial[k] + ranges.sum { |_,b| [0,b].max } <= hi
        stable = ranges.each_with_index.all? do |(a,b),i|
          guard = @guards && @guards[i]
          (a >= 0 || (guard&.lower&.fetch(k,nil) || lo) + a >= lo) &&
            (b <= 0 || (guard&.upper&.fetch(k,nil) || hi) + b <= hi)
        end
        next [k,:budget] if budget
        next [k,:invariant] if stable
        ranges,proofs = propagated ||= propagated_endpoints
        lower,upper = ranges[k]
        [k,(proofs[k].flatten.uniq if lower >= lo && upper <= hi)]
      end
    end

    def repeated_strategies
      ranges,proofs = propagated_endpoints(repeated:true)
      requested = @bounds.to_h { |k,lo,hi| [k,[lo,hi]] }
      @keys.each_index.to_h do |k|
        lower,upper = ranges[k]
        next [k,nil] unless lower && upper
        lo,hi = requested[k]
        bounded = lo && lower >= lo && upper <= hi
        safe = lower >= -2**63 && upper < 2**63 && @tx.each_with_index.all? do |ops,i|
          _,_,trough,peak = write_range(ops,k)
          guard = @guards && @guards[i]
          a = [lower,guard&.lower&.[](k)].compact.max
          b = [upper,guard&.upper&.[](k)].compact.min
          a > b || (a+trough >= -2**63 && b+peak < 2**63)
        end
        [k,{limits:[lower,upper],relations:proofs[k].flatten.uniq,bounded:bounded,safe:safe}]
      end
    end

    def repeated_writes_lean(k)
      code = <<~LEAN
        theorem repeatedWrites#{k} (pre : List Plan) (allowed : ∀ p ∈ pre, p ∈ boundPlans)
            (p : Plan) (hp : p ∈ boundPlans) (n : Nat) :
            let s := runPlans initial pre
            signed64 (execute s ((writes p s).take n) #{k}) := by
          intro s
          have limits := repeatedRow#{k} pre allowed
          change _ <= s #{k} /\\ s #{k} <= _ at limits
          simp only [boundPlans, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with #{(["rfl"] * @tx.size).join(" | ")}
      LEAN
      @tx.each_with_index do |ops,i|
        _,_,trough,peak = write_range(ops,k)
        code << (<<~LEAN).gsub(/^/, "  ")
          next =>
            have peaks := plan_peaks #{k} plan#{i} s n
            have exactRange : planPeaks #{k} plan#{i} = (#{trough}, #{peak}) := by decide +kernel
            rw [exactRange] at peaks
            cases g : guard#{i} s with
            | false => simp [guardedPlan#{i}, writes, g, execute, signed64] <;> omega
            | true =>
              simp only [guardedPlan#{i}, writes, g, ite_true, signed64]
              simp [guard#{i}] at g <;> omega
        LEAN
      end
      code
    end

    def repeated_bounds_lean
      code = +""
      strategies = repeated_strategies
      strategies.each do |k,proof|
        next unless proof && (proof[:bounded] || proof[:safe])
        lo,hi = proof[:limits]
        code << <<~LEAN
          theorem repeatedRow#{k} (pre : List Plan) (allowed : ∀ p ∈ pre, p ∈ boundPlans) :
              (#{lo} : Int) <= runPlans initial pre #{k} /\\ runPlans initial pre #{k} <= (#{hi} : Int) := by
        LEAN
        code << endpoint_lean(k,proof[:relations],repeated:true)
        code << repeated_writes_lean(k) if proof[:safe]
        next unless proof[:bounded]
        _,lo,hi = @bounds.assoc(k)
        code << <<~LEAN
          theorem repeatedPrefix#{k} (schedule : List Plan) (allowed : ∀ p ∈ schedule, p ∈ boundPlans) (n : Nat) :
              (#{lo} : Int) <= runPlans initial (schedule.take n) #{k} /\\
              runPlans initial (schedule.take n) #{k} <= (#{hi} : Int) := by
            have limits := repeatedRow#{k} (schedule.take n) (fun p hp => allowed p (List.mem_of_mem_take hp))
            omega
        LEAN
      end
      code
    end

    def all_bounds_lean
      modes = bound_strategies
      code = +""
      names = @tx.each_index.map do |i|
        code << "def plan#{i} : Plan := .batch tx#{i}\n" unless @branching
        code << "def guard#{i} (_ : State) := true\n" unless @guards
        code << "def guardedPlan#{i} : Plan := .branch guard#{i} plan#{i} (.batch [])\n"
        if @branching
          code << <<~LEAN
            theorem boundAction#{i} (s : State) :
                (runPlan guardedPlan#{i} s).1 = (act#{i} s).1 := by
              cases h : guard#{i} s <;> simp [guardedPlan#{i}, act#{i}, runPlan, h, execute]
          LEAN
        end
        "guardedPlan#{i}"
      end
      code << "def boundPlans : List Plan := [#{names.join(', ')}]\n"
      code << repeated_bounds_lean
      @keys.each_index do |k|
        proof = if int64_safe?(k)
                  "  any_order_int64 initial boundPlans #{k} (by decide +kernel) pre post p h n\n"
                elsif (limits = guarded_limits(k))
                  guarded_writes_lean(k,limits)
                else
                  next
                end
        code << <<~LEAN
          theorem safeWrites#{k} (pre post : List Plan) (p : Plan)
              (h : boundPlans.Perm (pre ++ p :: post)) (n : Nat) :
              let s := runPlans initial pre
              let v := execute s ((writes p s).take n) #{k}
              (-(2^63 : Int)) <= v /\\ v < (2^63 : Int) :=
        LEAN
        code << proof
      end
      @bounds.each do |k,lo,hi|
        next unless modes[k]
        code << <<~LEAN
          theorem safePlanRow#{k} (pre post : List Plan) (h : boundPlans.Perm (pre ++ post)) :
              (#{lo} : Int) <= runPlans initial pre #{k} /\\ runPlans initial pre #{k} <= (#{hi} : Int) := by
        LEAN
        if Array === modes[k]
          code << endpoint_lean(k,modes[k])
          next
        end
        if modes[k] == :budget
          code << "  exact any_plan_order initial boundPlans #{k} (#{lo}) (#{hi}) (by decide +kernel) (by decide +kernel) pre post h\n"
          next
        end
        code << (<<~LEAN).gsub(/^/, "  ")
            apply invariant_plan_order initial boundPlans #{k} (#{lo}) (#{hi}) (by decide +kernel) _ pre post h
            intro p hp s hs
            simp only [boundPlans, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with #{(["rfl"] * names.size).join(" | ")}
        LEAN
        code << plan_step_lean(k)
      end
      code
    end
  end
end
