# frozen_string_literal: true

require_relative "integer_bounds"

module RailsFormal
  module AffineBounds
    module_function

    def synthesize(rows, domain, target)
      result = IntegerBounds.synthesize(rows, domain, target).merge("search_scope" => "one_integer_input_integer_slope_and_intercept",
                                                                   "candidates" => [], "surviving_candidate_ids" => [])
      return result unless result["status"] == "candidates_generated"
      return result.merge("status" => "unsupported_input") unless rows.first["input"].length == 1

      intervals = result.fetch("intervals")
      first = solve(intervals)
      return result.merge("status" => "no_candidates_found") unless first

      lines = [first]
      # Two distinct lines agree at most once. A third witness is necessary
      # only if that crossing is integral and another fit disagrees there.
      other = alternative(intervals, first, 0) || alternative(intervals, first, 1)
      if other
        lines << other
        cross = crossing(first, other)
        third = alternative(intervals, first, cross) if cross
        lines << third if third
      end
      candidates = lines.map do |m, b|
        raise "invalid affine witness" unless intervals.all? { |r| IntegerBounds.accepts?(r, m * r["input"].first + b) }

        { "coefficients" => [m, b], "postcondition_expr" => "(#{m}) * x + (#{b})",
          "candidate_id" => Digest::SHA256.hexdigest(JSON.generate([domain, target, m, b])),
          "normative_approved" => false, "evidence_ids" => rows.map { |r| r["evidence_id"] } }
      end
      result.merge("candidates" => candidates, "surviving_candidate_ids" => candidates.map { |c| c["candidate_id"] })
    end

    def crossing(a, b)
      return if a.first == b.first

      x, remainder = (b.last - a.last).divmod(a.first - b.first)
      x if remainder.zero?
    end

    def alternative(intervals, line, x)
      solve(intervals + [{ "input" => [x], "lower" => nil, "upper" => nil, "excluded" => [line.first * x + line.last] }])
    end

    # At any feasible slope, translate the line until it hits a bound or
    # sits next to an excluded output. Each such anchor leaves one variable.
    def solve(intervals)
      intervals.each do |row|
        x = row["input"].first
        anchors = row.values_at("lower", "upper").compact + row["excluded"].flat_map { |y| [y - 1, y + 1] }
        anchors.uniq.each do |y|
          m = slope_at(intervals, x, y)
          return [m, y - m * x] if m
        end
      end
      nil
    end

    def slope_at(intervals, x, y)
      lower = []
      upper = []
      excluded = {}
      intervals.each do |row|
        dx = row["input"].first - x
        if dx.zero?
          return unless IntegerBounds.accepts?(row, y)
          next
        end

        lo, hi = row.values_at("lower", "upper")
        if dx.negative?
          lo, hi = hi, lo
        end
        lower << -((y - lo).div(dx)) if lo
        upper << (hi - y).div(dx) if hi
        row["excluded"].each do |hole|
          m, remainder = (hole - y).divmod(dx)
          excluded[m] = true if remainder.zero?
        end
      end
      lo = lower.max
      hi = upper.min
      m = lo || hi || 0
      m += lo ? 1 : -1 while excluded.key?(m)
      m unless hi && m > hi
    end

    def applicable?(_artifact, input)
      input.is_a?(Array) && input.size == 1 && input.first.is_a?(Integer)
    end

    def evaluators(artifact)
      return [] unless artifact && artifact["status"] == "candidates_generated"

      artifact["candidates"].map do |row|
        m, b = row["coefficients"]
        { "id" => row["candidate_id"], "evidence_ids" => row["evidence_ids"], "eval" => ->(input) { m * input.first + b } }
      end
    end

    def distinguish(artifact)
      a, b = evaluators(artifact)
      return { "status" => "no_candidates_to_distinguish" } unless b

      input = a["eval"].call([0]) == b["eval"].call([0]) ? [1] : [0]
      { "status" => "distinguishing_input_found", "distinguishing_input" => input,
        "candidate_a_id" => a["id"], "candidate_b_id" => b["id"],
        "output_a" => a["eval"].call(input), "output_b" => b["eval"].call(input) }
    end

    def replay_inputs(artifact, random, trials)
      points = artifact["intervals"].flat_map do |r|
        x = r["input"].first
        [[x - 1], [x + 1]]
      end
      points + [[0], [1], [-1]] + Array.new(trials) { [random.rand(-1000..1000)] }
    end

    def lean_source(artifact)
      rows = artifact.fetch("training_examples_checked")
      conditions = rows.map do |r|
        "m * (#{r['input'].first}) + b #{IntegerBounds::LEAN.fetch(r.fetch('operator', '=='))} (#{r['output']})"
      end
      if artifact["status"] == "no_candidates_found"
        return <<~LEAN
          theorem no_integer_affine_fit : ¬ ∃ m b : Int, #{conditions.join(' ∧ ')} := by
            rintro ⟨m, b, fit⟩
            omega
          #print axioms no_integer_affine_fit
        LEAN
      end
      lines = []
      vectors = artifact.fetch("candidates").map { |c| c.fetch("coefficients") }
      vectors.each_with_index do |(m, b), i|
        lines << "def candidate_#{i} (x : Int) : Int := (#{m}) * x + (#{b})"
        rows.each_with_index do |row, j|
          op = IntegerBounds::LEAN.fetch(row.fetch("operator", "=="))
          lines << "theorem fit_#{i}_#{j} : candidate_#{i} (#{row['input'].first}) #{op} (#{row['output']}) := by decide"
          lines << "#print axioms fit_#{i}_#{j}"
        end
      end
      agreements = (1...vectors.size).map { |i| "(h#{i} : candidate_0 x = candidate_#{i} x)" }
      lines << "theorem agreement_complete (m b x : Int) (fit : #{conditions.join(' ∧ ')}) #{agreements.join(' ')} :"
      lines << "    m * x + b = candidate_0 x := by"
      lines << "  unfold #{vectors.each_index.map { |i| "candidate_#{i}" }.join(' ')} at *"
      if vectors.one?
        lines << "  have hm : m = (#{vectors.first.first}) := by omega"
        lines << "  have hb : b = (#{vectors.first.last}) := by omega"
        lines << "  rw [hm, hb]"
      elsif vectors.size == 2 && (x = crossing(*vectors))
        lines << "  have hx : x = (#{x}) := by omega"
        lines << "  rw [hx]"
        lines << "  omega"
      else
        lines << "  omega"
      end
      lines << "#print axioms agreement_complete"
      if vectors.size > 1
        x = distinguish(artifact).fetch("distinguishing_input").first
        lines << "theorem candidates_differ : candidate_0 (#{x}) ≠ candidate_1 (#{x}) := by decide"
        lines << "#print axioms candidates_differ"
      end
      lines.join("\n") + "\n"
    end
  end
end
