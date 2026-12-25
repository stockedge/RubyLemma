# frozen_string_literal: true

require "digest"
require "json"
require_relative "integer_parity"

module RailsFormal
  # Witness functions have a finite domain. Never infer a value at a new input.
  module IntegerBounds
    NEGATED = { "==" => "!=", "!=" => "==", "<" => ">=", "<=" => ">", ">" => "<=", ">=" => "<" }.freeze
    LEAN = { "!=" => "≠", "<" => "<", "<=" => "≤", ">" => ">", ">=" => "≥", "==" => "=" }.freeze
    module_function

    def predicate_constraints(name, polarity)
      case [name, polarity]
      when ["be_positive", "to"] then [[">", 0]]
      when ["be_positive", "not_to"] then [["<=", 0]]
      when ["be_negative", "to"] then [["<", 0]]
      when ["be_negative", "not_to"] then [[">=", 0]]
      when ["be_zero", "to"] then [[">=", 0], ["<=", 0]]
      when ["be_zero", "not_to"] then [["!=", 0]]
      end
    end

    def between_constraints(expected, polarity)
      return unless polarity == "to" && expected.is_a?(Hash)

      min, max = expected.values_at("min", "max")
      return unless min.is_a?(Integer) && max.is_a?(Integer)

      expected["exclusive"] == true ? [[">", min], ["<", max]] : [[">=", min], ["<=", max]]
    end

    def within_constraints(name, modifier, expected, polarity)
      return unless polarity == "to" && name == "be_within"
      return unless expected.is_a?(Hash)

      if modifier.nil?
        delta, center = expected.values_at("delta", "expected")
        return unless delta.is_a?(Integer) && center.is_a?(Integer) && delta >= 0

        return [[">=", center - delta], ["<=", center + delta]]
      end
      return unless modifier == "percent_of"

      percent, center = expected.values_at("percent", "expected")
      return unless percent.is_a?(Integer) && center.is_a?(Integer) && percent >= 0

      delta = (center.abs * percent) / 100
      [[">=", center - delta], ["<=", center + delta]]
    end

    def refine_with_parity(artifact, parity_rows)
      return artifact if parity_rows.empty? || artifact["status"] != "candidates_generated"

      grouped = parity_rows.group_by { |row| row["input"] }
      extra = []
      artifact.fetch("intervals").each do |interval|
        pars = grouped[interval["input"]]
        next unless pars

        parities = pars.map { |row| row["parity"] || row["output"] }.uniq
        if parities.size > 1
          return artifact.merge("status" => "contradictory_expectations", "contradiction_subset" => pars,
                                "candidates" => [], "normative_approved" => false)
        end

        lo, hi = interval.values_at("lower", "upper")
        unless lo.is_a?(Integer) && hi.is_a?(Integer)
          return artifact.merge("status" => "unsupported_input", "candidates" => [], "normative_approved" => false)
        end

        (lo..hi).each do |value|
          next if IntegerParity.accepts?(parities.first, value)

          extra << { "input" => interval["input"], "output" => value, "operator" => "!=",
                     "observed" => pars.first["observed"], "polarity" => "to",
                     "evidence_id" => pars.first["evidence_id"] }
        end
      end
      return artifact if extra.empty?

      synthesize(artifact.fetch("training_examples_checked") + extra, artifact.fetch("domain"), artifact["target"])
    end

    def synthesize(rows, domain, target)
      result = { "schema_version" => 1, "kind" => "rails_formal_spec_candidate_set",
                 "domain" => domain, "target" => target, "training_examples_checked" => [],
                 "candidates" => [], "normative_approved" => false, "search_scope" => "recorded_integer_inputs_only" }
      return result.merge("status" => "missing_example") if rows.empty?

      arity = Array(rows.first["input"]).size
      valid = arity.positive? && rows.all? do |row|
        input = row["input"]
        input.is_a?(Array) && input.size == arity && input.all?(Integer) &&
          row["output"].is_a?(Integer) && row["polarity"] == "to" && LEAN.key?(row.fetch("operator", "=="))
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      intervals = rows.group_by { |row| row["input"] }.map do |input, group|
        lower = []
        upper = []
        excluded = {}
        group.each do |row|
          value = row["output"]
          case row.fetch("operator", "==")
          when "!=" then excluded[value] = true
          when "<" then upper << value - 1
          when "<=" then upper << value
          when ">" then lower << value + 1
          when ">=" then lower << value
          when "=="
            lower << value
            upper << value
          end
        end
        lo = lower.max
        hi = upper.min
        lo += 1 while lo && excluded.key?(lo)
        hi -= 1 while hi && excluded.key?(hi)
        if lo && hi && lo > hi
          return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group)
        end

        holes = excluded.keys.select { |x| (!lo || x >= lo) && (!hi || x <= hi) }
        { "input" => input, "lower" => lo, "upper" => hi, "excluded" => holes.sort }
      end
      left, right = intervals.map { |interval| witnesses(interval) }.transpose
      candidates = [left, right].uniq.map do |outputs|
        id = Digest::SHA256.hexdigest(JSON.generate([target, domain, intervals, outputs]))
        { "candidate_id" => id, "outputs" => outputs, "evidence_ids" => rows.map { |row| row["evidence_id"] },
          "normative_approved" => false }
      end
      result.merge("status" => "candidates_generated", "intervals" => intervals, "candidates" => candidates,
                   "surviving_candidate_ids" => candidates.map { |c| c["candidate_id"] })
    end

    def witnesses(interval)
      lo, hi = interval.values_at("lower", "upper")
      excluded = interval.fetch("excluded").to_h { |x| [x, true] }
      first = lo || (hi || 0) - 1
      first -= 1 while excluded.key?(first)
      second = hi || first + 1
      second += 1 while excluded.key?(second)
      [first, second]
    end

    def accepts?(interval, output)
      lo, hi = interval.values_at("lower", "upper")
      output.is_a?(Integer) && (!lo || lo <= output) && (!hi || output <= hi) && !interval.fetch("excluded").include?(output)
    end

    def applicable?(artifact, input)
      input.is_a?(Array) && input.all?(Integer) && artifact.fetch("intervals").any? { |r| r["input"] == input }
    end

    def evaluators(artifact)
      return [] unless artifact && artifact["status"] == "candidates_generated"

      inputs = artifact.fetch("intervals").map { |r| r["input"] }
      artifact.fetch("candidates").map do |c|
        table = inputs.zip(c.fetch("outputs")).to_h
        { "id" => c["candidate_id"], "evidence_ids" => c["evidence_ids"], "eval" => ->(input) { table.fetch(input) } }
      end
    end

    def distinguish(artifact)
      a, b = evaluators(artifact)
      return { "status" => "no_candidates_to_distinguish" } unless b

      row = artifact.fetch("intervals").find { |r| witnesses(r).uniq.size > 1 }
      input = row.fetch("input")
      { "status" => "distinguishing_input_found", "distinguishing_input" => input,
        "candidate_a_id" => a["id"], "candidate_b_id" => b["id"],
        "output_a" => a["eval"].call(input), "output_b" => b["eval"].call(input) }
    end

    def replay_inputs(_artifact, _random, _trials)
      []
    end

    def lean_args(input)
      input.map { |x| "(#{x})" }.join(" ")
    end

    def lean_source(artifact)
      intervals = artifact.fetch("intervals")
      names = intervals.first.fetch("input").each_index.map { |i| "x#{i}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      intervals.reverse_each do |interval|
        tests = names.zip(interval["input"]).map { |name, x| "(#{name} == (#{x}))" }
        conditions = []
        conditions << "y ≥ (#{interval['lower']})" if interval["lower"]
        conditions << "y ≤ (#{interval['upper']})" if interval["upper"]
        interval["excluded"].each { |x| conditions << "y ≠ (#{x})" }
        check = conditions.reverse.reduce("true") { |rest, cond| "(if #{cond} then #{rest} else false)" }
        body = "if #{tests.join(' && ')} then #{check} else #{body}"
      end
      lines = ["def accepts_output #{params} (y : Int) : Bool := #{body}"]
      groups = artifact.fetch("training_examples_checked").group_by { |row| row["input"] }
      intervals.each_with_index do |interval, j|
        original = groups.fetch(interval["input"]).map do |row|
          "y #{LEAN.fetch(row.fetch('operator', '=='))} (#{row['output']})"
        end
        args = lean_args(interval["input"])
        lines << "theorem constraint_#{j} (y : Int) : accepts_output #{args} y = true ↔ #{original.join(' ∧ ')} := by"
        lines << "  simp [accepts_output] <;> omega"
        lines << "#print axioms constraint_#{j}"
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        body = "(#{outputs.last})"
        (intervals.length - 2).downto(0) do |j|
          tests = names.zip(intervals[j]["input"]).map { |name, x| "(#{name} == (#{x}))" }
          body = "if #{tests.join(' && ')} then (#{outputs[j]}) else #{body}"
        end
        lines << "def candidate_#{i} #{params} : Int := #{body}"
        artifact.fetch("training_examples_checked").each_with_index do |row, k|
          op = LEAN.fetch(row.fetch("operator", "=="))
          name = "bound_#{i}_#{k}"
          lines << "theorem #{name} : candidate_#{i} #{lean_args(row['input'])} #{op} (#{row['output']}) := by decide"
          lines << "#print axioms #{name}"
        end
      end
      if artifact["candidates"].size > 1
        args = lean_args(distinguish(artifact).fetch("distinguishing_input"))
        lines << "theorem candidates_differ : candidate_0 #{args} ≠ candidate_1 #{args} := by decide"
        lines << "#print axioms candidates_differ"
      end
      lines.join("\n") + "\n"
    end
  end
end
