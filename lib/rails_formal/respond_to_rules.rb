# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  # Recovers only the predicate that the recorded return responds to one method.
  # It deliberately does not claim the concrete observed return value.
  module RespondToRules
    UNSERIALIZABLE = :unserializable

    module_function

    def method_name(expected_value)
      return expected_value["name"] if expected_value.is_a?(Hash) && expected_value["type"] == "symbol" &&
                                      expected_value["name"].is_a?(String) && !expected_value["name"].empty?

      nil
    end

    def constraint(name, polarity, expected_value)
      return unless polarity == "to" && %w[respond_to assert_respond_to must_respond_to].include?(name)

      method_name(expected_value)
    end

    def deserialize(observed)
      case observed
      when Integer, String, TrueClass, FalseClass, NilClass
        observed
      when Array
        values = observed.map { |item| deserialize(item) }
        values.any? { |item| item == UNSERIALIZABLE } ? UNSERIALIZABLE : values
      when Hash
        return observed["name"].to_sym if observed["type"] == "symbol" && observed["name"].is_a?(String)
        if observed["type"] == "range" && observed["begin"].is_a?(Integer) && observed["end"].is_a?(Integer) &&
           [true, false].include?(observed["exclusive"])
          return Range.new(observed["begin"], observed["end"], observed["exclusive"])
        end
        if observed["type"] == "hash" && observed["entries"].is_a?(Array)
          hash = {}
          observed["entries"].each do |entry|
            return UNSERIALIZABLE unless entry.is_a?(Hash)

            key = deserialize(entry["key"])
            value = deserialize(entry["value"])
            return UNSERIALIZABLE if key == UNSERIALIZABLE || value == UNSERIALIZABLE

            hash[key] = value
          end
          return hash
        end
        UNSERIALIZABLE
      else
        UNSERIALIZABLE
      end
    end

    def serializable?(observed)
      deserialize(observed) != UNSERIALIZABLE
    end

    def accepts?(observed, method)
      return false unless method.is_a?(String) && !method.empty?

      ruby = deserialize(observed)
      return false if ruby == UNSERIALIZABLE

      ruby.respond_to?(method.to_sym)
    end

    def witness_pool
      [
        "respond_to_witness",
        { "type" => "symbol", "name" => "respond_to_witness" },
        0, 1, true, false, nil, [],
        { "type" => "hash", "entries" => [] },
        { "type" => "range", "begin" => 0, "end" => 1, "exclusive" => false },
        { "type" => "range", "begin" => 2, "end" => 3, "exclusive" => false }
      ]
    end

    def witnesses(row)
      method = row["method"]
      observed = row["observed"]
      return unless accepts?(observed, method)

      second = witness_pool.find { |candidate| candidate != observed && accepts?(candidate, method) }
      return unless second

      [observed, second]
    end

    def synthesize(rows, domain, target)
      result = { "schema_version" => 1, "kind" => "rails_formal_spec_candidate_set",
                 "domain" => domain, "target" => target, "training_examples_checked" => [],
                 "candidates" => [], "normative_approved" => false, "search_scope" => "recorded_inputs_only",
                 "output_interpretation" => "respond_to_predicate" }
      return result.merge("status" => "missing_example") if rows.empty?

      arity = Array(rows.first["input"]).size
      valid = arity.positive? && rows.all? do |row|
        input = row["input"]
        input.is_a?(Array) && input.size == arity && input.all?(Integer) &&
          row["method"].is_a?(String) && row["polarity"] == "to" &&
          accepts?(row["observed"], row["method"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        methods = group.map { |row| row["method"] }.uniq
        observed = group.map { |row| row["observed"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if methods.size > 1
        return result.merge("status" => "unsupported_input") unless observed.size == 1 && accepts?(observed.first, methods.first)

        { "input" => input, "method" => methods.first, "observed" => observed.first, "output" => methods.first }
      end
      pairs = constraints.map { |row| witnesses(row) }
      return result.merge("status" => "unsupported_input") if pairs.any?(&:nil?)

      left, right = pairs.transpose
      candidates = [left, right].map do |outputs|
        id = Digest::SHA256.hexdigest(JSON.generate([target, domain, constraints, outputs]))
        { "candidate_id" => id, "outputs" => outputs, "output_interpretation" => "respond_to_predicate",
          "evidence_ids" => rows.map { |row| row["evidence_id"] }, "normative_approved" => false }
      end
      result.merge("status" => "candidates_generated", "constraints" => constraints, "candidates" => candidates,
                   "surviving_candidate_ids" => candidates.map { |candidate| candidate["candidate_id"] })
    end

    def applicable?(artifact, input)
      input.is_a?(Array) && artifact.fetch("constraints").any? { |row| row["input"] == input }
    end

    def evaluators(artifact)
      return [] unless artifact && artifact["status"] == "candidates_generated"

      inputs = artifact.fetch("constraints").map { |row| row["input"] }
      artifact.fetch("candidates").map do |candidate|
        table = inputs.zip(candidate.fetch("outputs")).to_h
        { "id" => candidate["candidate_id"], "evidence_ids" => candidate["evidence_ids"],
          "output_interpretation" => "respond_to_predicate", "eval" => ->(input) { table.fetch(input) } }
      end
    end

    def distinguish(artifact)
      a, b = evaluators(artifact)
      return { "status" => "no_candidates_to_distinguish" } unless b

      row = artifact.fetch("constraints").find { |item| Array(witnesses(item)).uniq.size > 1 }
      input = row.fetch("input")
      { "status" => "distinguishing_input_found", "distinguishing_input" => input,
        "candidate_a_id" => a["id"], "candidate_b_id" => b["id"],
        "output_a" => a["eval"].call(input), "output_b" => b["eval"].call(input) }
    end

    def replay_inputs(_artifact, _random, _trials)
      []
    end

    def holds?(constraint_row, observed)
      accepts?(observed, constraint_row["method"])
    end

    def lean_string(value)
      value.to_s.inspect
    end

    def lean_kind(observed)
      ruby = deserialize(observed)
      return "Kind.unknown" if ruby == UNSERIALIZABLE
      return "Kind.integer" if ruby.is_a?(Integer)
      return "Kind.string" if ruby.is_a?(String)
      return "Kind.truth" if ruby == true
      return "Kind.falsity" if ruby == false
      return "Kind.nothing" if ruby.nil?
      return "Kind.symbol" if ruby.is_a?(Symbol)
      return "Kind.array" if ruby.is_a?(Array)
      return "Kind.range" if ruby.is_a?(Range)
      return "Kind.hash" if ruby.is_a?(Hash)

      "Kind.unknown"
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      lines = [
        "inductive Kind where",
        "  | integer | string | truth | falsity | nothing | symbol | array | hash | range | unknown",
        "def reconstructable : Kind → Bool",
        "  | .integer => true",
        "  | .string => true",
        "  | .truth => true",
        "  | .falsity => true",
        "  | .nothing => true",
        "  | .symbol => true",
        "  | .array => true",
        "  | .hash => true",
        "  | .range => true",
        "  | .unknown => false",
        "def recordedMethod (method : String) : String := method",
        "def recordedAccepts (kind : Kind) (method recorded : String) : Bool :=",
        "  reconstructable kind && decide (method = recorded)"
      ]
      constraints.each_with_index do |row, index|
        method = row.fetch("method")
        observed = row.fetch("observed")
        kind = lean_kind(observed)
        lines << "theorem unknown_rejected_#{index} : reconstructable Kind.unknown = false := rfl"
        lines << "theorem reconstructable_#{index} : reconstructable #{kind} = true := rfl"
        lines << "theorem constraint_#{index} : recordedAccepts #{kind} #{lean_string(method)} #{lean_string(method)} = true := rfl"
        lines << "#print axioms unknown_rejected_#{index}"
        lines << "#print axioms reconstructable_#{index}"
        lines << "#print axioms constraint_#{index}"
        if lean_string(method) != lean_string(observed)
          lines << "theorem method_not_observed_#{index} : recordedMethod #{lean_string(method)} ≠ #{lean_string(observed)} := by decide"
          lines << "#print axioms method_not_observed_#{index}"
        end
      end
      artifact.fetch("candidates").each_with_index do |candidate, i|
        outputs = candidate.fetch("outputs")
        constraints.each_with_index do |row, k|
          kind = lean_kind(outputs[k])
          lines << "theorem respond_to_#{i}_#{k} : recordedAccepts #{kind} #{lean_string(row['method'])} #{lean_string(row['method'])} = true := rfl"
          lines << "#print axioms respond_to_#{i}_#{k}"
        end
      end
      if artifact["candidates"].size > 1
        found = distinguish(artifact)
        lines << "theorem candidates_differ : #{lean_string(found['output_a'])} ≠ #{lean_string(found['output_b'])} := by decide"
        lines << "#print axioms candidates_differ"
      end
      lines.join("\n") + "\n"
    end
  end
end
