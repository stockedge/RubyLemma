# frozen_string_literal: true

require "digest"
require "json"
require_relative "hash_key_rules"

module RailsFormal
  module HaveAttributesRules
    module_function

    def integer_value(value)
      return value if value.is_a?(Integer)
      return value.dig("constraint", "expected") if value.is_a?(Hash) && value["type"] == "matcher" &&
                                                    value.dig("constraint", "name") == "eq" &&
                                                    value.dig("constraint", "expected").is_a?(Integer)

      nil
    end

    def attributes_from(expected)
      return unless HashKeyRules.tagged_hash?(expected) && !expected["entries"].empty?

      expected["entries"].each_with_object({}) do |entry, attrs|
        key = entry["key"]
        name = key.is_a?(Hash) && key["type"] == "symbol" ? key["name"] : nil
        value = integer_value(entry["value"])
        return unless name.is_a?(String) && !name.empty? && value.is_a?(Integer)

        attrs[name] = value
      end
    end

    def constraint(name, polarity, expected_value)
      return unless polarity == "to" && name == "have_attributes"

      attributes_from(expected_value) && "have_attributes"
    end

    def observed_map(observed_attributes)
      return unless HashKeyRules.tagged_hash?(observed_attributes)

      observed_attributes["entries"].each_with_object({}) do |entry, attrs|
        key = entry["key"]
        name = key.is_a?(Hash) && key["type"] == "symbol" ? key["name"] : (key.is_a?(String) ? key : nil)
        attrs[name] = entry["value"] if name
      end
    end

    def accepts?(attributes, observed_attributes)
      observed = observed_map(observed_attributes)
      attributes.is_a?(Hash) && !attributes.empty? && observed &&
        attributes.all? { |name, value| observed[name] == value }
    end

    def synthesize(rows, domain, target)
      result = { "schema_version" => 1, "kind" => "rails_formal_spec_candidate_set",
                 "domain" => domain, "target" => target, "training_examples_checked" => [],
                 "candidates" => [], "normative_approved" => false, "search_scope" => "recorded_inputs_only",
                 "output_interpretation" => "have_attributes" }
      return result.merge("status" => "missing_example") if rows.empty?

      arity = Array(rows.first["input"]).size
      valid = arity.positive? && rows.all? do |row|
        input = row["input"]
        input.is_a?(Array) && input.size == arity && input.all?(Integer) &&
          row["parity"] == "have_attributes" && row["polarity"] == "to" &&
          accepts?(row["attributes"], row["observed_attributes"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      constraints = rows.group_by { |row| row["input"] }.map do |input, group|
        required = group.map { |row| row["attributes"] }.reduce({}) { |acc, attrs| acc.merge(attrs) }
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) unless
          group.all? { |row| required.slice(*row["attributes"].keys) == row["attributes"] } &&
          group.map { |row| row["attributes"] }.combination(2).all? do |left, right|
            (left.keys & right.keys).all? { |key| left[key] == right[key] }
          end

        { "input" => input, "attributes" => required, "output" => required }
      end
      outputs = constraints.map { |row| row.fetch("attributes") }
      id = Digest::SHA256.hexdigest(JSON.generate([target, domain, constraints, outputs]))
      candidate = { "candidate_id" => id, "outputs" => outputs,
                    "output_interpretation" => "have_attributes",
                    "evidence_ids" => rows.map { |row| row["evidence_id"] }, "normative_approved" => false }
      result.merge("status" => "candidates_generated", "constraints" => constraints, "candidates" => [candidate],
                   "surviving_candidate_ids" => [id])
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
          "output_interpretation" => "have_attributes", "eval" => ->(input) { table.fetch(input) } }
      end
    end

    def distinguish(_artifact)
      { "status" => "no_candidates_to_distinguish" }
    end

    def replay_inputs(_artifact, _random, _trials)
      []
    end

    def holds?(constraint, observed_attributes)
      accepts?(constraint["attributes"] || constraint["output"], observed_attributes)
    end

    def lean_string(value)
      "\"#{value.gsub('\\', '\\\\').gsub('"', '\\"')}\""
    end

    def lean_int(value)
      value.negative? ? "(#{value})" : value.to_s
    end

    def lean_attrs(attributes)
      pairs = attributes.map { |name, value| "(#{lean_string(name)}, #{lean_int(value)})" }
      "[#{pairs.join(', ')}]"
    end

    def lean_eq(name, value)
      "decide (#{name} = (#{value}))"
    end

    def lean_source(artifact)
      constraints = artifact.fetch("constraints")
      names = constraints.first.fetch("input").each_index.map { |index| "x#{index}" }
      params = names.map { |name| "(#{name} : Int)" }.join(" ")
      body = "false"
      constraints.reverse_each do |row|
        tests = names.zip(row.fetch("input")).map { |name, value| lean_eq(name, value) }
        body = "if #{tests.join(' && ')} then hasAttributes y #{lean_attrs(row.fetch('attributes'))} else #{body}"
      end
      lines = [
        "def sameString (a b : String) : Bool := decide (a = b)",
        "def lookupAttr : List (String × Int) → String → Option Int",
        "  | [], _ => none",
        "  | (k, v) :: rest, name => if sameString k name then some v else lookupAttr rest name",
        "def sameAttr : Option Int → Int → Bool",
        "  | none, _ => false",
        "  | some found, value => decide (found = value)",
        "def hasAttributes (observed required : List (String × Int)) : Bool :=",
        "  match required with",
        "  | [] => true",
        "  | (name, value) :: rest => sameAttr (lookupAttr observed name) value && hasAttributes observed rest",
        "def accepts_output #{params} (y : List (String × Int)) : Bool := #{body}"
      ]
      constraints.each_with_index do |row, index|
        args = row.fetch("input").map(&:to_s).join(" ")
        attrs = lean_attrs(row.fetch("attributes"))
        lines << "theorem constraint_#{index} : hasAttributes #{attrs} #{attrs} = true := by decide"
        lines << "theorem have_attributes_#{index} : accepts_output #{args} #{attrs} = true := by decide"
        lines << "#print axioms constraint_#{index}"
        lines << "#print axioms have_attributes_#{index}"
      end
      artifact.fetch("candidates").each_with_index do |_candidate, i|
        constraints.each_index do |k|
          row = constraints.fetch(k)
          args = row.fetch("input").map(&:to_s).join(" ")
          lines << "theorem have_attributes_#{i}_#{k} : accepts_output #{args} #{lean_attrs(row.fetch('attributes'))} = true := by decide"
          lines << "#print axioms have_attributes_#{i}_#{k}"
        end
      end
      lines.join("\n") + "\n"
    end
  end
end
