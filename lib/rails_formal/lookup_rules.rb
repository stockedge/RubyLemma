# frozen_string_literal: true

require "digest"
require "json"
require "open3"

module RailsFormal
  module LookupRules
    module_function

    def serializable?(value)
      case value
      when Integer, TrueClass, FalseClass, String, NilClass then true
      when Array then value.all? { |item| serializable?(item) }
      when Hash then value.all? { |key, item| key.is_a?(String) && serializable?(item) }
      else false
      end
    end

    def synthesize(rows, domain, target)
      result = { "schema_version" => 1, "kind" => "rails_formal_spec_candidate_set",
                 "target" => target, "domain" => domain, "candidates" => [],
                 "training_examples_checked" => [], "normative_approved" => false,
                 "search_scope" => "observed_inputs_only" }
      return result.merge("status" => "missing_example") if rows.empty?

      valid = rows.all? do |row|
        row["input"].is_a?(Array) && row["input"].all? { |value| serializable?(value) } &&
          serializable?(row["output"]) && row["polarity"] == "to"
      end
      return result.merge("status" => "unsupported_input") unless valid

      result["training_examples_checked"] = rows
      groups = rows.group_by { |row| row["input"] }
      conflict = groups.values.find { |group| group.map { |row| row["output"] }.uniq.size > 1 }
      return result.merge("status" => "contradictory_expectations", "contradiction_subset" => conflict) if conflict

      table = groups.map { |input, group| { "input" => input, "output" => group.first["output"] } }
      digest_keys = table.map { |row| Digest::SHA256.hexdigest(row.fetch("input").to_json) }
      return result.merge("status" => "unsupported_input", "reason" => "lookup_digest_collision") unless digest_keys.uniq.length == digest_keys.length

      candidate = { "candidate_id" => Digest::SHA256.hexdigest(JSON.generate([target, table])),
                    "table" => table, "postcondition_expr" => "lookup(observed inputs)",
                    "evidence_ids" => rows.map { |row| row["evidence_id"] }.uniq,
                    "normative_approved" => false }
      result.merge("status" => "candidates_generated", "candidates" => [candidate],
                   "surviving_candidate_ids" => [candidate["candidate_id"]], "table" => table,
                   "lean_key_encoding" => table.size > 32 ? "sha256_json_nat" : "json_string",
                   "lean_proof_scope" => "recorded_lookup_rows_only")
    end

    def evaluate(candidate, input)
      row = candidate.fetch("table").find { |entry| entry["input"] == input }
      row && row["output"]
    end

    def applicable?(artifact, input)
      input.is_a?(Array) && artifact.fetch("table").any? { |entry| entry["input"] == input }
    end

    def evaluators(artifact)
      return [] unless artifact && artifact["status"] == "candidates_generated"

      artifact.fetch("candidates").map do |candidate|
        { "id" => candidate.fetch("candidate_id"), "evidence_ids" => candidate.fetch("evidence_ids"),
          "eval" => ->(input) { evaluate(candidate, input) } }
      end
    end

    def replay_inputs(artifact, _random, _trials)
      artifact.fetch("table").map { |entry| entry.fetch("input") }
    end

    def lean_lookup_tree(table)
      rows = table.map do |row|
        [Digest::SHA256.hexdigest(row.fetch("input").to_json).to_i(16), row.fetch("output").to_json.inspect]
      end.sort_by(&:first)
      lines = []
      sequence = 0
      build = lambda do |entries|
        name = "lookup_node_#{sequence}"
        sequence += 1
        if entries.empty?
          lines << "def #{name} (_key : Nat) : Option String := none"
        elsif entries.one?
          key, value = entries.first
          lines << "def #{name} (key : Nat) : Option String := if key == #{key} then some #{value} else none"
        else
          pivot_index = entries.length / 2
          pivot_key, pivot_value = entries.fetch(pivot_index)
          left = build.call(entries[0...pivot_index])
          right = build.call(entries[(pivot_index + 1)..])
          lines << "def #{name} (key : Nat) : Option String := " \
                   "if key < #{pivot_key} then #{left} key else if key == #{pivot_key} then some #{pivot_value} else #{right} key"
        end
        name
      end
      root_name = build.call(rows)
      [lines, root_name]
    end

    def distinguish(artifact)
      unless artifact.is_a?(Hash) && artifact["status"] == "candidates_generated" &&
             artifact["table"].is_a?(Array) && !artifact["table"].empty?
        return { "schema_version" => 1, "kind" => "rails_formal_distinguishing_input",
                 "status" => "no_candidates_to_distinguish",
                 "surviving_candidate_ids" => Array(artifact && artifact["surviving_candidate_ids"]),
                 "unobserved_inputs" => "unknown" }
      end

      table = artifact.fetch("table")
      candidate_id = artifact.fetch("candidates").first.fetch("candidate_id")
      input = ["__ruby_lemma_unobserved_input__"]
      suffix = 0
      while table.any? { |row| row.fetch("input") == input }
        suffix += 1
        input = ["__ruby_lemma_unobserved_input_#{suffix}__"]
      end
      output = distinct_output(table.first.fetch("output"))
      key = Digest::SHA256.hexdigest(input.to_json).to_i(16)
      while table.any? { |row| Digest::SHA256.hexdigest(row.fetch("input").to_json).to_i(16) == key }
        suffix += 1
        input = ["__ruby_lemma_unobserved_input_#{suffix}__"]
        key = Digest::SHA256.hexdigest(input.to_json).to_i(16)
      end
      source = distinction_lean_source(table, key, output)
      theorem_names = %w[base_unobserved alternative_records_witness alternative_preserves_observations completions_differ]
      stdout, stderr, process = Open3.capture3("lean", "--stdin", stdin_data: source)
      reported = stdout.scan(/'([^']+)' (?:depends on axioms:|does not depend on any axioms)/).flatten
      axioms = stdout.scan(/depends on axioms:\s*\[([^\]]*)\]/).flatten.flat_map do |names|
        names.split(",").map(&:strip)
      end.uniq
      missing = theorem_names - reported
      forbidden = axioms - %w[propext Classical.choice Quot.sound]
      proof_status = process.success? && missing.empty? && forbidden.empty? && !stdout.match?(/sorryAx/) ? "lean_checked" : "unknown"
      alternative_id = Digest::SHA256.hexdigest(JSON.generate([candidate_id, input, output, "adversarial_completion"]))
      {
        "schema_version" => 1,
        "kind" => "rails_formal_distinguishing_input",
        "status" => proof_status == "lean_checked" ? "ambiguity_witness_found" : "proof_search_unknown",
        "surviving_candidate_ids" => [candidate_id, alternative_id],
        "candidate_space_complete" => false,
        "ambiguity_scope" => "consistent_completions_of_finite_lookup_table",
        "unobserved_inputs" => "unknown",
        "distinguishing_input" => input,
        "candidate_outputs" => [
          { "candidate_id" => candidate_id, "status" => "unknown_outside_observed_table", "output" => nil },
          { "candidate_id" => alternative_id, "status" => "hypothetical_completion", "output" => output }
        ],
        "alternative_candidate_kind" => "adversarial_completion_not_inferred",
        "proof" => { "status" => proof_status, "theorem_names" => theorem_names,
                     "reported_theorem_names" => reported, "axioms" => axioms,
                     "missing_theorems" => missing, "forbidden_axioms" => forbidden,
                     "source_sha256" => Digest::SHA256.hexdigest(source), "exit_code" => process.exitstatus,
                     "stdout" => stdout, "stderr" => stderr }
      }
    rescue SystemCallError => error
      { "schema_version" => 1, "kind" => "rails_formal_distinguishing_input", "status" => "proof_search_unknown",
        "candidate_space_complete" => false, "unobserved_inputs" => "unknown",
        "proof" => { "status" => "unknown", "reason" => "Lean invocation failed: #{error.class}" } }
    end

    def distinct_output(value)
      case value
      when nil then 0
      when true then false
      when false then true
      when Integer then value + 1
      when String then "#{value}__alternative__"
      when Array then value + ["__alternative__"]
      when Hash
        key = "__ruby_lemma_alternative__"
        key = "#{key}_" while value.key?(key)
        value.merge(key => true)
      else
        raise ArgumentError, "lookup output is not serializable"
      end
    end

    def distinction_lean_source(table, witness_key, output)
      entries = table.map do |row|
        key = Digest::SHA256.hexdigest(row.fetch("input").to_json).to_i(16)
        "(#{key}, #{row.fetch('output').to_json.inspect})"
      end
      [
        "set_option maxRecDepth 10000",
        "def lookup (table : List (Nat × String)) (key : Nat) : Option String :=",
        "  match table.find? (fun row => row.1 == key) with",
        "  | some row => some row.2",
        "  | none => none",
        "def base : List (Nat × String) := [#{entries.join(', ')}]",
        "def witnessKey : Nat := #{witness_key}",
        "def alternativeOutput : String := #{output.to_json.inspect}",
        "def alternative : List (Nat × String) := base ++ [(witnessKey, alternativeOutput)]",
        "theorem base_unobserved : lookup base witnessKey = none := by decide",
        "#print axioms base_unobserved",
        "theorem alternative_records_witness : lookup alternative witnessKey = some alternativeOutput := by decide",
        "#print axioms alternative_records_witness",
        "theorem alternative_preserves_observations : base.all (fun row => lookup alternative row.1 == some row.2) = true := by decide",
        "#print axioms alternative_preserves_observations",
        "theorem completions_differ : lookup base witnessKey ≠ lookup alternative witnessKey := by decide",
        "#print axioms completions_differ"
      ].join("\n") + "\n"
    end

    def lean_source(artifact)
      table = artifact.fetch("table")
      entries = table.map do |row|
        "(#{row.fetch('input').to_json.inspect}, #{row.fetch('output').to_json.inspect})"
      end
      if table.size > 32
        tree_lines, root = lean_lookup_tree(table)
        lines = ["set_option maxRecDepth 10000"]
        lines.concat(tree_lines)
        lines << "-- Lean keys are SHA-256(JSON input); Ruby replay still compares exact typed inputs."
        lines << "def lookup (key : Nat) : Option String := #{root} key"
        table.each_slice(16).with_index do |chunk, index|
          chunk_entries = chunk.map do |row|
            key = Digest::SHA256.hexdigest(row.fetch("input").to_json).to_i(16)
            "(#{key}, #{row.fetch('output').to_json.inspect})"
          end
          lines << "def table_#{index} : List (Nat × String) := [#{chunk_entries.join(', ')}]"
          lines << "theorem lookup_rows_hold_#{index} : table_#{index}.all (fun row => lookup row.1 == some row.2) = true := by decide"
          lines << "#print axioms lookup_rows_hold_#{index}"
        end
      else
        lines = [
          "set_option maxRecDepth 10000",
          "def lookup (table : List (String × String)) (key : String) : Option String :=",
          "  match table.find? (fun row => row.1 == key) with",
          "  | some row => some row.2",
          "  | none => none",
          "def table : List (String × String) := [#{entries.join(', ')}]"
        ]
        table.each_with_index do |row, i|
          key = row.fetch("input").to_json.inspect
          value = row.fetch("output").to_json.inspect
          lines << "theorem lookup_row_#{i} : lookup table #{key} = some #{value} := by decide"
          lines << "#print axioms lookup_row_#{i}"
        end
      end
      if table.size > 32
        unseen = "__unobserved__"
        unseen_hash = Digest::SHA256.hexdigest(JSON.generate([unseen])).to_i(16)
        while table.any? { |row| Digest::SHA256.hexdigest(row.fetch("input").to_json).to_i(16) == unseen_hash }
          unseen = "#{unseen}_"
          unseen_hash = Digest::SHA256.hexdigest(JSON.generate([unseen])).to_i(16)
        end
        lines << "theorem unseen_input_unknown : lookup #{unseen_hash} = none := by decide"
      else
        unseen = "__unobserved__"
        unseen = "#{unseen}_" while table.any? { |row| row.fetch("input").to_json == unseen }
        lines << "theorem unseen_input_unknown : lookup table #{unseen.inspect} = none := by decide"
      end
      lines << "#print axioms unseen_input_unknown"
      first = table.first
      mutated = case first.fetch("output")
                when Array then first.fetch("output") + ["__mutated__"]
                when String then "#{first.fetch('output')}__mutated__"
                when Integer then first.fetch("output") + 1
                when TrueClass, FalseClass then !first.fetch("output")
                else "__mutated__"
                end
      if table.size > 32
        key = Digest::SHA256.hexdigest(first.fetch("input").to_json).to_i(16)
        lines << "theorem mutated_output_differs : lookup #{key} ≠ some #{mutated.to_json.inspect} := by decide"
      else
        lines << "def mutated : List (String × String) := [(#{first.fetch('input').to_json.inspect}, #{mutated.to_json.inspect})]"
        lines << "theorem mutated_output_differs : lookup mutated #{first.fetch('input').to_json.inspect} ≠ some #{first.fetch('output').to_json.inspect} := by decide"
      end
      lines << "#print axioms mutated_output_differs"
      lines.join("\n") + "\n"
    end
  end
end
