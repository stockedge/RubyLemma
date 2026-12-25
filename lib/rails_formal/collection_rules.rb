# frozen_string_literal: true

require "digest"
require "json"
require_relative "lookup_rules"

module RailsFormal
  module CollectionRules
    module_function

    def serializable_array?(value)
      value.is_a?(Array) && LookupRules.serializable?(value)
    end

    def same_members?(left, right)
      serializable_array?(left) && serializable_array?(right) && left.tally == right.tally
    end

    def unique_order?(members)
      serializable_array?(members) && (members.size <= 1 || members.uniq.size == 1)
    end

    def canonical_members(members)
      members.sort_by { |item| JSON.generate(item) }
    end

    def synthesize(rows, domain, target)
      result = { "schema_version" => 1, "kind" => "rails_formal_spec_candidate_set",
                 "target" => target, "domain" => domain, "candidates" => [],
                 "training_examples_checked" => [], "normative_approved" => false,
                 "search_scope" => "observed_inputs_only" }
      return result.merge("status" => "missing_example") if rows.empty?

      valid = rows.all? do |row|
        row["input"].is_a?(Array) && row["input"].all? { |value| LookupRules.serializable?(value) } &&
          serializable_array?(row["members"]) && serializable_array?(row["output"]) &&
          row["polarity"] == "to" && %w[contain_exactly eq].include?(row["constraint"])
      end
      return result.merge("status" => "unsupported_input") unless valid

      holds = rows.all? do |row|
        row["constraint"] == "eq" ? row["output"] == row["members"] : same_members?(row["output"], row["members"])
      end
      return result.merge("status" => "unsupported_input") unless holds

      result["training_examples_checked"] = rows
      groups = rows.group_by { |row| row["input"] }
      conflict = groups.values.find do |group|
        group.map { |row| row["members"] }.uniq.size > 1 &&
          group.select { |row| row["constraint"] == "eq" }.map { |row| row["output"] }.uniq.size > 1
      end
      eq_conflict = groups.values.find do |group|
        eqs = group.select { |row| row["constraint"] == "eq" }
        eqs.map { |row| row["output"] }.uniq.size > 1
      end
      member_conflict = groups.values.find { |group| group.map { |row| canonical_members(row["members"]) }.uniq.size > 1 }
      return result.merge("status" => "contradictory_expectations", "contradiction_subset" => eq_conflict || member_conflict || conflict) if eq_conflict || member_conflict

      table = groups.map do |input, group|
        observed = group.map { |row| row["output"] }.uniq
        return result.merge("status" => "contradictory_expectations", "contradiction_subset" => group) if observed.size > 1

        members = group.find { |row| row["constraint"] == "contain_exactly" }&.[]("members") || observed.first
        { "input" => input, "output" => observed.first, "members" => canonical_members(members) }
      end
      ordered = { "candidate_id" => Digest::SHA256.hexdigest(JSON.generate([target, "ordered", table])),
                  "kind" => "ordered_lookup", "table" => table.map { |row| row.slice("input", "output") },
                  "postcondition_expr" => "lookup(observed ordered outputs)",
                  "evidence_ids" => rows.map { |row| row["evidence_id"] }.uniq,
                  "normative_approved" => false }
      pinned = groups.any? do |_, group|
        group.any? { |row| row["constraint"] == "eq" } && group.any? { |row| !unique_order?(row["members"]) }
      end
      candidates = [ordered]
      unless pinned
        unordered = { "candidate_id" => Digest::SHA256.hexdigest(JSON.generate([target, "unordered", table])),
                      "kind" => "unordered_members",
                      "table" => table.map { |row| { "input" => row["input"], "output" => row["members"] } },
                      "postcondition_expr" => "same members as contain_exactly, order unspecified",
                      "evidence_ids" => rows.map { |row| row["evidence_id"] }.uniq,
                      "normative_approved" => false }
        candidates << unordered unless table.all? { |row| unique_order?(row["members"]) }
      end
      result.merge("status" => "candidates_generated", "candidates" => candidates,
                   "surviving_candidate_ids" => candidates.map { |row| row["candidate_id"] }, "table" => table)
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

    def distinguish(artifact)
      ids = Array(artifact["surviving_candidate_ids"])
      return { "schema_version" => 1, "kind" => "rails_formal_distinguishing_input",
               "status" => "no_candidates_to_distinguish", "surviving_candidate_ids" => ids } if ids.size < 2

      { "schema_version" => 1, "kind" => "rails_formal_distinguishing_input",
        "status" => "order_underspecified", "surviving_candidate_ids" => ids,
        "reason" => "contain_exactly does not specify order", "unobserved_inputs" => "unknown" }
    end

    def lean_source(artifact)
      table = artifact.fetch("table")
      lines = [
        "set_option maxRecDepth 10000",
        "def sameCounts (expected observed : List Int) : Bool :=",
        "  expected.length == observed.length &&",
        "    expected.all (fun x => expected.count x == observed.count x) &&",
        "    observed.all (fun y => expected.count y == observed.count y)"
      ]
      table.each_with_index do |row, i|
        next unless row["output"].all? { |item| item.is_a?(Integer) } && row["members"].all? { |item| item.is_a?(Integer) }

        observed = row.fetch("output").inspect.tr("[]", "[]")
        members = row.fetch("members").inspect
        lines << "theorem collection_row_#{i} : sameCounts #{members} #{observed} = true := by decide"
        lines << "#print axioms collection_row_#{i}"
      end
      first = table.first
      if first && first["members"].all? { |item| item.is_a?(Integer) }
        mutated = first.fetch("members") + [0]
        lines << "theorem extra_member_rejected : sameCounts #{first.fetch('members').inspect} #{mutated.inspect} = false := by decide"
        lines << "#print axioms extra_member_rejected"
      end
      lines.join("\n") + "\n"
    end
  end
end
