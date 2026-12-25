# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  # GEN-02.W1: group concrete Gen01 expectations by structural target, single
  # argument type, and output type. Original expectation rows and their input
  # arrays are retained unchanged; conflicts and exclusions are reported
  # separately in deterministic order.
  module Gen02
    TYPES = %w[Int Bool].freeze

    module_function

    def group(evidence)
      raise ArgumentError, "evidence must be a Hash" unless evidence.is_a?(Hash)

      rows = evidence["expectations"]
      exclusions = evidence["exclusions"]
      raise ArgumentError, "evidence expectations must be an Array" unless rows.is_a?(Array)
      raise ArgumentError, "evidence exclusions must be an Array" unless exclusions.is_a?(Array)

      buckets = Hash.new { |hash, key| hash[key] = [] }
      rejected = []

      rows.each do |row|
        reason = rejection_reason(row)
        if reason
          rejected << rejected_exclusion(row, reason)
          next
        end
        context = row.slice("precondition", "pre_state", "evaluation_time")
        key = [row["target"], type_name(row["input"].first), type_name(row["expected"]), JSON.generate(canonical(context))]
        buckets[key] << row
      end

      groups = buckets.keys.sort.map do |key|
        {
          "id" => group_id(key),
          "target" => key[0],
          "input_type" => key[1],
          "output_type" => key[2],
          "context" => JSON.parse(key[3]),
          "expectations" => buckets.fetch(key).sort_by { |row| expectation_order(row) }
        }
      end

      conflicts = buckets.keys.sort.flat_map do |key|
        conflict_entries(key, buckets.fetch(key))
      end

      all_exclusions = (exclusions + rejected).sort_by { |row| exclusion_order(row) }
      { "groups" => groups, "conflicts" => conflicts, "exclusions" => all_exclusions }
    end

    def canonical(value)
      case value
      when Hash then value.sort.to_h.transform_values { |v| canonical(v) }
      when Array then value.map { |v| canonical(v) }
      else value
      end
    end

    def type_name(value)
      return "Int" if value.is_a?(Integer)

      "Bool" if value == true || value == false
    end

    def rejection_reason(row)
      return "invalid_expectation_record" unless row.is_a?(Hash)
      return "missing_source_id" unless row["id"].is_a?(String) && !row["id"].empty?
      return "invalid_target" unless row["target"].is_a?(String) && !row["target"].empty?

      input = row["input"]
      return "invalid_input" unless input.is_a?(Array)
      return "unsupported_input_arity" unless input.length == 1
      return "unsupported_input_type" unless TYPES.include?(type_name(input.first))
      return "unsupported_output_type" unless TYPES.include?(type_name(row["expected"]))
      return "unsupported_polarity" unless row["positive"] == true || row["positive"] == false

      nil
    end

    def rejected_exclusion(row, reason)
      base = row.is_a?(Hash) ? row : {}
      { "kind" => "unsupported" }.merge(base).merge("reason" => reason)
    end

    def conflict_entries(key, rows)
      target, input_type, output_type = key
      rows.group_by { |row| JSON.generate(row["input"]) }.sort_by(&:first).filter_map do |_input_key, bucket|
        next unless conflict_bucket?(bucket, output_type)

        ordered = bucket.sort_by { |row| expectation_order(row) }
        {
          "target" => target,
          "input_type" => input_type,
          "output_type" => output_type,
          "input" => ordered.first["input"],
          "source_ids" => ordered.map { |row| row["id"] }.uniq.sort,
          "reason" => "contradictory_expectations_for_same_input",
          "expectations" => ordered
        }
      end
    end

    def conflict_bucket?(rows, output_type)
      rows.combination(2).any? { |left, right| contradictory_pair?(left, right, output_type) }
    end

    def contradictory_pair?(left, right, output_type)
      lp = left["positive"]
      rp = right["positive"]
      return left["expected"] != right["expected"] if lp && rp
      return left["expected"] == right["expected"] if lp != rp

      output_type == "Bool" && left["expected"] != right["expected"]
    end

    def expectation_order(row)
      [
        JSON.generate(row["input"]),
        row["positive"] ? 0 : 1,
        JSON.generate(row["expected"]),
        row["id"].to_s,
        row["line"].to_i
      ]
    end

    def exclusion_order(row)
      return ["", 0, "", "", "", JSON.generate(row)] unless row.is_a?(Hash)

      [
        row["path"].to_s,
        row["line"].to_i,
        row["id"].to_s,
        row["reason"].to_s,
        row["kind"].to_s,
        JSON.generate(row)
      ]
    end

    def group_id(key)
      Digest::SHA256.hexdigest(JSON.generate(key))
    end
  end
end
