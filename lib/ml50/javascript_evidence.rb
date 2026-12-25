# frozen_string_literal: true

require_relative "../rails_formal/ml50_evidence"

module ML50
  module JavaScriptEvidence
    module_function

    CHANGES = [
      ["=== undefined", "== undefined"], ["id === expected", "id == expected"],
      ["!!cost", "cost != null"], ["quota -", "quota +"], [" >= 0n ?", " > 0n ?"],
      ["active &&", "active ||"], ["BigInt(cost) >= 0n &&", "true &&"],
      ["active &&", "BigInt(cost) >= 0n && active &&"]
    ].map(&:freeze).freeze
    COSTS = { "space" => 0, "empty" => 0, "zero" => 0, "one" => 1, "two" => 2, "negative" => -5 }.freeze
    PINS = {
      "inputs" => "3d0a4c751f21fa13098433c869ae7caf066f01c6f716f4e8a9ee9c403e0cefda",
      "invalid" => "353e50d534b36e89c15fc47e958e4411d2fda21d88075734f07d504d3b47feaf",
      "ir" => "73991b808335e0e7d549eb58efcc48c04f35f4fa508838231fa0790952a98515"
    }.freeze

    def numeric(token)
      bits = Integer(token[1..], 10)
      token.start_with?("n") ? [bits].pack("Q>").unpack1("G") : bits
    end

    def authorize(row, replacement = nil)
      active, key, target, cost, quota = row
      return "missing" if key == "undef" || (key == "null" && replacement == "== undefined")
      return "revoked" if key == "null"

      absent = %w[undef null].include?(cost)
      if replacement == "BigInt(cost) >= 0n && active &&"
        return "TypeError" if absent
        return "SyntaxError" if cost == "malformed"
      end
      return "allow" if replacement == "active ||" && active == 1
      return "deny" if active.zero? && replacement != "active ||"
      return "deny" if key[0] != target[0] && replacement != "id == expected"
      return "deny" unless numeric(key) == numeric(target)
      return "deny" if absent || (replacement != "cost != null" && %w[empty b0].include?(cost))
      return "SyntaxError" if cost == "malformed"

      amount = COSTS.fetch(cost) { Integer(cost[1..], 10) }
      return "deny" if amount.negative? && replacement != "true &&"

      remaining = replacement == "quota +" ? quota + amount : quota - amount
      remaining >= (replacement == " > 0n ?" ? 1 : 0) ? "allow" : "deny"
    end

    def validate!(report)
      PINS.each do |field, pin|
        digest = RailsFormal::ML50Evidence.canonical_contract_sha256({ "value" => report[field] })
        raise "changed JavaScript #{field}" unless digest == pin
      end
      unless report["node"] == "v24.18.0" && report["seed"] == 115 && report["rejected"] == CHANGES.values_at(1, 3) &&
             report["generated_sha256"] == "51c784cc8b13b0bfbd9d03f8da56e0acf80ab3c6bdc00dbf4089b3f5e7c75bd9" &&
             report["reverse_sha256"] == "e64a434a32913e62ba45671992960443d55135d00a7e1e439b47fb01b6763359" &&
             Digest::SHA256.hexdigest(report.fetch("reverse")) == report["reverse_sha256"]
        raise "invalid JavaScript runtime, frontend or generated program"
      end
      rows = report.fetch("inputs")
      expected = rows.map { |row| authorize(row) }
      raise "incorrect JavaScript oracle" unless report["expected"] == expected

      streams = [expected + ["TypeError"] * 8, expected]
      witnesses = report.fetch("mutants")
      raise "wrong JavaScript campaign" unless witnesses.map { |m| m["change"] } == CHANGES

      witnesses.each do |m|
        values = rows.map { |row| authorize(row, m["change"].last) }
        i = rows.each_index.find { |j| values[j] != expected[j] }
        unless i && m["input"] == rows[i] && m["expected"] == expected[i] && m["actual"] == values[i]
          raise "invalid JavaScript witness"
        end
        streams.push(values, [values[i]])
      end
      streams.each_with_index do |values, i|
        entry = report.fetch("log").fetch(9 + i)
        unless entry["argv"] == %w[node adapters/ml50/javascript/run.mjs {tmp}/policy.mjs] &&
               entry["stdout"] == Digest::SHA256.hexdigest(values.join("\n") + "\n")
          raise "incorrect Node output log #{i}"
        end
      end
    end
  end
end
