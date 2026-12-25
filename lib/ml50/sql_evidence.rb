# frozen_string_literal: true

require_relative "../rails_formal/ml50_evidence"

module ML50
  module SqlEvidence
    module_function

    MUTATIONS = [
      ["m.active AND", "m.active OR"], ["m.role_id = p.role_id", "m.role_id IS NOT DISTINCT FROM p.role_id"],
      ["COUNT(*)", "COUNT(DISTINCT m.role_id)"], ["COUNT(p.weight)", "COUNT(*)"],
      ["SUM(p.weight)", "MAX(p.weight)"], ["matches DESC", "matches ASC"],
      ["resource ASC", "resource DESC"], ["p.scope COLLATE", "lower(p.scope) COLLATE"]
    ].map(&:freeze).freeze
    PINS = {
      "inputs" => "e559a133c66cbf4f9b7ff1319341bbd06c3c94a1535e17ea8b314b834078a1bb",
      "invalid" => "f87066310f2ba41f3b2c3047a9c49800159d93d49434d22fed504d8e3a27784e",
      "ir" => "49c2e0dc5101ebb98ebf1472b90c2574374359215d034cb4eea1bb3302a0dccb"
    }.freeze

    def aggregate(rows, op = nil)
      groups = Hash.new { |h, key| h[key] = [] }
      rows.take(2).product(rows.drop(2)).each do |(role, active), (other, allowed, scope, weight)|
        next unless role == other && (!role.nil? || op == "m.role_id = p.role_id")
        next unless op == "m.active AND" ? (active || allowed) : (active && allowed)

        key = op == "p.scope COLLATE" ? scope.downcase(:ascii) : scope
        groups[key] << [role, weight]
      end
      return "-" if groups.empty?

      results = groups.map do |key, pairs|
        weights = pairs.map(&:last).compact
        count = op == "COUNT(*)" ? pairs.map(&:first).uniq.size : pairs.size
        known = op == "COUNT(p.weight)" ? pairs.size : weights.size
        total = op == "SUM(p.weight)" ? weights.max : weights.sum
        [key, count, known, weights.empty? ? "_" : total]
      end
      results.sort! do |a, b|
        order = op == "matches DESC" ? a[1] <=> b[1] : b[1] <=> a[1]
        next order unless order.zero?

        op == "resource ASC" ? b[0].bytes <=> a[0].bytes : a[0].bytes <=> b[0].bytes
      end
      results.map { |row| row.join(":") }.join("|")
    end

    # Reconstruct psql's tuple-only output, including the empty result delimiters,
    # and the exact JSON emitted by the isolated PostgreSQL helper.
    def check_output!(entry, database, results)
      rows = results.map { |result| result == "-" ? ".\n" : result.tr("|", "\n") + "\n.\n" }.join
      version = JSON.generate(database.fetch("version"), ascii_only: true)
      errors = database.fetch("errors").map { |s| JSON.generate(s, ascii_only: true) }.join(", ")
      bytes = %({"version": #{version}, "rows": #{JSON.generate(rows, ascii_only: true)}, "errors": [#{errors}]}\n)
      argv = entry.fetch("argv")
      argv = argv.drop(2) if argv.first(2) == %w[wsl.exe -e]
      unless argv == %w[python3 -I -B tools/ml50_sql_pg.py] && entry["stdout"] == Digest::SHA256.hexdigest(bytes)
        raise "inconsistent PostgreSQL output"
      end
    end

    def validate!(report)
      PINS.each do |key, pin|
        digest = RailsFormal::ML50Evidence.canonical_contract_sha256({ "value" => report[key] })
        raise "changed SQL #{key}" unless digest == pin
      end
      rejected = [["m.active", "active"], ["p.allowed", "p.absent"], ["COUNT(*)", "random()"],
                  ["JOIN", "LEFT JOIN"], [";", "; SELECT 1;"], ['"C"', '"POSIX"']]
      unless report["seed"] == 117 && report["rejected"] == rejected &&
             report["reverse_sha256"] == "2167eb03179dd736100c36fb19335387e36aaa93dcdb8fb41f3776aed2e48202" &&
             Digest::SHA256.hexdigest(report.fetch("reverse")) == report["reverse_sha256"] &&
             report["generated_sha256"] == "3c807d4ab60ab3fa9326216b64b6b80b5003cb52d0123819e124c7b08321b75c" &&
             report.dig("db", "input_sha256") == "d1f0fc66509625c223f4b607116398af88f2521b007242ca128b8612cbe6df6f" &&
             report.dig("replay", "input_sha256") == "780cc68f3df9a609e9e56da7e600e6ee15638da43f40e7da023cfb443966153f"
        raise "unexpected SQL campaign"
      end
      inputs = report.fetch("inputs")
      expected = inputs.map { |rows| aggregate(rows) }
      raise "wrong SQL aggregation" unless expected == report.fetch("expected")

      witnesses = report.fetch("mutants")
      raise "wrong SQL mutations" unless witnesses.map { |m| m["change"] } == MUTATIONS

      batch = expected * 2
      replay = witnesses.map do |m|
        values = inputs.map { |rows| aggregate(rows, m["change"].first) }
        batch.concat(values)
        i = inputs.each_index.find { |j| values[j] != expected[j] }
        unless i && m["input"] == inputs[i] && m["actual"] == values[i] && m["expected"] == expected[i]
          raise "wrong SQL witness"
        end
        values[i]
      end
      check_output!(report["log"][1], report.fetch("db"), batch)
      check_output!(report["log"][2], report.fetch("replay"), replay)
    end
  end
end
