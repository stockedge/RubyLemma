# frozen_string_literal: true

require_relative "../rails_formal/ml50_evidence"
require_relative "native_json"

module ML50
  module PhpEvidence
    module_function

    CHANGES = [
      ["strict_types=1", "strict_types=0"], ["$token === null", "$token == null"],
      ["$token == 0", "$token === 0"], ["$token !== 1", "$token != 1"],
      ["1 => 7", "1 => 8"], ['"01" => 11', '"1" => 11'],
      ["$base + $extra", "$base - $extra"], ["$token == null", "$token === null"]
    ].map(&:freeze).freeze
    PINS = {
      "inputs" => "7fb0d59100c9a344be5e12109bc8fd7c885f67394e0a0eba6da433a07b8f0222",
      "ir" => "25b32b3a834582a772ec430811a604ff3a27361295e647fd757c4a7da27f7991",
      "invalid" => "5b7baeb173849fb5331b8143dd15b500e1d389a386016391c9d25e4e750894cc",
      "rejected" => "e972f5f7d3c5e14547b4d5b9a0ed38eeba9d87f663279dd43fbfaeca455d0dbd",
      "compiler" => "ef85141bbf20fcd8b919ebf009d01b80443a0df5d843b37756edbfbcee27e3c0"
    }.freeze

    def charge(base, key, edit)
      # In this domain only the strings "0" and "1" become integer keys.
      key = key.to_i if %w[0 1].include?(key)
      fees = { 1 => edit == "1 => 7" ? 8 : 7, "01" => 11, 0 => 3 }
      fees[1] = fees.delete("01") if edit == '"01" => 11'
      return "unpriced" unless fees.key?(key)

      base = { true => 1, "10" => 10, 10.0 => 10 }.fetch(base, base) if edit == "strict_types=1"
      return "type-error" unless base.is_a?(Integer)

      total = base + (edit == "$base + $extra" ? -fees[key] : fees[key])
      total.between?(-2**63, 2**63 - 1) ? "paid:#{total}" : "overflow"
    end

    def decision(row, edit = nil)
      base, token, key = row
      loose = token.nil? || token == 0 || token == ""
      flags = if token.nil? then "1:1"
              elsif !loose then "0:0"
              elsif edit == "$token === null" then "1:1"
              elsif edit == "$token == null" then "0:0"
              else "1:0"
              end
      result = if token.nil? || (edit == "$token === null" && loose)
                 "missing"
               elsif token == 0 || (token == "0" && edit != "$token == 0")
                 "revoked"
               elsif token == 1 || (edit == "$token !== 1" && %w[1 01].include?(token))
                 charge(base, key, edit)
               else
                 "denied"
               end
      "#{flags} #{result}"
    end

    def validate!(report)
      PINS.each do |key, pin|
        digest = RailsFormal::ML50Evidence.canonical_contract_sha256({ "value" => report[key] })
        raise "changed PHP #{key}" unless digest == pin
      end
      log = report.fetch("log")
      unless report["seed"] == 122 && log[0]["stdout"] == "377d8adaacc5931607988b5f92dc178045885cc2e989a40eff5745549187ae46" &&
             report["generated_sha256"] == "208d35ea05c72bc6536ad7d677fb0d397b0748b97c5a4f4041ecbcf5df0aa5aa" &&
             report["reverse_sha256"] == "0e92d0ec284756ad543dd32e645722b9681c6fbb7d16b67671b9200eea8888f2" &&
             Digest::SHA256.hexdigest(report.fetch("reverse")) == report["reverse_sha256"]
        raise "changed PHP parser or generation"
      end
      rows = report.fetch("inputs")
      expected = rows.map { |row| decision(row) }
      raise "wrong PHP decision" unless expected == report["expected"]

      mutants = report.fetch("mutants")
      raise "wrong PHP mutation set" unless mutants.map { |m| m["change"] } == CHANGES

      batch = [expected, expected, ["guard"] * 7]
      replay = mutants.map do |m|
        values = rows.map { |row| decision(row, m["change"].first) }
        batch << values
        i = rows.each_index.find { |k| values[k] != expected[k] }
        unless i && m["input"] == rows[i] && m["actual"] == values[i] && m["expected"] == expected[i]
          raise "wrong PHP counterexample"
        end
        [values[i]]
      end
      [batch, replay].each_with_index do |answers, i|
        payload = report.fetch("compiler").merge("answers" => answers)
        entry = log.fetch(i + 2)
        unless entry["argv"] == log[0]["argv"] && entry["argv"].last(4) == %w[python3 -I -B tools/ml50_php_native.py] &&
               entry["stdout"] == Digest::SHA256.hexdigest(NativeJSON.encoded(payload) + "\n")
          raise "wrong PHP output log #{i}"
        end
      end
    end
  end
end
