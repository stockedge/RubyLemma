# frozen_string_literal: true

require_relative "../rails_formal/ml50_evidence"

module ML50
  module JavaPolicyEvidence
    module_function

    CHANGES = [
      [" < ", " <= "], [" / ", " % "], ["+ 1", "- 1"], ["total >= 0", "total > 0"],
      ["return 2;", "return 3;"], ["r.name().length()", "r.name().codePointCount(0, r.name().length())"],
      ["+ score;", "- score;"]
    ].map(&:freeze).freeze
    PINS = {
      "inputs" => "5d7d8472a4aa6e429a4847a4c6a91348d70461e723501b6d3b391f32a9b5a19a",
      "invalid" => "03dce2957004f4ca44c938e07be04235416f042873db2bc11b602c14a956d578",
      "ir" => "a2589c0d24beae7e7008bc3e37525a0064584f7f4e93dd99f5200a2e914d3e58"
    }.freeze

    def signed(value, width)
      half = 1 << (width - 1)
      (value + half) % (half * 2) - half
    end

    def decision(row, op = nil)
      present, role, units, points, divisor, balance = row
      return "NullPointerException" if present.zero? || units.nil? || role == -1

      size = units.length
      # Only paired UTF-16 surrogates contract under the codePointCount mutant.
      if op == "r.name().length()"
        size -= units.each_cons(2).count { |a, b| a.between?(0xd800, 0xdbff) && b.between?(0xdc00, 0xdfff) }
      end
      minimum = role.zero? || op == "return 2;" ? 3 : 2
      return "deny" if size < minimum || (op == " < " && size == minimum)
      return "ArithmeticException" if divisor.zero?

      numerator = signed(points + (op == "+ 1" ? -1 : 1), 32)
      quotient = Rational(numerator, divisor).truncate
      score = signed(op == " / " ? numerator.remainder(divisor) : quotient, 32)
      total = signed(balance + (op == "+ score;" ? -score : score), 64)
      allow = op == "total >= 0" ? total.positive? : total >= 0
      "#{allow ? 'allow' : 'deny'} #{score} #{total}"
    end

    def validate!(report)
      PINS.each do |field, pin|
        digest = RailsFormal::ML50Evidence.canonical_contract_sha256({ "value" => report[field] })
        raise "changed Java #{field}" unless digest == pin
      end
      rejected = CHANGES.first(2) + [["long total", "double total"], ['"deny"', '"allow"'], ["return 3;", "return 2 + 1;"]]
      unless report["javac"] == "javac 21.0.12.1" && report["java"].to_s.split[1] == "21.0.12.1" &&
             report["rejected"] == rejected && report["seed"] == 113 &&
             report["generated_sha256"] == "9847e6309a6c90596f47b96684361e51054b0689458523cf532771cc67868667" &&
             report["reverse_sha256"] == "0d77736ed8b710b3660586db4a73df3c737e3e89a99c4e485e4a47f297d037f7" &&
             Digest::SHA256.hexdigest(report.fetch("reverse")) == report["reverse_sha256"]
        raise "invalid Java toolchain, frontend or generation"
      end
      rows = report.fetch("inputs")
      expected = rows.map { |row| decision(row) }
      raise "wrong Java policy oracle" unless report["expected"] == expected

      streams = [expected + ["guard"] * 8, expected]
      witnesses = report.fetch("mutants")
      raise "wrong Java campaign" unless witnesses.map { |m| m["change"] } == CHANGES

      witnesses.each do |m|
        results = rows.map { |row| decision(row, m["change"].first) }
        i = rows.each_index.find { |j| results[j] != expected[j] }
        raise "wrong Java replay" unless i && m["input"] == rows[i] && m["actual"] == results[i] && m["expected"] == expected[i]

        streams.push(results, [results[i]])
      end
      log = report.fetch("log")
      streams.each_with_index do |values, n|
        build, run = log.fetch(12 + n * 2), log.fetch(13 + n * 2)
        dir = run.fetch("argv")[4]
        unless dir.to_s.match?(/\A\{tmp\}\/tmp\w+\z/) &&
               build["argv"] == %w[javac --release 21 -encoding UTF-8 -proc:none -Werror -classpath] +
                                [dir, "-d", dir, "#{dir}/Policy.java"] &&
               run["argv"] == %w[java -Duser.language=en -Dfile.encoding=UTF-8 -cp] + [dir, "Main"] &&
               run["stdout"] == Digest::SHA256.hexdigest(values.join("\n") + "\n")
          raise "invalid Java compile or run log #{n}"
        end
      end
    end
  end
end
