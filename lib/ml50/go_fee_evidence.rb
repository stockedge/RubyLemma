# frozen_string_literal: true

module ML50
  module GoFeeEvidence
    module_function

    GUARD = <<~GO

      func Valid(k int, b,d int64) bool {
          if k < 0 || k > 4 { return false }
          const top = int64(^uint(0) >> 1)
          return b >= -top-1 && b <= top && d >= -top-1 && d <= top
      }
    GO
    CHANGES = [
      ['return "absent"', 'return "invalid"'], ['return "invalid"', 'return "denied"'],
      ["!account.Active", "account.Active"], ["left[1] += 7", "left[0] += 7"],
      ["ledger[1:]", "ledger[0:]"], ["+= 7", "+= 8"], ["net / parts", "net % parts"],
      ["net % parts", "net / parts"]
    ].freeze
    CONTRACT = {
      "inputs" => "7f88cd2d3c9fa813b6e534ba6f5849ff0d8c55a5be662eaa4a70641ebde0321a",
      "ir" => "55b0f0aedc5d97d9da686183d24289d174029c86a3a625220147fcb7235ca225",
      "invalid" => "9bf9c46db91875b834566f8996fa7936f2107f275275555d8afdef89194db391",
      "rejected" => "b7159603ec6ec722552a091baf44b9ce5adecaf3c2ce6fd5c1af7f83ace910af"
    }.freeze

    def result(row, mutation)
      bits, kind, base, parts = row
      kind = 7 - kind if mutation == 2 && kind >= 3
      if kind < 4
        status = %w[absent invalid invalid denied][kind]
        status = "invalid" if mutation == 0 && kind.zero?
        status = "denied" if mutation == 1 && [1, 2].include?(kind)
        return "#{status} 0 0 0"
      end
      return "panic-divzero" if parts.zero?

      half = 1 << (bits - 1)
      wrap = ->(n) { (n + half) % (2 * half) - half }
      ledger = mutation == 3 ? base : wrap.call(base + (mutation == 5 ? 8 : 7))
      net = mutation == 4 ? 0 : ledger
      quotient = net.abs / parts.abs * (net * parts < 0 ? -1 : 1)
      remainder = net - quotient * parts
      q = wrap.call(quotient)
      "paid #{mutation == 6 ? remainder : q} #{mutation == 7 ? q : remainder} #{ledger}"
    end

    def batch!(entry, program, rows, values, guards)
      bits = rows.first.first
      calls = rows + guards
      data = [calls.size, *calls.map { |row| row.drop(1).join(" ") }].join("\n") + "\n"
      output = [bits, *values, *(["guard"] * guards.size)].join("\n") + "\n"
      unless entry["arch"] == (bits == 32 ? "386" : "amd64") &&
             entry["program"] == Digest::SHA256.hexdigest(program) &&
             entry["stdin"] == Digest::SHA256.hexdigest(data) &&
             entry["stdout"] == Digest::SHA256.hexdigest(output)
        raise "inconsistent Go batch for #{bits} bits"
      end
    end

    def validate!(report)
      CONTRACT.each do |key, digest|
        actual = RailsFormal::ML50Evidence.canonical_contract_sha256("value" => report.fetch(key))
        raise "changed Go #{key}" unless actual == digest
      end
      unless report["seed"] == 123 &&
             Digest::SHA256.hexdigest(report.fetch("reverse")) == "017081df3a2a2ab3254b891a6a610787bc84d79978984ccd4aa1e2c4733c89c3" &&
             report["generated_sha256"] == "25ee5c24a8f0e1fb8769f0b60f199558ac31fe87ac6005866d6da3ab6510cbf3"
        raise "changed Go translation"
      end
      source = File.read(File.expand_path("../../test/fixtures/ml50/go123/fee.go", __dir__)).gsub("\r\n", "\n")
      logs = report.fetch("log").select { |l| l["arch"] }
      raise "missing Go batches" unless logs.size == 36
      rows = report.fetch("inputs").group_by(&:first)
      guards = report.fetch("invalid").group_by(&:first)
      expected = rows.transform_values { |rs| rs.map { |row| result(row, nil) } }
      [source + GUARD, report.fetch("reverse")].each do |program|
        rows.each { |bits, rs| batch!(logs.shift, program, rs, expected[bits], guards[bits]) }
      end
      CHANGES.each_with_index do |change, index|
        variant = source.gsub(*change)
        witnesses = rows.map do |bits, rs|
          values = rs.map { |row| result(row, index) }
          batch!(logs.shift, variant + GUARD, rs, values, guards[bits])
          i = values.each_index.find { |j| values[j] != expected[bits][j] }
          { "input" => rs.fetch(i), "expected" => expected[bits][i], "actual" => values[i] }
        end
        witnesses.each do |w|
          batch!(logs.shift, variant + GUARD, [w["input"]], [w["actual"]], guards[w["input"].first])
        end
        record = witnesses.first.merge("change" => change, "sha256" => Digest::SHA256.hexdigest(variant),
                                       "amd64" => witnesses.last)
        raise "incorrect Go mutant #{index}" unless report["mutants"][index].eql?(record)
      end
    end
  end
end
