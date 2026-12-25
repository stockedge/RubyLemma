# frozen_string_literal: true

module ML50
  module RubyLeaveEvidence
    module_function

    DIAGNOSTICS = ["invalid approval signature", "dynamic send", "exception", "unresolved policy method"].freeze
    CONTRACT = {
      "inputs" => "be33211f0a1881e6304ecb7a8f0db4a7b325c9ca2d44d0a68f329f5edac76643",
      "ir" => "55613ac04d22a84f299d435a3427a31553e6298f2ba0780d644848ef99391636",
      "invalid" => "8194debcb08922dd4502d350c2d8197352044b3e105c2858ba1079e6e847678e"
    }.freeze
    CHANGES = [
      ["amount <= 500", "amount < 500"], ["    true\n", "    false\n"],
      ["(last - first).to_i + 1", "(last - first).to_i"], ["!enabled", "enabled.nil?"],
      ["amount / 10", "amount.quo(10).truncate"], ["amount >= 500", "amount > 500"],
      ["available - days", "available + days"], ["total, used)", "total, 0)"]
    ].freeze

    def result(row, mutation)
      manager, flag, total, used, y, m, d, yy, mm, dd, amount = row
      days = Date.new(yy, mm, dd).jd - Date.new(y, m, d).jd + (mutation == 2 ? 0 : 1)
      available = mutation == 7 ? total : [total - used, 0].max
      eligible = flag >= (mutation == 3 ? 1 : 2) && days.between?(1, available)
      approved = eligible && (manager == 1 ? mutation != 1 : amount <= (mutation == 0 ? 499 : 500))
      balance = available
      balance += mutation == 6 ? days : -days if approved
      fee = mutation == 4 ? (amount - amount.remainder(10)).div(10) : amount.div(10)
      fee += amount >= (mutation == 5 ? 501 : 500) ? 3 : 5
      [eligible ? 1 : 0, approved ? 1 : 0, days, balance, fee].join(" ")
    end

    def check!(entry, args, lines)
      unless entry["argv"].drop(1) == ["tools/ml50_ruby_driver.rb", *args] &&
             entry["stdout"] == Digest::SHA256.hexdigest(lines.join("\n") + "\n")
        raise "inconsistent CRuby #{args.first} output"
      end
    end

    def validate!(report)
      CONTRACT.each do |key, digest|
        actual = RailsFormal::ML50Evidence.canonical_contract_sha256("value" => report.fetch(key))
        raise "changed Ruby #{key}" unless actual == digest
      end
      log = report.fetch("log")
      core = report.fetch("rubycore")
      unless report["seed"] == 125 && report["sdk"].start_with?("ruby 4.0.10 ") &&
             report["versions"] == { "prism" => "1.8.2", "rbs" => "3.10.0", "date" => "3.5.1" } &&
             report["generated_sha256"] == "f241df19a809ca4a970d804dc16a4b1ffcc80ebacc0b9b73471424a4e119f9e9" &&
             Digest::SHA256.hexdigest(report.fetch("reverse")) == "3d8ed157dbb195dedd8b4fe4e22e5c0285f234df27ef8e6f73dc6c9968f2cbc7" &&
             core["source"] == "8c4c0f5ba99ac8424088500f38a6a0764dc7beb5740882f316280dbb17f33595" &&
             %w[cli core].all? { |key| core[key].to_s.match?(/\A[0-9a-f]{64}\z/) } &&
             log[6]["stdout"] == core["stdout"] && log[7]["argv"][1, 3] == ["import-ruby-dynamic", "--source", "{tmp}/core.rb"] &&
             log[8]["stdout"] == report.dig("policy", "sha256") &&
             log[32]["stdout"] == Digest::SHA256.hexdigest(report["sdk"] + "\n")
        raise "changed Ruby runtime or translation"
      end
      fixture = "test/fixtures/ml50/ruby125/leave.rb"
      rows = report.fetch("inputs")
      expected = report.fetch("expected")
      check!(log[0], ["parse"], [JSON.generate(report["ir"])])
      check!(log[2], ["run", fixture], expected)
      check!(log[3], ["run", "{tmp}/reverse.rb"], expected)
      check!(log[4], ["guards", "{tmp}/reverse.rb"], [JSON.generate(report["invalid"])])
      check!(log[5], ["ir"], [JSON.generate(report["migration"])])
      # Historical reports can be inspected, but bind! requires the typed diagnostics.
      legacy = report.dig("files", "tools/ml50_ruby_driver.rb") == "2fd9408a57c928188bee1a52737d0c1fd429be51fbe550ca609e1e708d780aa6"
      errors = legacy ? ["unreviewed method or type"] * 4 : DIAGNOSTICS
      raise "wrong rejection reasons" unless report["rejected"] == errors
      errors.each_with_index do |error, i|
        args = i.zero? ? [fixture, "{tmp}/leave.rbs"] : ["{tmp}/leave.rb", fixture + "s"]
        check!(log[11 + i], ["reject", *args], [error])
      end
      source = File.read(File.expand_path("../../#{fixture}", __dir__)).gsub("\r\n", "\n")
      CHANGES.each_with_index do |change, index|
        values = rows.map { |row| result(row, index) }
        i = values.each_index.find { |j| values[j] != expected[j] }
        witness = { "change" => change, "sha256" => Digest::SHA256.hexdigest(source.gsub(*change)),
                    "input" => rows.fetch(i), "expected" => expected[i], "actual" => values[i] }
        raise "wrong Ruby witness" unless report["mutants"][index].eql?(witness)
        check!(log[15 + 2 * index], ["run", "{tmp}/leave.rb"], values)
        check!(log[16 + 2 * index], ["run", "{tmp}/leave.rb"], [values[i]])
      end
    end
  end
end
