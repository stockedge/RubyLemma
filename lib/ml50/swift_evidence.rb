# frozen_string_literal: true

require_relative "native_json"

module ML50
  module SwiftEvidence
    module_function

    CONTRACT = {
      "inputs" => "f31fa43d7d944781b12d9f35767a784741834210b182863350c2ab39ca80bc53",
      "invalid" => "8f93d8ca0ab7ba3fd4a9d00a024da9214000f10fdc9d3bd569b7ba24d3cc9ac5",
      "ir" => "5ee5c54b5a73bfee2b8c835d8575a35b751f02f15bad293a91913b037776feb4"
    }.freeze
    GUARD = <<~SWIFT

      func valid(_ fields: [Substring]) -> (Int,Int,Int)? {
          guard fields.count == 3, let k = Int(fields[0]), (0...2).contains(k),
                let a = Int(fields[1]), let b = Int(fields[2]) else { return nil }
          return (k,a,b)
      }
    SWIFT
    CHANGES = [
      ['return "missing"', 'return "denied"'], ["<= 500", "< 500"], [">= 0 &&", "> 0 &&"],
      ["reviewer: approved = copy.amount >= 0", "reviewer: approved = copy.amount > 0"],
      ["visits += 1", "visits += 2"], ["var copy = original", "var copy = Request(amount: amount, audit: Audit())"],
      ["&+ delta", "&- delta"], ['\(original.amount)', '\(copy.amount)']
    ].freeze

    def result(row, mutation)
      role, amount, delta = row
      sum = amount + delta
      checked = sum.between?(-2**63, 2**63 - 1) ? sum : "trap"
      return "#{mutation.zero? ? 'denied' : 'missing'} #{checked}" if role.zero?

      # The mutant changes the wrapping operation only. checked() still adds.
      copy = ((mutation == 6 ? amount - delta : sum) + 2**63) % (2**64) - 2**63
      approved = if role == 1
                   copy.between?(mutation == 2 ? 1 : 0, mutation == 1 ? 499 : 500)
                 else
                   copy >= (mutation == 3 ? 1 : 0)
                 end
      visits = { 4 => 2, 5 => 0 }.fetch(mutation, 1)
      [approved ? 1 : 0, mutation == 7 ? copy : amount, copy, visits, checked].join(" ")
    end

    def build(record, program, opt, lines, signals = [])
      binary = record.fetch("binary")
      digest = Digest::SHA256.hexdigest(program)
      unless binary.match?(/\A[0-9a-f]{64}\z/) && record["program"] == digest &&
             record["opt"] == opt && record["signals"] == signals
        raise "inconsistent Swift compilation"
      end
      { "lines" => lines, "opt" => opt, "signals" => signals, "program" => digest, "binary" => binary }
    end

    def validate!(report, traps)
      CONTRACT.each do |key, digest|
        # The original archived frontend included process addresses in its AST hash.
        if key == "ir" && report.dig("files", "tools/ml50_swift_native.py") == "34131f67eddc28b9438d1cecd69f5f4a9cb3f39ebc169721aad7fa6f9887468a"
          digest = "52665bcb331f0ffc0bf705d63e90266a6b4dea7aeceaf8003b456c3507a528bf"
        end
        actual = RailsFormal::ML50Evidence.canonical_contract_sha256("value" => report.fetch(key))
        raise "changed Swift #{key}" unless actual == digest
      end
      logs = report.fetch("log").select { |l| l["argv"].last == "tools/ml50_swift_native.py" }
      unless report["seed"] == 126 && logs.size == 3 &&
             report.dig("compiler", "flags") == %w[swiftc -swift-version 6 -warnings-as-errors] &&
             Digest::SHA256.hexdigest(report.fetch("reverse")) == "6d1cc65d95995fb926aeb07cf7c9b9a5db7bfd3911bd8dd1609d279db1b51550" &&
             report["generated_sha256"] == "1fbfd136350c2e086565fff3446f382731696500be57afa5c9027fbabf27402c"
        raise "changed Swift translation"
      end
      source = File.read(File.expand_path("../../test/fixtures/ml50/swift126/decision.swift", __dir__)).gsub("\r\n", "\n")
      builds = report.fetch("builds")
      rows = report.fetch("inputs")
      expected = report.fetch("expected")
      guarded = expected + ["guard"] * report.fetch("invalid").size
      answers = %w[-Onone -O].product([source + GUARD, report.fetch("reverse")]).map.with_index do |(opt, code), i|
        build(builds.fetch(i), code, opt, guarded, traps)
      end
      replay = CHANGES.map.with_index do |change, index|
        code = source.sub(*change)
        values = rows.map { |row| result(row, index) }
        i = values.each_index.find { |j| values[j] != expected[j] }
        witness = { "change" => change, "sha256" => Digest::SHA256.hexdigest(code),
                    "input" => rows.fetch(i), "expected" => expected[i], "actual" => values[i] }
        raise "wrong Swift witness" unless report["mutants"][index].eql?(witness)
        answers << build(builds.fetch(4 + index), code + GUARD, "-Onone", values)
        build(report.fetch("replay").fetch(index), code + GUARD, "-O", [values[i]])
      end
      raise "wrong Swift replay" unless report.fetch("replay") == replay
      frontend = { "ir" => report.fetch("ir"), "errors" => report.fetch("rejected") }
      [frontend, { "answers" => answers }, { "answers" => replay }].each_with_index do |batch, index|
        output = NativeJSON.encoded(report.fetch("compiler").merge(batch)) + "\n"
        raise "wrong Swift batch #{index}" unless logs[index]["stdout"] == Digest::SHA256.hexdigest(output)
      end
    end
  end
end
