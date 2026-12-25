# frozen_string_literal: true

require_relative "../rails_formal/ml50_evidence"
require_relative "native_json"

module ML50
  module PascalEvidence
    module_function

    VALID = <<~PAS
      function Valid(a,b,c:Int64):Boolean;
      begin Result:=(a>=0) and (a<=1) and
        (b>=0) and (b<=2) and (c>=Low(SmallInt)) and (c<=High(SmallInt)) end;
    PAS
    CHANGES = [
      ["Exit('nil')", "Exit('blocked')"], ["[Regular, Premium]", "[Premium]"],
      ["Tier = Premium", "Tier = Regular"], ["Amount - 5", "Amount - 6"],
      ["Amount + 9", "Amount + 8"], ["Exit('zero')", "Exit('nil')"],
      ["Net div", "Net mod"], ["Net mod", "Net div"]
    ].map(&:freeze).freeze
    PINS = {
      "inputs" => "ff4f65a9fa265efff513a1d90a7cb508b29354523739914f5c3dfe8a4c94c218",
      "ir" => "298fd55094779e0964ec8968710658450630438c2c3f8bb4f6f8b43a981f4499",
      "invalid" => "33e34046a5e5a4876bd319fa039cb59d0a105beb6ce7fb3a70b901e887cc2237"
    }.freeze

    def settle(row, op = nil)
      present, tier, amount, parts = row
      return op == "Exit('nil')" ? "blocked" : "nil" if present.zero?
      return "blocked" if tier.zero? || (tier == 1 && op == "[Regular, Premium]")

      premium = tier == (op == "Tier = Premium" ? 1 : 2)
      net = amount + (premium ? (op == "Amount - 5" ? -6 : -5) : (op == "Amount + 9" ? 8 : 9))
      return "overflow" unless net.between?(-2**63, 2**63 - 1)
      return op == "Exit('zero')" ? "nil" : "zero" if parts.zero?
      return "overflow" if net == -2**63 && parts == -1

      residue = net.remainder(parts)
      quotient = (net - residue) / parts
      share = op == "Net div" ? residue : quotient
      return "range" unless share.between?(-32768, 32767)

      "#{share} #{op == 'Net mod' ? quotient : residue}"
    end

    def verify_build!(lane, log, programs, streams)
      flags = lane.fetch("flags")
      unless flags.size == 6 && flags.last.match?(%r{\A-Fu(?:/tmp/ml50-pascal-[\w-]+)?/usr/lib/x86_64-linux-gnu/fpc/3\.2\.2/units/x86_64-linux/rtl\z}) &&
             lane["compiler"].to_s.match?(/\A[0-9a-f]{64}\z/)
        raise "wrong Pascal compiler or RTL"
      end
      driver = File.binread(File.expand_path("../../tools/ml50_pascal_driver.pas", __dir__)).gsub("\r\n", "\n")
      output = lane.fetch("output").each_with_index.map do |item, i|
        source = driver.sub("{FUNCTIONS}") { programs.fetch(i) }
        values = streams.fetch(i)
        unless item["source"] == Digest::SHA256.hexdigest(source) && item["binary"].to_s.match?(/\A[0-9a-f]{64}\z/) &&
               item["observed"] == Digest::SHA256.hexdigest(NativeJSON.encoded(values))
          raise "wrong Pascal input or output digest #{i}"
        end
        { "source" => item["source"], "binary" => item["binary"], "lines" => values }
      end
      payload = lane.slice("version", "compiler", "flags").merge("output" => output)
      argv = log.fetch("argv")
      argv = argv.drop(2) if argv.first(2) == %w[wsl.exe -e]
      unless argv == %w[python3 -I -B tools/ml50_pascal_native.py] &&
             log["stdout"] == Digest::SHA256.hexdigest(NativeJSON.encoded(payload) + "\n")
        raise "wrong Pascal native log"
      end
    end

    def validate!(report)
      PINS.each do |key, pin|
        digest = RailsFormal::ML50Evidence.canonical_contract_sha256({ "value" => report[key] })
        raise "changed Pascal #{key}" unless digest == pin
      end
      unless report["seed"] == 120 && report["reverse_sha256"] == "166cbece687417c84b12d4cb6b49b371e160b800fb094877192e88a7df6b7e5e" &&
             Digest::SHA256.hexdigest(report.fetch("reverse")) == report["reverse_sha256"] &&
             report["generated_sha256"] == "25c0807478b56b659ca5ec6db274fa84c04c25b15d83778807bdc0aecedf7b21"
        raise "changed Pascal generation"
      end
      rows = report.fetch("inputs")
      expected = rows.map { |r| settle(r) }
      raise "incorrect Pascal observation" unless report["expected"] == expected

      witnesses = report.fetch("mutants")
      raise "wrong Pascal mutation set" unless witnesses.map { |m| m["change"] } == CHANGES

      source = File.binread(File.expand_path("../../test/fixtures/ml50/pascal120/settle.pas", __dir__)).gsub("\r\n", "\n")
      programs = [VALID + source, report.fetch("reverse")]
      streams = [expected + ["guard"] * 6] * 2
      replays = witnesses.each_with_index.map do |m, j|
        old, replacement = m["change"]
        variant = source.sub(old, replacement)
        programs << VALID + variant
        values = rows.map { |r| settle(r, old) }
        streams << values
        i = rows.each_index.find { |k| values[k] != expected[k] }
        unless i && m["input"] == rows[i] && m["expected"] == expected[i] && m["actual"] == values[i] &&
               m["sha256"] == Digest::SHA256.hexdigest(variant) &&
               report.dig("compiler", "output", j + 2, "binary") == report.dig("replay", "output", j, "binary")
          raise "wrong Pascal counterexample #{j}"
        end
        [values[i]]
      end
      verify_build!(report["compiler"], report["log"][1], programs, streams)
      verify_build!(report["replay"], report["log"][2], programs.drop(2), replays)
    end
  end
end
