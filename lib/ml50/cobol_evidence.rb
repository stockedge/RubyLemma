# frozen_string_literal: true

require_relative "native_json"

module ML50
  module CobolEvidence
    module_function

    CONTRACT = {
      "inputs" => "e9fbf4a76d1ff24aa654f24b85ccc5479e3831d3989f57f5be1e6e739b522b3b",
      "ir" => "384def142aaeea45ba754ab3382d5c4528fd8c7ad764e6193b7ec4f275aa1439"
    }.freeze
    CHANGES = [
      ["rounded-total rounded =", "rounded-total ="], ["truncated-total =", "truncated-total rounded ="],
      ["1.05", "1.5"], ["/ 100", "/ 101"], ["on size error move 1 to rounded-error", ""],
      ["move 1 to truncated-error", "move 0 to truncated-error"], ["move 7.77", "move 7.76"],
      ["s9(3)v99", "s9(2)v99"]
    ].freeze

    def cell(n, rounded, mutation)
      round = rounded ? mutation != 0 : mutation == 1
      dividend = n.abs * (mutation == 2 ? 150 : 105)
      divisor = mutation == 3 ? 101 : 100
      amount, fraction = dividend.divmod(divisor)
      amount += 1 if round && 2 * fraction >= divisor
      capacity = mutation == 7 ? 10_000 : 100_000
      if amount >= capacity
        # With no handler GnuCOBOL stores the low digits. A handler
        # preserves the destination even if it clears the error flag.
        if rounded && mutation == 4
          amount %= capacity
        else
          return "#{mutation == 6 ? '+007.76' : '+007.77'} #{!rounded && mutation == 5 ? 0 : 1}"
        end
      end
      sign = n.negative? && !amount.zero? ? "-" : "+"
      format("%s%03d.%02d 0", sign, amount / 100, amount % 100)
    end

    def native!(entry, jobs, outputs)
      input = NativeJSON.encoded("packages" => entry.fetch("packages"), "jobs" => jobs)
      output = NativeJSON.encoded(outputs) + "\n"
      unless entry["argv"].last(4) == %w[python3 -I -B tools/ml50_cobol_native.py] &&
             entry["stdin"] == Digest::SHA256.hexdigest(input) &&
             entry["stdout"] == Digest::SHA256.hexdigest(output)
        raise "wrong GnuCOBOL input or output"
      end
    end

    def validate!(report)
      CONTRACT.each do |key, digest|
        actual = RailsFormal::ML50Evidence.canonical_contract_sha256("value" => report.fetch(key))
        raise "changed COBOL #{key}" unless actual == digest
      end
      unless report["generated_sha256"] == "54aa9ba42b5db1666f72145cacbfef187a9e5f1ae977ade69093e51bd49bf6e8" &&
             report["reverse_sha256"] == "dd600a00a08bb78967ac2e5c3763d2f087b001200d78179d010d0afd6958a66d"
        raise "changed COBOL translation"
      end
      source = File.read(File.expand_path("../../test/fixtures/ml50/cobol128/invoice.cob", __dir__)).gsub("\r\n", "\n")
      rows = report.fetch("inputs")
      expected = report.fetch("expected")
      programs = [source, report.fetch("reverse")]
      jobs = programs.map { |code| { "source" => code, "rows" => rows } }
      outputs = [expected, expected]
      replay = []
      witnesses = CHANGES.map.with_index do |change, index|
        code = source.gsub(*change)
        values = rows.map { |n| "#{cell(n, false, index)} #{cell(n, true, index)}" }
        i = values.each_index.find { |j| values[j] != expected[j] }
        witness = { "change" => change, "sha256" => Digest::SHA256.hexdigest(code),
                    "input" => rows.fetch(i), "expected" => expected[i], "actual" => values[i] }
        raise "wrong COBOL mutation #{index}" unless report["mutants"][index].eql?(witness)
        jobs << { "source" => code, "rows" => rows }
        outputs << values
        replay << { "source" => code, "rows" => [rows[i]] }
        [values[i]]
      end
      log = report.fetch("log")
      legacy = report.dig("files", "tools/ml50_cobol.py") == "85f356cd475d446deeccafef60290b87868f55f0e5026ed161f7771d8c284b77"
      ProfileEvidence.validate_native_log!(log, legacy ? 3 : 7, [])
      sample = log.fetch(legacy ? 0 : 2)
      unless sample["stdout"] == "50904bfa151adde7c4e48f24c1f646cda1e1621e89500c7b4addde2a2955b619"
        raise "changed Lean sample"
      end
      return if legacy # bind! requires the full seven-command log.

      full = report.fetch("exhaustive")
      lean = log.first
      wire = (rows + [-1_000_000, 1_000_000]).join("\n") + "\n"
      unless lean["argv"].first(4) == %w[lake env lean --run] && lean["argv"].last == "--all" &&
             lean["records"] == full["sha256"] && lean["count"] == full["count"] &&
             lean["stdin"] == Digest::SHA256.hexdigest("") &&
             lean["stdout"] == "3972d9fd645cc70f7c67bbfc6f253dc65a66677fb8c1da7ff02a5c45ca912a6a" &&
             sample["stdin"] == Digest::SHA256.hexdigest(wire)
        raise "wrong Lean enumeration or sample inputs"
      end
      native!(log[1], programs.map { |code| { "source" => code, "all" => true } }, [full["sha256"]] * 2)
      native!(log[3], jobs, outputs)
      native!(log[4], replay, witnesses)
    end
  end
end
