# frozen_string_literal: true

require_relative "../rails_formal/ml50_evidence"

module ML50
  module RustFeeEvidence
    module_function

    CHANGES = [
      ["ok_or(1u8)", "ok_or(5u8)"], ["n == 0", "n == 1"], ["Err(2)", "Err(6)"],
      ["checked_mul", "checked_add"], ["ok_or(3)", "ok_or(4)"],
      ["checked_add(7)", "checked_add(8)"], ["ok_or(4)", "ok_or(3)"], ["x * y + 7", "x * y + 6"]
    ].map(&:freeze).freeze
    FLAGS = %w[rustc --edition=2024 -Dwarnings -Funsafe-code -Cpanic=unwind].freeze
    PINS = {
      "inputs" => "28df54932b5db5e106e59262a91a00bf9180cff8d727af53d034b9d08795c3f0",
      "ir" => "d66a91846c9a4dd182419201ef20fab90f6cde61a4c2d256d7abcceb818b191e",
      "rejected" => "c7479f033e65b9b277ee078b53f9f0158028a56087824ee193e95306710fae0d"
    }.freeze

    def fee(row, edit = nil)
      n, price = row
      product = n.to_i * price
      subtotal = edit == "checked_mul" ? n.to_i + price : product
      total = subtotal + (edit == "checked_add(7)" ? 8 : 7)
      errno = if n.nil?
                edit == "ok_or(1u8)" ? 5 : 1
              elsif n == (edit == "n == 0" ? 1 : 0)
                edit == "Err(2)" ? 6 : 2
              elsif subtotal > 65535
                edit == "ok_or(3)" ? 4 : 3
              elsif total > 65535
                edit == "ok_or(4)" ? 3 : 4
              end
      result = errno ? "Err(#{errno})" : "Ok(#{total})"
      raw = product + (edit == "x * y + 7" ? 6 : 7)
      [result, raw > 65535 ? "panic" : raw, raw % 65536].join(" ")
    end

    def validate!(report)
      PINS.each do |field, pin|
        digest = RailsFormal::ML50Evidence.canonical_contract_sha256({ "value" => report[field] })
        raise "changed Rust #{field}" unless digest == pin
      end
      log = report.fetch("log")
      unless report["seed"] == 119 && log[0]["argv"] == %w[rustc -Vv] &&
             log[0]["stdout"] == Digest::SHA256.hexdigest(report.fetch("sdk")) &&
             report["generated_sha256"] == "3b55243b41b0a2e79447b23c76e65fd8c6992346819f802149c432ba064b6bd3" &&
             report["reverse_sha256"] == "99177d4b8a5fd3efe76ea1865dcbb5c0c95f2a15f30fdc492c7a4c6b83d95e37" &&
             Digest::SHA256.hexdigest(report.fetch("reverse")) == report["reverse_sha256"]
        raise "changed Rust toolchain or generated program"
      end
      rows = report.fetch("inputs")
      expected = rows.map { |row| fee(row) }
      raise "wrong Rust result" unless report["expected"] == expected

      streams = [expected, expected]
      witnesses = report.fetch("mutants")
      raise "wrong Rust mutation campaign" unless witnesses.map { |m| m["change"] } == CHANGES

      witnesses.each do |m|
        values = rows.map { |row| fee(row, m["change"].first) }
        i = rows.each_index.find { |j| values[j] != expected[j] }
        unless i && m["input"] == rows[i] && m["expected"] == expected[i] && m["actual"] == values[i]
          raise "wrong Rust counterexample"
        end
        streams.push(values, [values[i]])
      end
      exe = report["sdk"].include?("-windows-") ? "{tmp}/run_fee.exe" : "{tmp}/run_fee"
      modes = [%w[-Copt-level=0 -Coverflow-checks=yes], %w[-Copt-level=3 -Coverflow-checks=no]]
      streams.each_with_index do |values, i|
        modes.each_with_index do |mode, j|
          build, run = log.slice(7 + i * 4 + j * 2, 2)
          lines = values.map { |v| v.split.values_at(0, j + 1).join(" ") }
          output = lines.join("\n") + "\n" + "range\n" * 6
          unless build["argv"] == FLAGS + mode + ["{tmp}/run_fee.rs", "-o", exe] &&
                 run["argv"] == [exe] && run["stdout"] == Digest::SHA256.hexdigest(output)
            raise "inconsistent Rust stream #{i}, mode #{j}"
          end
        end
      end
    end
  end
end
