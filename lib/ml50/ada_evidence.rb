# frozen_string_literal: true

require_relative "native_json"

module ML50
  module AdaEvidence
    module_function

    CHANGES = [
      ["0 .. 1_000", "0 .. 999"], ["mod 256", "mod 255"],
      ["Limit > 0", "Limit > 1"], ["Ticket (C) + 1", "Ticket (C) + 2"],
      ["return Requested <=", "return Requested <"], ["(Requested <= Limit", "(Requested < Limit"],
      ["Id /= 0;", "Id = 0;"],
      ["Limit     : constant Amount := Amount (B)", "Limit     : constant Amount := Amount (A)"]
    ].freeze

    def result(row, mutation)
      requested, limit, id = row
      limit = requested if mutation == 7
      max = mutation.zero? ? 999 : 1000
      modulus = mutation == 1 ? 255 : 256
      # Subtype conversions in the declarations run before Approve's precondition.
      unless requested.between?(0, max) && limit.between?(0, max) && id.between?(0, modulus - 1)
        return "Constraint_Error"
      end
      return "Assertion_Error" if limit <= (mutation == 2 ? 1 : 0)

      ticket = (id + (mutation == 3 ? 2 : 1)) % modulus
      decision = (mutation == 4 ? requested < limit : requested <= limit) &&
                 (mutation == 6 ? ticket.zero? : !ticket.zero?)
      postcondition = (mutation == 5 ? requested < limit : requested <= limit) && !ticket.zero?
      return "Assertion_Error" unless decision == postcondition

      "#{decision ? 'TRUE' : 'FALSE'} #{ticket}"
    end

    def run_record(source, opt, rows, values)
      wire = rows.map { |row| row.join(" ") }.join("\n") + "\n"
      { "argv" => %W[gnatmake-15 -q -f -gnat2022 -gnata -gnato -gnatwe #{opt} approval.adb],
        "count" => rows.size, "source" => Digest::SHA256.hexdigest(source),
        "stdin" => Digest::SHA256.hexdigest(wire),
        "stdout" => Digest::SHA256.hexdigest(values.join("\n") + "\n") }
    end

    def validate!(report)
      rows = report.fetch("inputs")
      expected = report.fetch("expected")
      log = report.fetch("log")
      gate = RailsFormal::ML50Evidence
      unless gate.canonical_contract_sha256("value" => rows) == "1a099935cc1a2508b0905a0c8e505ef3147c579c36182b8ed1713413a5058712" &&
             gate.canonical_contract_sha256("value" => report.fetch("ir")) == "94563082d38c20cbf1d160e762c9394c0fbcf8dfdec1037c3f8547ff22874355" &&
             report["generated_sha256"] == "05f277ea06b82e3605a740240a080585a851cf6d70a6c87cf5f4b07cb94b6803" &&
             report["reverse_sha256"] == "55e3b054eda7ffb764dfe6c679ca4d428031a9f14d2a4234ac1e87553acc53c1" &&
             log[0]["argv"].first(4) == %w[lake env lean --run] &&
             log[0]["stdout"] == "9957db1d1329baea31676530efc4132cf253ce387dd8c4e2b8d0edab1b938f08" &&
             log[1]["argv"].last(5) == %w[python3 -I -B tools/ml50_ada_native.py --campaign]
        raise "changed Ada translation or domain"
      end
      source = File.read(File.expand_path("../../test/fixtures/ml50/ada130/approval.adb", __dir__)).gsub("\r\n", "\n")
      runs = %w[-O0 -O2].product([source, report.fetch("reverse")]).map do |opt, code|
        run_record(code, opt, rows, expected)
      end
      witnesses = CHANGES.map.with_index do |change, index|
        code = source.gsub(*change)
        values = rows.map { |row| result(row, index) }
        i = values.each_index.find { |j| values[j] != expected[j] }
        runs << run_record(code, "-O0", rows, values)
        runs << run_record(code, "-O2", [rows.fetch(i)], [values[i]])
        { "change" => change, "input" => rows[i], "actual" => values[i],
          "expected" => expected[i], "sha256" => Digest::SHA256.hexdigest(code) }
      end
      raise "wrong Ada counterexample" unless report.fetch("mutants").eql?(witnesses)
      lanes = %w[source reverse source_O2 reverse_O2].to_h { |name| [name, expected] }
      campaign = { "observations" => lanes, "mutants" => witnesses }
      if report.dig("files", "tools/ml50_ada_native.py") == "319c00a8d70587d8aaf4f499d5b3e9d27faae473828f6dee3bedf87613e60016"
        raise "unexpected runs in legacy Ada report" if report.key?("runs")
      else
        raise "inconsistent GNAT runs" unless report["runs"].eql?(runs)
        campaign["runs"] = runs
      end
      digest = Digest::SHA256.hexdigest(NativeJSON.encoded(campaign) + "\n")
      raise "incorrect GNAT campaign" unless log[1]["stdout"] == digest
    end
  end
end
