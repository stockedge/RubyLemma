# frozen_string_literal: true

require_relative "native_json"

module ML50
  module FortranEvidence
    module_function

    CONTRACT = {
      "compiler" => "7dcaab138faae50579f41543736691446071f8cad4d4aa017011a356de2e48a7",
      "inputs" => "8007232cc57cfba156911590dd83bffb4c341fed26c4d6388e25b34cc0e8eaab",
      "ir" => "26256b9679fa279c02ae2735f6ec4444dd1a84bcb043bec61e50692bff0db34f",
      "invalid" => "5828677afba94ea974c75b58fd5bf9a3b1351557bca7941c2107d11cae5a281b"
    }.freeze
    CHANGES = [
      ["sum(int(a, int64))", "sum(int(a(:,1), int64))"], ["picked = a(i,j)", "picked = a(3-i,j)"],
      ["a(:,j)", "a(:,4-j)"], ["6_int64", "5_int64"], ["6.0_real32", "5.0_real32"],
      ["6.0_real64", "5.0_real64"], ["average >=", "average >"], ["average <=", "average <"]
    ].freeze
    VALID = <<~F90
      pure logical function valid(x)
        integer(int64), intent(in) :: x(8)
        valid = minval(x(:6)) >= -2147483648_int64 .and. maxval(x(:6)) <= 2147483647_int64 &
            .and. x(7) >= 1 .and. x(7) <= 2 .and. x(8) >= 1 .and. x(8) <= 3
      end function
    F90

    def result(row, mutation)
      a = row.first(6)
      i, j = row.last(2)
      total = mutation == 0 ? a.first(2).sum : a.sum
      picked = a.fetch(2 * (j - 1) + (mutation == 1 ? 2 - i : i - 1))
      column = a.slice(2 * (mutation == 2 ? 3 - j : j - 1), 2).sum
      quotient = total.abs / (mutation == 3 ? 5 : 6) * (total.negative? ? -1 : 1)
      single = [total.to_f].pack("e").unpack1("e")
      bits = [single / (mutation == 4 ? 5 : 6)].pack("e").unpack1("l<")
      average = total.fdiv(mutation == 5 ? 5 : 6)
      inside = (mutation == 6 ? average > -10 : average >= -10) &&
               (mutation == 7 ? average < 10 : average <= 10)
      [total, picked, column, quotient, bits, [average].pack("E").unpack1("q<"), inside ? 1 : 0].join(" ")
    end

    def build(driver, routines, opt, record, lines)
      binary = record.fetch("binary")
      digest = Digest::SHA256.hexdigest(driver.sub("!ROUTINES", routines))
      unless binary.match?(/\A[0-9a-f]{64}\z/) && record["program"] == digest && record["opt"] == opt
        raise "wrong Fortran build"
      end
      { "lines" => lines, "binary" => binary, "program" => digest, "opt" => opt }
    end

    def validate!(report)
      CONTRACT.each do |key, digest|
        actual = RailsFormal::ML50Evidence.canonical_contract_sha256("value" => report.fetch(key))
        raise "changed Fortran #{key}" unless actual == digest
      end
      logs = report.fetch("log").select { |l| l["argv"].last == "tools/ml50_fortran_native.py" }
      unless report["seed"] == 124 && logs.size == 3 &&
             logs.first["stdout"] == "2b07d32abe8719497096dd70c882452f185302e71621af3a9b3bf0ac04d51f64" &&
             Digest::SHA256.hexdigest(report.fetch("reverse")) == "8cd7b6ad7d9bd46e6c142c4eda0a83df23c658b0ad5c934113eebf7faf5d90d7" &&
             report["generated_sha256"] == "aea1a89d01dda7981702b469b0bf29520d82c24b9a0aff1b8a595bdcc748ce60"
        raise "changed Fortran parser or translation"
      end
      read = ->(path) { File.read(File.expand_path("../../#{path}", __dir__)).gsub("\r\n", "\n") }
      driver = read.call("tools/ml50_fortran_driver.f90")
      source = read.call("test/fixtures/ml50/fortran124/aggregate.f90")
      builds = report.fetch("builds")
      rows = report.fetch("inputs")
      expected = report.fetch("expected")
      guarded = expected + ["guard"] * report.fetch("invalid").size
      answers = %w[-O0 -O2].product([VALID + source, report.fetch("reverse")]).map.with_index do |(opt, code), i|
        build(driver, code, opt, builds.fetch(i), guarded)
      end
      replay = CHANGES.map.with_index do |change, index|
        code = source.sub(*change)
        values = rows.map { |row| result(row, index) }
        i = values.each_index.find { |j| values[j] != expected[j] }
        witness = { "change" => change, "sha256" => Digest::SHA256.hexdigest(code),
                    "input" => rows.fetch(i), "expected" => expected[i], "actual" => values[i] }
        raise "wrong Fortran mutation" unless report["mutants"][index].eql?(witness)
        answers << build(driver, VALID + code, "-O0", builds.fetch(4 + index), values)
        build(driver, VALID + code, "-O2", report.fetch("replay").fetch(index), [values[i]])
      end
      raise "wrong Fortran witnesses" unless replay == report.fetch("replay")
      [answers, replay].each_with_index do |batch, index|
        output = NativeJSON.encoded(report.fetch("compiler").merge("answers" => batch)) + "\n"
        raise "wrong Fortran output" unless logs[index + 1]["stdout"] == Digest::SHA256.hexdigest(output)
      end
    end
  end
end
