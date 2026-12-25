# frozen_string_literal: true

require_relative "../rails_formal/ml50_evidence"

module ML50
  module RoslynEvidence
    module_function

    INT = (-2**31..2**31 - 1).freeze
    PAY = [
      ["FirstOrDefault", "LastOrDefault"], ["ToEven", "AwayFromZero"],
      ["gross.Value +", "gross.Value -"], ["unchecked(", "checked("],
      ["strict ?", "!strict ?"], ["?? 0m", "?? 1m"], ["revision + 1", "revision - 1"]
    ].map(&:freeze).freeze
    DECIDE = [
      ["Compare Binary", "Compare Text"], ["total / 2", "total \\ 2"],
      ["half >=", "half >"], ["whole >=", "whole >"], ["AndAlso", "OrElse"],
      ["+ adjustment", "- adjustment"], ['code = ""', "code Is Nothing"], ["total \\ units", "total Mod units"]
    ].map(&:freeze).freeze
    PINS = {
      114 => {
        "inputs" => "5fb9a016dbb04fbb403fd5780c48aaa5123860c462d5e9ccb99381b02b1dbccc",
        "invalid" => "9caf0e52677cccb0cad2990c912219cc378403b289f79a03649d44720ad061a0",
        "ir" => "110f17e9dc628078252db94606030c2486589e27f41eb65787235c2b0364ea8d",
        "generated_sha256" => "2e527000dc42867aab379af40fac171418bebed55fc08c54206993d40431edc0",
        "reverse_sha256" => "d97070e35de86dfac1d4e229520d5112d5abb775be47b34596ee63102fd9623e"
      },
      116 => {
        "inputs" => "4a3adb0b6a81a1759d477803c77cc7de89fa74e320ba34ce370df9c29219ef05",
        "invalid" => "db40758430ea17ababcce985d7cd11302c49961c8760b1276fb24d91c30d7c70",
        "ir" => "56d3126edd6f98ba59ab12c7d7ba5d968f8644f18c35104f831e4adb457cfd96",
        "generated_sha256" => "3c76c5b43ea30c73ba07a4c26f11464041acd68c7b93d20c8f645db99b6f9aed",
        "reverse_sha256" => "3da1c95e7351ded25015fdc6715b6f392b921d275edd52ffd632fbd9c1d9b89a"
      }
    }.freeze

    def payroll(row, op = nil)
      gross, revision, strict, *adjustments = row
      return "null" if gross.nil?

      values = adjustments.compact
      first = (op == "FirstOrDefault" ? values.last : values.first) || (op == "?? 0m" ? 1000 : 0)
      mills = gross + (op == "gross.Value +" ? -first : first)
      cents = Rational(mills, 10).round(half: op == "ToEven" ? :up : :even)
      checked = op == "strict ?" ? strict.zero? : strict == 1
      value = revision + (op == "revision + 1" ? -1 : 1)
      return "OverflowException" if (checked || op == "unchecked(") && !INT.cover?(value)

      "#{cents} #{(value - INT.min) % (2**32) + INT.min}"
    end

    def decision(row, op = nil)
      key, amount, delta, units = row
      return "missing" if key == "_" || (key == "-" && op != 'code = ""')
      return "deny" unless (op == "Compare Binary" ? key.upcase : key) == "OK" && !amount.nil?

      total = amount + (op == "+ adjustment" ? -delta : delta)
      return "OverflowException" unless INT.cover?(total)
      return "DivideByZeroException" if units.zero?
      return "OverflowException" if total == INT.min && units == -1

      half = Rational(total, 2)
      half = half.truncate if op == "total / 2"
      whole = op == "total \\ units" ? total.remainder(units) : Rational(total, units).truncate
      a = op == "half >=" ? half > 2.5 : half >= 2.5
      b = op == "whole >=" ? whole > 1 : whole >= 1
      allow = op == "AndAlso" ? (a || b) : (a && b)
      "#{allow ? 'allow' : 'deny'} #{whole}"
    end

    def validate!(report, number)
      PINS.fetch(number).each do |key, pin|
        value = report[key]
        value = RailsFormal::ML50Evidence.canonical_contract_sha256({ "value" => value }) unless key.end_with?("_sha256")
        raise "changed Roslyn #{key}" unless value == pin
      end
      payroll = number == 114
      changes = payroll ? PAY : DECIDE
      oracle = method(payroll ? :payroll : :decision)
      rejected = payroll ? PAY.first(4) : [["Strict On", "Strict Off"], DECIDE[0], ["OrElse", "Or"], DECIDE[1], ["2.5", "3.5"]]
      unless report["sdk"] == "8.0.424" && report["runtime"] == "8.0.30" && report["seed"] == number &&
             report["rejected"] == rejected && Digest::SHA256.hexdigest(report.fetch("reverse")) == report["reverse_sha256"]
        raise "invalid Roslyn toolchain, frontend or reverse program"
      end
      rows = report.fetch("inputs")
      expected = rows.map(&oracle)
      raise "incorrect Roslyn oracle" unless report["expected"] == expected

      streams = [expected + ["ArgumentOutOfRangeException"] * report.fetch("invalid").length, expected]
      witnesses = report.fetch("mutants")
      raise "unexpected Roslyn mutation set" unless witnesses.map { |m| m["change"] } == changes

      witnesses.each do |m|
        values = rows.map { |row| oracle.call(row, m["change"].first) }
        i = rows.each_index.find { |j| values[j] != expected[j] }
        unless i && m["input"] == rows[i] && m["expected"] == expected[i] && m["actual"] == values[i]
          raise "incorrect Roslyn witness"
        end
        streams.push(values, [values[i]])
      end
      log = report.fetch("log")
      unless log[0]["argv"] == %w[dotnet --version] && log[0]["stdout"] == Digest::SHA256.hexdigest("8.0.424\n") &&
             log[1]["argv"] == %w[dotnet build Runner.csproj --nologo -o out -p:UseSharedCompilation=false]
        raise "wrong Roslyn SDK or build"
      end
      file = payroll ? "{tmp}/Payroll.cs" : "{tmp}/Decision.vb"
      host = %w[dotnet --fx-version 8.0.30 {tmp}/out/Runner.dll]
      streams.each_with_index do |values, i|
        run = log.fetch(6 + rejected.length + i)
        unless run["argv"] == host + [i.zero? ? "reverse" : "source", file] &&
               run["stdout"] == Digest::SHA256.hexdigest(values.join("\n") + "\n")
          raise "inconsistent Roslyn execution #{i}"
        end
      end
    end
  end
end
