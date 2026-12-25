# frozen_string_literal: true

require_relative "../rails_formal/ml50_evidence"
require_relative "java_policy_evidence"
require_relative "roslyn_evidence"
require_relative "javascript_evidence"
require_relative "sql_evidence"
require_relative "r_vector_evidence"
require_relative "rust_fee_evidence"
require_relative "pascal_evidence"
require_relative "scratch_evidence"
require_relative "php_evidence"
require_relative "go_fee_evidence"
require_relative "fortran_evidence"
require_relative "ruby_leave_evidence"
require_relative "swift_evidence"
require_relative "perl_evidence"
require_relative "cobol_evidence"
require_relative "assembly_evidence"
require_relative "ada_evidence"
require_relative "kotlin_evidence"

module ML50
  # Local candidate evidence only. The release gate owns approvals, freshness,
  # trusted signatures and the decision to credit a GitHub condition.
  module ProfileEvidence
    module_function

    GATE = RailsFormal::ML50Evidence
    INDEX = "ml50/github_conditions.json"
    PROFILES = {
      110 => ["python", "python-fee/1", "approval.py", "Python", 306, 5, 6],
      111 => ["c", "c17-packet/1", "lookup.c", "CBounds", 316, 5, 7],
      112 => ["cpp", "cpp20-fee/1", "fee.cpp", "CppFee", 131_072, 6, 6],
      113 => ["java", "java21-policy/1", "Policy.java", "JavaPolicy", 496, 7, 8],
      114 => ["csharp", "csharp12-payroll/1", "Payroll.cs", "CSharpPayroll", 540, 7, 9],
      115 => ["javascript", "javascript-es2024/1", "authorize.mjs", "JavaScript", 980, 8, 8],
      116 => ["vb", "vb16.9-decision/1", "Decision.vb", "VisualBasic", 816, 8, 6],
      117 => ["sql", "postgres18-permissions/1", "permissions.sql", "Sql", 256, 8, 6],
      118 => ["r", "r452-vector/1", "aggregate.R", "RVector", 512, 8, 10],
      119 => ["rust", "rust196-fee/1", "fee.rs", "RustFee", 640, 8, 6],
      120 => ["pascal", "fpc322-settlement/1", "settle.pas", "Pascal", 720, 8, 6],
      121 => ["scratch", "scratch5300-score/1", "project.json", "Scratch", 990, 8, 7],
      122 => ["php", "php854-fee/1", "fee.php", "Php", 1264, 8, 7],
      123 => ["go", "go122-fee/1", "fee.go", "GoFee", 1024, 8, 8],
      124 => ["fortran", "f2008-matrix/1", "aggregate.f90", "Fortran", 768, 8, 8],
      125 => ["ruby", "ruby40-leave/1", "leave.rb", "RubyLeave", 1096, 8, 9],
      126 => ["swift", "swift613-decision/1", "decision.swift", "Swift", 512, 8, 8],
      127 => ["perl", "perl540-validation/1", "validate.pl", "Perl", 680, 8, 7],
      128 => ["cobol", "gnucobol32-invoice/1", "invoice.cob", "Cobol", 512, 8, 7],
      129 => ["assembly", "x86_64-range/1", "range.s", "Assembly", 65536, 8, 8],
      130 => ["ada", "ada2022-approval/1", "approval.adb", "Ada", 1808, 8, 6],
      137 => ["kotlin", "kotlin2221-policy/1", "Policy.kt", "Kotlin", 640, 8, 6]
    }.freeze

    def assembly_result(a, b)
      sum = a + b
      r = sum % 256
      status = r.between?(128, 223) ? 1 : r > 100 ? 2 : 0
      signed = (a >= 128 ? a - 256 : a) + (b >= 128 ? b - 256 : b)
      [status, status.zero? ? r : a, b, sum / 256, signed.between?(-128, 127) ? 0 : 1,
       r.zero? ? 1 : 0, r / 128].join(" ")
    end

    PYTHON_MUTATIONS = [
      ["//", "%"], ["<=", "<"], ["and approvals", "or approvals"],
      ["is not None", "is None"], ["+ bonus", "- bonus"]
    ].map(&:freeze).freeze

    def python_fee(row, mutation = nil)
      active, amount, limit, approvals, divisor, bonus = row
      # The or mutant short-circuits the entire remaining conjunction.
      unless mutation == "and approvals" && active
        return "None" unless (active || mutation == "and approvals") && !approvals.empty?
        return limit.nil? ? "TypeError" : "None" if mutation == "is not None"
        return "None" if limit.nil? || amount > limit || (mutation == "<=" && amount == limit)
      end
      return "ZeroDivisionError" if divisor.zero?

      quotient, remainder = amount.divmod(divisor)
      value = (mutation == "//" ? remainder : quotient) + remainder
      value += mutation == "+ bonus" ? -1 : 1 if bonus
      value.to_s
    end

    def validate_python!(report)
      # Pin the ordered CPython Random(110) corpus and frontend/guard probes.
      pins = {
        "inputs" => "5a643cf7f979f455da9c16e4fc75e805be62baaa825ed85c9b5bf5ab66ab9ce0",
        "invalid" => "7ecac72adc6075c81171efb8cb59e8d0220421e335cbaf1dfa78077fe759edc6",
        "frontend_rejections" => "2c2f45476ed746d2fcb28fbd9837f3dada9a4b519f5a4c717145fff99b572b2c"
      }
      pins.each do |field, hash|
        raise "changed Python #{field}" unless Digest::SHA256.hexdigest(JSON.generate(report[field])) == hash
      end
      unless GATE.canonical_contract_sha256(report.fetch("ir")) == "d0486780b54e097fd1da71fdd992bb431e209bbcd53e94b817b6d73c7edc8d09" &&
             report["generated_sha256"] == "a0f31e6df9f324d5046540a9f1ccb3b5912af90ced8ddbb812a1b49a739a2617"
        raise "changed Python lowering or generated Lean program"
      end
      unless report["seed"] == 110 && report["python"].to_s.start_with?("3.12.10 ") &&
             report["guard_results"] == ["TypeError"] * 6 &&
             report["reverse_sha256"] == "4a158a70a503d3f50249c96fa2e259a124cbc790a2491c4d9685f698c16c9d0a" &&
             Digest::SHA256.hexdigest(report.fetch("reverse")) == report["reverse_sha256"]
        raise "invalid Python runtime or reverse guards"
      end
      rows = report.fetch("inputs")
      expected = rows.map { |row| python_fee(row) }
      raise "wrong Python fee oracle" unless report["expected"] == expected
      witnesses = report.fetch("mutants")
      raise "wrong Python campaign" unless witnesses.map { |m| m["change"] } == PYTHON_MUTATIONS
      witnesses.each do |m|
        op = m.fetch("change").first
        index = rows.each_index.find { |i| python_fee(rows[i], op) != expected[i] }
        unless index && m["row"] == rows[index] && m["observed"] == python_fee(rows[index], op)
          raise "wrong Python mutant replay"
        end
      end
    end

    C_MUTATIONS = [
      ["i >= 4", "i >= 3"], ["i < 0", "i <= 0"], ["offset >", "offset >="],
      ["seed +", "seed -"], ["+ delta", "| delta"]
    ].map(&:freeze).freeze

    def packet_lookup(row, op = nil)
      i, delta, offset, seed = row.last(4)
      return "4294967296" unless i.between?(op == "i < 0" ? 1 : 0, op == "i >= 4" ? 2 : 3)

      sum = op == "+ delta" ? (row[i] | delta) : row[i] + delta
      value = offset + sum
      return "4294967297" if value > 2**31 - 1 || (op == "offset >" && value == 2**31 - 1)

      ((op == "seed +" ? seed - value : seed + value) % (2**32)).to_s
    end

    def validate_packet!(report)
      pins = {
        "inputs" => "a8ca4dd7b2b718d5de62de8f5ca3e647ebec3bb63808c9cacd0ab79692851d38",
        "ir" => "074e86683eab5cb7a9122e7c4807a8dd0d2527b44b2e71c4bf671cd2369505c7",
        "invalid" => "6a5926a5cfee9bae27526c296e52b626aea1ff0c985d187f8a71af4137fc36d8",
        "faults" => "755b1810512b770902a0f524c01a92b56734ec1958e3a5a0243c4501fc4e76d5"
      }
      pins.each do |field, hash|
        raise "changed C #{field}" unless GATE.canonical_contract_sha256({ "value" => report[field] }) == hash
      end
      versions = report.fetch("versions")
      pair = [versions["gcc"].to_s[/\d+\.\d+\.\d+\z/], versions["clang"].to_s[/clang version (\d+\.\d+\.\d+)\b/, 1]]
      unless [%w[15.2.0 21.1.8], %w[13.3.0 18.1.3]].include?(pair) && report["seed"] == 111 &&
             report["generated_sha256"] == "6c42ece3d2c5d86eeb3060c6cc620da5a5449ce0f1ef509adb213d9f8a00a520" &&
             report["reverse_sha256"] == "d830ebee78d89992186f196bc2a6034e83059da5d6a0b4b052b2914279264e81" &&
             Digest::SHA256.hexdigest(report.fetch("reverse")) == report["reverse_sha256"]
        raise "invalid C toolchain or generated artifact"
      end
      sentinel = ["4294967298"]
      guards = { "range" => sentinel * 7, "short" => sentinel, "null" => sentinel }
      raise "incomplete C guards" unless report["guards"] == { "gcc" => guards, "clang" => guards }

      rows = report.fetch("inputs")
      expected = rows.map { |row| packet_lookup(row) }
      raise "wrong C packet oracle" unless expected == report["expected"]
      witnesses = report.fetch("mutants")
      raise "wrong C campaign" unless witnesses.map { |m| m["change"] } == C_MUTATIONS
      # Forward and reverse binaries for both compilers, followed by guard
      # binaries and each full GCC mutant run with its one-row Clang replay.
      outputs = [expected] * 4 + guards.values * 2
      witnesses.each do |m|
        values = rows.map { |row| packet_lookup(row, m["change"].first) }
        i = rows.each_index.find { |j| values[j] != expected[j] }
        raise "wrong C mutant replay" unless i && m["input"] == rows[i] && m["actual"] == values[i]

        outputs.push(values, [values[i]])
      end
      log = report.fetch("log")
      diagnostics = %w[-Wunsequenced -Wreturn-stack-address] + ["undeclared identifier", "-Winteger-overflow"] +
                    report.fetch("faults").map(&:last)
      validate_native_log!(log, 63, diagnostics)
      probes = log.each_index.select { |i| [%w[wsl.exe -e {tmp}/probe], %w[{tmp}/probe]].include?(log[i]["argv"]) }
      compilers = %w[gcc gcc clang clang gcc gcc gcc clang clang clang] + %w[gcc clang] * 5
      flags = %w[-std=c17 -Wall -Wextra -Werror -pedantic-errors -O2 {tmp}/test.c -o {tmp}/probe]
      builds = probes.map do |i|
        raise "unpaired C probe" if i.zero?

        argv = log[i - 1].fetch("argv")
        argv = argv.drop(2) if argv.first(2) == %w[wsl.exe -e]
        case argv
        when %w[gcc -fsanitize=undefined,bounds -fno-sanitize-recover=all] + flags then "gcc"
        when ["clang"] + flags, %w[env LD_LIBRARY_PATH={llvm}/lib/x86_64-linux-gnu {llvm}/lib/llvm-21/bin/clang] + flags
          "clang"
        end
      end
      raise "inconsistent C probe compilers" unless builds == compilers

      hashes = outputs.map { |values| Digest::SHA256.hexdigest(values.join("\n") + "\n") }
      raise "inconsistent C probe logs" unless probes.map { |i| log[i]["stdout"] } == hashes
    end

    def validate_native_log!(log, count, diagnostics)
      empty = Digest::SHA256.hexdigest("")
      valid = log.all? do |l|
        next false unless %w[stdout stderr].all? { |key| l[key].to_s.match?(/\A[0-9a-f]{64}\z/) }

        l["diagnostic"] ? l["exit"].is_a?(Integer) && l["exit"].positive? && l["stderr"] != empty :
          l["exit"] == 0 && l["stderr"] == empty
      end
      unless valid && log.size == count && log.filter_map { |l| l["diagnostic"] } == diagnostics
        raise "inconsistent native diagnostics"
      end
    end

    CPP_MUTATIONS = [
      [">= 500", "> 500"], ["== 0", "!= 0"], ["trace, 2", "trace, 3"],
      ["caught = trace", "caught = 0"], ["price(base)", "price(static_cast<unsigned>(base))"],
      ["order.qty * order.unit", "static_cast<unsigned char>(order.qty * order.unit)"]
    ].map(&:freeze).freeze

    def cpp_fee(qty, unit, business, change = nil)
      inner = change == "trace, 2" ? 3 : 2
      trace = inner * 10 + 1
      if qty.zero? != (change == "== 0")
        return "-9 #{trace} #{change == 'caught = trace' ? 0 : inner}"
      end
      base = qty * unit
      base %= 256 if change == "order.qty * order.unit"
      threshold = change == ">= 500" ? 501 : 500
      charge = business == 1 || change == "price(base)" ? 7 : (base >= threshold ? 3 : 5)
      "#{base + charge} #{trace} 0"
    end

    def cpp_oracle
      @cpp_oracle ||= begin
        inputs = Digest::SHA256.new
        output = Digest::SHA256.new
        mutations = CPP_MUTATIONS.map { |change| { "change" => change, "differences" => 0 } }
        streams = mutations.map { Digest::SHA256.new }
        256.times do |q|
          256.times do |u|
            2.times do |b|
              inputs.update("#{q} #{u} #{b}\n")
              expected = cpp_fee(q, u, b)
              output.update(expected).update("\n")
              mutations.each_with_index do |m, index|
                value = cpp_fee(q, u, b, m["change"].first)
                streams[index].update(value).update("\n")
                next if value == expected

                if m["differences"].zero?
                  m.merge!("input" => [q, u, b], "actual" => value, "expected" => expected)
                end
                m["differences"] += 1
              end
            end
          end
        end
        reverse = output.dup.update("-10 0 0\n" * 6)
        hashes = [output.hexdigest, reverse.hexdigest] * 2
        mutations.each_with_index do |m, i|
          hashes.push(streams[i].hexdigest, Digest::SHA256.hexdigest(m.fetch("actual") + "\n"))
        end
        [inputs.hexdigest, output.hexdigest, mutations, hashes]
      end
    end

    def validate_cpp!(report, count)
      inputs, output, mutations, hashes = cpp_oracle
      invalid = [[-1, 0, 1], [256, 1, 0], [1, -1, 0], [0, 256, 1], [1, 1, -1], [1, 1, 2]]
      unless report["count"] == count && report["inputs_sha256"] == inputs && report["invalid"] == invalid &&
             GATE.canonical_contract_sha256(report.fetch("ir")) == "19bf7e0097debc20b59b42ad31904fd28fdbc5bb80ca608ac20dfa9363d73922" &&
             report["generated_sha256"] == "8fd6e337c126f64b977e1e2606047c4c8cf420ab62a61f13939ae8cc92cfb44f" &&
             Digest::SHA256.hexdigest(report.fetch("reverse")) == "41ae97791226eb3cc782824bfaaaff9c5901af9a4f33a6f79df6f6bce20b4f5a"
        raise "invalid C++ domain or generated program"
      end
      actual = report.fetch("mutants").map { |m| m.slice("change", "input", "actual", "expected", "differences") }
      raise "invalid C++ mutation campaign" unless actual == mutations

      log = report.fetch("log")
      validate_native_log!(log, 47, ["-Wreturn-stack-address", "ambiguous", "undeclared identifier", "stack-use-after-scope"])
      unless [%w[15.2.0 21.1.8], %w[13.3.0 18.1.3]].include?(report.values_at("gcc", "clang")) &&
             Digest::SHA256.hexdigest(report.fetch("lifetime_probe")) == "57e4c919217c0d186a4fb082eb3842a66d6924ea02edd69a380bafa766fb1ce2"
        raise "invalid C++ toolchain or lifetime probe"
      end
      probes = log.each_index.select { |i| [%w[wsl.exe -e {tmp}/main], %w[{tmp}/main]].include?(log[i]["argv"]) }
      flags = %w[-std=c++20 -Wall -Wextra -Werror -pedantic-errors -O2 -fexceptions {tmp}/main.cpp -o {tmp}/main]
      builds = probes.map do |i|
        raise "unpaired C++ probe" if i.zero?

        argv = log[i - 1].fetch("argv")
        argv = argv.drop(2) if argv.first(2) == %w[wsl.exe -e]
        case argv
        when %w[g++ -fsanitize=undefined -fno-sanitize-recover=all] + flags then "g++"
        when %w[clang --driver-mode=g++] + flags,
             %w[env LD_LIBRARY_PATH={llvm}/lib/x86_64-linux-gnu {llvm}/lib/llvm-21/bin/clang --driver-mode=g++] + flags
          "clang++"
        end
      end
      unless builds == %w[clang++ clang++ g++ g++] + %w[clang++ g++] * 6 &&
             probes.map { |i| log[i]["stdout"] } == hashes
        raise "inconsistent C++ execution logs"
      end
      { "count" => count, "sha256" => output }
    end

    def validate_domain!(report, number)
      validate_python!(report) if number == 110
      validate_packet!(report) if number == 111
      if number == 115
        validate_native_log!(report.fetch("log"), 29, ["TS2304", "TS2365", "ambiguous type", "TS2345"])
        JavaScriptEvidence.validate!(report)
      end
      if [114, 116].include?(number)
        size, diagnostics = number == 114 ? [28, %w[CS0103 CS0029]] : [31, %w[BC30451 BC30512]]
        validate_native_log!(report.fetch("log"), size, diagnostics)
        RoslynEvidence.validate!(report, number)
      end
      if number == 113
        validate_native_log!(report.fetch("log"), 46, %w[compiler.err.cant.resolve compiler.err.prob.found.req])
        JavaPolicyEvidence.validate!(report)
      end
      _, profile, _, _, count, mutations, guards = PROFILES.fetch(number)
      raise "wrong semantic profile" unless report.dig("ir", "profile") == profile
      observations = report.fetch("observations")
      lanes = case number
              when 111 then %w[lean gcc gcc_reverse clang clang_reverse]
              when 112 then %w[lean clang++ clang++_reverse g++ g++_reverse]
              when 124, 130 then %w[lean source reverse source_O2 reverse_O2]
              when 126 then %w[lean source reverse source_O reverse_O]
              else %w[lean source reverse]
              end
      raise "missing observation lane" unless observations.keys.sort == lanes.sort
      if number == 129
        validate_native_log!(report.fetch("log"), 5, [])
        unless report["sdk"] == "x86-64 GNU as 2.46 Capstone 5.0.7" && report["count"] == count &&
               report["invalid"] == [0, 1, 2, 3, 4, 5, 7, 8] && report.dig("ir", "plan") == [224, 100] &&
               report.dig("ir", "flags") == %w[CF OF ZF SF] && report.dig("ir", "memory") == ["u8"] * 6 &&
               report.dig("ir", "ops").map { |node| node.fetch("operation") } ==
                 %w[movzx add setb seto sete sets cmp jl cmp ja mov xor ret mov ret mov ret] &&
               report["reverse_sha256"] == "7585a5f1eaf86caab06e357d45708f38f5e8d3019483b79b9a3a350cbc3ae9ef" &&
               Digest::SHA256.hexdigest(report.fetch("reverse")) == report["reverse_sha256"]
          raise "invalid assembly profile"
        end
        expected = AssemblyEvidence.validate!(report)
      elsif number == 112
        expected = validate_cpp!(report, count)
      else
        inputs = report.fetch("inputs")
        expected = report.fetch("expected")
        unless inputs.is_a?(Array) && inputs.size == count && inputs.uniq.size >= 100 &&
               expected.is_a?(Array) && expected.size == count &&
               (number == 115 ? expected.uniq.sort == %w[SyntaxError allow deny missing revoked] : expected.uniq.size >= 10) &&
               expected.all? { |v| v.is_a?(String) && !v.empty? && !v.match?(/unknown|timeout|skip/i) }
          raise "invalid differential domain"
        end
      end
      raise "inconsistent observations" unless observations.values.all? { |v| v == expected }
      raise "missing guard cases" unless report.fetch("invalid").uniq.size == guards
      if number == 137
        KotlinEvidence.validate!(report)
        ir = report.fetch("ir")
        roles = %w[null off on admin guest]
        bases = inputs.map(&:last).uniq
        limits = [-2**31, -2**31 + 1, -11, -10, -2, -1, 0, 1, 2, 2**31 - 11, 2**31 - 10, 2**31 - 2, 2**31 - 1]
        unless report["sdk"] == "Kotlin 2.2.21 JVM 21" && report["jvm"].match?(/\Aopenjdk 21\./) &&
               ir["plan"] == [1, 10, -1] && report["seed"] == 137 &&
               report["invalid"] == ["bad 1", "on -2147483649", "admin 2147483648", "guest 1.5", "null x", "on"] &&
               inputs == roles.product(bases) && (limits - bases).empty? &&
               bases.all? { |n| n.is_a?(Integer) && n.between?(-2**31, 2**31 - 1) } &&
               %w[sealedSubclasses: origin=SAFE_CALL origin=ELVIS origin=IMPLICIT_CAST].all? { |t| ir["typed"].include?(t) } &&
               ir["bytecode"].match?(/invokevirtual.*Role\.score:/) && ir["bytecode"].match?(/checkcast.*Reader/) &&
               report["reverse_sha256"] == Digest::SHA256.hexdigest(report.fetch("reverse"))
          raise "invalid Kotlin dispatch evidence"
        end
        inputs.zip(expected).each do |(role, n), value|
          if role == "null"
            raise "missed null short circuit" unless value == "missing"
            next
          end
          score = n + { "admin" => 10, "guest" => -1 }.fetch(role, 1)
          score -= 2**32 if score > 2**31 - 1
          score += 2**32 if score < -2**31
          allowed = role == "admin" || (role == "on" && !score.negative?)
          raise "incorrect Kotlin score" unless value == "#{score} #{allowed}"
        end
      end
      if number == 130
        validate_native_log!(report.fetch("log"), 4, [])
        AdaEvidence.validate!(report)
        edges = [-2**31, -1, 0, 1, 2, 499, 500, 501, 999, 1000, 1001, 2**31 - 1]
        ids = [-2**31, -1, 0, 1, 127, 254, 255, 256, 2**31 - 1]
        bounds = [-2**31 - 1, 2**31]
        invalid = 3.times.flat_map { |i| bounds.map { |n| [1, 1, 0].tap { |v| v[i] = n } } }
        unless report["sdk"] == "GNAT 15.2.0 Ada 2022" && report["seed"] == 130 &&
               report.dig("ir", "plan") == [0, 1000, 256, 0, 1] && report.dig("ir", "integerBits") == 32 &&
               inputs.uniq.size == count && inputs.take(1296) == edges.product(edges, ids) &&
               report["invalid"] == invalid && report["reverse_sha256"] == Digest::SHA256.hexdigest(report.fetch("reverse"))
          raise "invalid Ada profile"
        end
        inputs.zip(expected).each_with_index do |(row, value), i|
          unless row.size == 3 && row.all? { |v| v.is_a?(Integer) && v.between?(-2**31, 2**31 - 1) }
            raise "invalid Ada Integer"
          end
          a, b, c = row
          answer = if !a.between?(0, 1000) || !b.between?(0, 1000) || !c.between?(0, 255)
                     "Constraint_Error"
                   elsif b.zero?
                     "Assertion_Error"
                   else
                     "#{a <= b && c != 255 ? 'TRUE' : 'FALSE'} #{c == 255 ? 0 : c + 1}"
                   end
          raise "invalid Ada sample" if i >= 1296 && answer.end_with?("_Error")
          raise "wrong approval result" unless answer == value
        end
      end
      if number == 128
        CobolEvidence.validate!(report)
        full = report.fetch("exhaustive")
        unless report["sdk"] == "GnuCOBOL 3.2.0" && report["seed"] == 128 &&
               report.dig("ir", "plan") == [6, 5, 2, 105, 777, true] &&
               report.dig("ir", "computes").map { |c| [c["rounded"], c["rate"]] } == [[false, 105], [true, 105]] &&
               full["count"] == 1_999_999 && full["range"] == [-999999, 999999] &&
               full["lanes"] == ["integer rule", "Lean", "GnuCOBOL", "regenerated GnuCOBOL"] &&
               full["sha256"] == "59f3589ca986fe068dde32c8ca2a86fa6424d208598759697ce689a95f51a9bb" &&
               full["reverse_sha256"] == Digest::SHA256.hexdigest(report.fetch("reverse")) &&
               full["reverse_sha256"] == report["reverse_sha256"] &&
               report["invalid"] == [-1000000, 1000000, true, 1.5, nil, "+000001", "1\n2"]
          raise "invalid COBOL evidence"
        end
        limits = [0, 9, 10, 11, 95237, 95238, 95239, 999999]
        raise "missing COBOL boundary" unless inputs.uniq.size == count && ((limits + limits.map(&:-@)) - inputs).empty?
        inputs.zip(expected).each do |n, value|
          raise "invalid PIC S9(6)" unless n.is_a?(Integer) && n.abs <= 999999
          cells = [0, 50].map do |bias|
            q = (n.abs * 105 + bias) / 100
            next "+007.77 1" if q > 99999

            format("%s%03d.%02d 0", n.negative? ? "-" : "+", q / 100, q % 100)
          end
          raise "wrong invoice result" unless value == cells.join(" ")
        end
      end
      if number == 127
        validate_native_log!(report.fetch("log"), 6, [])
        PerlEvidence.validate!(report)
        unless report["sdk"] == "Perl 5.40.1 IV64 PPI 1.284" &&
               report.dig("ir", "contexts") == %w[scalar list void] &&
               %w[seq eq wantarray defined].all? { |op| report.dig("ir", "ops").include?([op, 2]) }
          raise "missing Perl context evidence"
        end
        raw = [nil, "", "0", "00", "-0", "+0", "1", "01", "-1", "+1", "1.0", "1e0", "1x",
               "abc", " 1 ", "2", "-2", "42", "-42", "9007199254740993"]
        targets = (-15..15).to_a + [42, -42, 9_007_199_254_740_993]
        raise "incomplete Perl domain" unless (raw.product(targets) - inputs).empty?
        inputs.zip(expected).each do |(s, n), value|
          if s.nil?
            raise "wrong undef context" unless value == "_|0||0|0|void"
            next
          end
          text = s == n.to_s ? 1 : 0
          numeric = s.to_i == n ? 1 : 0
          valid = text == 1 && numeric == 1 && n >= 0 ? 1 : 0
          truth = ["", "0"].include?(s) ? 0 : 1
          warn_count = ["", "abc", "1x"].include?(s) ? 1 : 0
          unless value == "#{valid}|4|#{valid},#{text},#{numeric},#{truth}|#{warn_count}|#{warn_count}|void"
            raise "incorrect Perl comparison or context"
          end
        end
      end
      if number == 126
        unless report.dig("compiler", "version").start_with?("Swift version 6.1.3 ") &&
               report.dig("ir", "plan") == [500, 1] && inputs.uniq.size == count &&
               report.fetch("rejected") == ["cannot assign to property", "has no member",
                                            "cannot convert value", "switch must be exhaustive"]
          raise "invalid Swift frontend"
        end
        traps = []
        inputs.zip(expected).each do |(role, amount, delta), value|
          unless [0, 1, 2].include?(role) && [amount, delta].all? { |x| x.is_a?(Integer) && x.between?(-2**63, 2**63 - 1) }
            raise "invalid Swift input"
          end
          sum = amount + delta
          copy = (sum + 2**63) % (2**64) - 2**63
          approval = copy >= 0 && (role == 2 || copy <= 500)
          decision = role.zero? ? "missing" : "#{approval ? 1 : 0} #{amount} #{copy} 1"
          traps << [amount.to_s, delta.to_s, -4] unless sum == copy
          raise "wrong Swift observation" unless value == "#{decision} #{sum == copy ? sum : 'trap'}"
        end
        builds = report.fetch("builds")
        unless traps.size == 42 && builds.map { |b| b["opt"] } == %w[-Onone -Onone -O -O] + ["-Onone"] * mutations &&
               builds.first(4).all? { |b| b["signals"] == traps } && report.fetch("replay").size == mutations
          raise "missing Swift overflow evidence"
        end
        validate_native_log!(report.fetch("log"), 6, [])
        SwiftEvidence.validate!(report, traps)
      end
      if number == 125
        require "date"
        numbers = inputs.map(&:last).uniq.sort
        core_output = numbers.map { |n| "#{n.div(10)}\n" }.join + "1\n1\n0\n0\nfalse\ntrue\n"
        unless report.dig("ir", "plan") == [500, 5, 10, 2] && numbers.size == 268 &&
               report.fetch("migration") == numbers.map { |n| [n] + [n.div(10)] * 3 } &&
               report.dig("rubycore", "count") == 274 &&
               report.dig("rubycore", "stdout") == Digest::SHA256.hexdigest(core_output)
          raise "incomplete Ruby migration"
        end
        validate_native_log!(report.fetch("log"), 34, [])
        RubyLeaveEvidence.validate!(report)
        inputs.zip(expected).each do |(m, f, t, u, y, a, b, z, c, d, n), value|
          raise "invalid Ruby dispatch" unless [0, 1].include?(m) && (0..4).cover?(f)
          days = Date.new(z,c,d).jd - Date.new(y,a,b).jd + 1
          balance = [0, t - u].max
          ok = f >= 2 && days.between?(1, balance)
          grant = ok && (m == 1 || n <= 500)
          fee = n.div(10) + (n >= 500 ? 3 : 5)
          row = [ok ? 1 : 0, grant ? 1 : 0, days, grant ? balance - days : balance, fee]
          raise "incorrect Ruby decision" unless value == row.join(" ")
        end
      end
      if number == 124
        validate_native_log!(report.fetch("log"), 6, [])
        FortranEvidence.validate!(report)
        unless report.dig("compiler", "version") == "15.2.0" &&
               report.dig("ir", "plan") == [2, 3, 6, 10] &&
               report.fetch("builds").map { |b| b["opt"] } == %w[-O0 -O0 -O2 -O2] + ["-O0"] * mutations &&
               report.fetch("replay").size == mutations
          raise "invalid Fortran configuration"
        end
        cells = (1..3).flat_map { |j| [[1, j], [2, j]] }
        unless inputs.uniq.size == count && inputs.each_slice(6).all? { |group|
          group.map { |r| r.first(6) }.uniq.size == 1 && group.map { |r| r.drop(6) } == cells
        }
          raise "incomplete Fortran matrix"
        end
        inputs.zip(expected).each do |r, value|
          a = r.first(6)
          raise "invalid int32" unless a.all? { |x| x.is_a?(Integer) && x.between?(-2**31, 2**31 - 1) }
          total = a.sum
          col = a.slice(2 * (r[7] - 1), 2)
          single = [total.to_f].pack("e").unpack1("e")
          s = [single / 6].pack("e").unpack1("l<")
          d = [total.fdiv(6)].pack("E").unpack1("q<")
          q = (total - total.remainder(6)) / 6
          row = [total, col.fetch(r[6] - 1), col.sum, q, s, d, total.abs <= 60 ? 1 : 0]
          raise "wrong Fortran result" unless value == row.join(" ")
        end
        report.fetch("replay").zip(report.fetch("mutants")).each do |run, m|
          raise "wrong Fortran replay" unless run["opt"] == "-O2" && run["lines"] == [m.fetch("actual")]
        end
      end
      if number == 123
        validate_native_log!(report.fetch("log"), 88, ["undefined", "mismatched types"])
        GoFeeEvidence.validate!(report)
        unless report.fetch("sdk").start_with?("go version go1.22.12 ") &&
               report.dig("ir", "widths") == [32, 64] && report.dig("ir", "plan") == [7, 1, 1] &&
               inputs.uniq.size == count && inputs.map(&:first).tally == { 32 => 512, 64 => 512 }
          raise "wrong Go target"
        end
        inputs.zip(expected).each do |(bits, kind, base, divisor), value|
          half = 2**(bits - 1)
          unless kind.between?(0, 4) && [base, divisor].all? { |n| n.is_a?(Integer) && n.between?(-half, half - 1) }
            raise "outside Go domain"
          end
          result = if kind != 4
                     "#{%w[absent invalid invalid denied].fetch(kind)} 0 0 0"
                   elsif divisor.zero?
                     "panic-divzero"
                   else
                     net = (base + 7 + half) % (2 * half) - half
                     r = net.remainder(divisor)
                     q = ((net - r) / divisor + half) % (2 * half) - half
                     "paid #{q} #{r} #{net}"
                   end
          raise "incorrect Go result" unless result == value
        end
      end
      if [123, 125].include?(number)
        digest = Digest::SHA256.new
        (-1..3).each do |role|
          (-1..1001).each do |amount|
            allowed = [1, 2].include?(role) && amount.between?(1, 1000)
            fee = allowed ? 5 + amount / 10 - (amount >= 500 ? 2 : 0) : 0
            approved = allowed && (role == 2 || amount <= 500)
            digest.update(JSON.generate([role, amount, allowed ? 1 : 0, fee, approved ? 1 : 0, approved ? amount + fee : 0]) + "\n")
          end
        end
        calls = report.fetch("log").select { |e| e["argv"].include?("policy") }
        unless report["policy"] == { "issue" => 95, "count" => 5015, "sha256" => digest.hexdigest } &&
               calls.size == (number == 123 ? 4 : 2) && calls.all? { |e| e["exit"] == 0 && e["stdout"] == digest.hexdigest }
          raise "incomplete policy replay"
        end
      end
      if number == 122
        unless report.dig("compiler", "version") == "8.5.4/8" && report.dig("ir", "strict") == 1 &&
               report.dig("ir", "fields") == [["1", 99], [1, 7], ["01", 11], [0, 3]] &&
               report.fetch("rejected").uniq.size == 10
          raise "invalid PHP frontend"
        end
        max = 2**63 - 1
        bases = [-2**63, -1, 0, max-11, max-10, max-7, max-6, max-3, max-2, max, "10", 10.0, nil, true]
        tokens = [nil, 0, "0", 1, "1", "01", "", 2, "abc"]
        keys = [1, "1", "01", 0, "0", "+1", "00", 2]
        unless inputs.uniq.size == count && (bases.product(tokens, keys) - inputs).empty?
          raise "missing PHP boundary rows"
        end
        validate_native_log!(report.fetch("log"), 6, [])
        PhpEvidence.validate!(report)
        inputs.each do |base, token, key|
          raise "invalid PHP call" unless tokens.any? { |v| v.eql?(token) } && keys.any? { |v| v.eql?(key) } &&
            (base.is_a?(Integer) ? base.between?(-2**63, max) : ["10", 10.0, nil, true].include?(base))
        end
      end
      if number == 121
        unless report["sdk"] == "scratch-vm@5.0.300" &&
               report["bundle"] == "749129c753a9d6fd48ecbcde879caddda74f97dbd226607307c6c2d5a5b0d9fa"
          raise "wrong Scratch VM"
        end
        numbers = (-20..20).to_a
        raw = numbers + numbers.map(&:to_s) + [true, false, "junk", " ", "", "007", "0x10", "+3"]
        idx = ["-1", "0", "1", "2", "3", "4", "last", "2.9", "junk", "", "01"]
        unless report["guard"] == { "raw" => raw, "idx" => idx } && inputs.uniq.size == count &&
               (raw.product(idx) - inputs).empty?
          raise "incomplete Scratch domain or guard"
        end
        ScratchEvidence.validate!(report)
      end
      if number == 120
        raise "unsubstantiated Delphi claim" unless report["delphi"] == "unverified"
        raise "repeated Pascal input" unless inputs.uniq.size == count
        %w[compiler replay].each do |name|
          lane = report.fetch(name)
          unless lane["version"] == "3.2.2" && lane.fetch("flags").take(5) == %w[-n -Mdelphi -Cr -Co -O1] &&
                 lane.fetch("output").size == (name == "compiler" ? mutations + 2 : mutations) &&
                 lane.fetch("compiler") == report.dig("compiler", "compiler")
            raise "inconsistent Pascal build"
          end
        end
        validate_native_log!(report.fetch("log"), 5, [])
        PascalEvidence.validate!(report)
        inputs.each do |present, tier, amount, parts|
          unless [0, 1].include?(present) && [0, 1, 2].include?(tier) &&
                 amount.between?(-2**63, 2**63 - 1) && parts.between?(-32768, 32767)
            raise "invalid Pascal domain"
          end
        end
      end
      if number == 119
        raise "wrong rustc" unless report.fetch("sdk").lines.include?("release: 1.96.1\n")
        codes = %w[E0308 E0382 E0502 E0505]
        errors = report.fetch("log").filter_map { |e| e["diagnostic"] }.sort
        unless report.fetch("rejected").keys.sort == codes && errors == codes.map { |c| "error[#{c}]" }
          raise "missing Rust compile failure"
        end
        raise "unexpected Rust guards" unless report["invalid"] == ["-1 1", "65536 1", "1 -1", "1 65536", "_ 65536", "x 1"]
        raise "repeated Rust inputs" unless inputs.uniq.size == count
        validate_native_log!(report.fetch("log"), 81, %w[E0382 E0505 E0502 E0308].map { |c| "error[#{c}]" })
        RustFeeEvidence.validate!(report)
      end
      if number == 118
        validate_native_log!(report.fetch("log"), 31, ["unsupported AST"] * 8)
        RVectorEvidence.validate!(report)
        raise "wrong R version" unless report["sdk"] == "GNU R 4.5.2"
        checks = ["is.integer(x)", "is.integer(y)", "k > 0L", "!is.na(k)", "k > 0L", "is.double(z)",
                  "length(x) <= 8L", "length(y) <= 8L", "length(z) <= 8L", "length(k) == 1L"]
        errors = checks.each_with_index.map { |expr, i| "#{i + 1} #{expr} is not TRUE" }
        raise "wrong R rejection" unless report["invalid"] == errors
        unless inputs.uniq.size == count && expected.map { |v| v.split.last(2) }.uniq.size == 4
          raise "missing R warning combinations"
        end
      end
      if number == 117
        validate_native_log!(report.fetch("log"), 5, [])
        SqlEvidence.validate!(report)
        raise "unexpected SQL frontend" unless report["sdk"] == "27.29.0"
        raise "incomplete SQL inputs" unless inputs.uniq.size == count
        %w[db replay].each do |lane|
          unless report.dig(lane, "version").to_s.split.take(3) == %w[postgres (PostgreSQL) 18.7]
            raise "wrong PostgreSQL version"
          end
        end
        unless report.dig("db", "errors") == Array.new(guards, "ERROR:  22003: integer out of range") &&
               report.dig("replay", "errors") == []
          raise "unexpected SQLSTATE"
        end
      end
      witnesses = report.fetch("mutants")
      unless witnesses.size == mutations && witnesses.map { |m| m.fetch("sha256") }.uniq.size == mutations
        raise "incomplete mutation campaign"
      end
      witnesses.each do |m|
        if number == 123
          other = m.fetch("amd64")
          i = inputs.index(other.fetch("input"))
          unless m.fetch("input").first == 32 && i && inputs[i].first == 64 && other["expected"] == expected[i] &&
                 other.fetch("actual").is_a?(String) && !other["actual"].empty? && other["actual"] != expected[i]
            raise "missing second Go witness"
          end
        end
        row = m.fetch(number == 110 ? "row" : "input")
        actual = m.fetch(number == 110 ? "observed" : "actual")
        raise "missing witness" unless actual.is_a?(String) && !actual.empty? && actual != m.fetch("expected")
        next if number == 112
        if number == 129
          unless row.is_a?(Array) && row.size == 2 && row.all? { |n| n.is_a?(Integer) && n.between?(0, 255) } &&
                 assembly_result(*row) == m["expected"] && m["output_sha256"].to_s.match?(/\A[a-f0-9]{64}\z/) &&
                 m["output_sha256"] != expected["sha256"]
            raise "invalid assembly witness"
          end
          next
        end

        index = inputs.index(row)
        raise "witness outside tested domain" unless index && expected[index] == m["expected"]
      end
    end

    def bind!(report, number)
      validate_domain!(report, number)
      raise "missing Kotlin rejections" if number == 137 && report.fetch("log").size != 33
      raise "missing GNAT runs" if number == 130 && !report.key?("runs")
      raise "missing COBOL execution logs" if number == 128 && report.fetch("log").size != 7
      if number == 125 && report.fetch("rejected") != RubyLeaveEvidence::DIAGNOSTICS
        raise "missing typed Ruby rejections"
      end
      lang, _, name, mod = PROFILES.fetch(number)
      fixture = "test/fixtures/ml50/#{lang}#{number}/#{name}"
      files = report.fetch("files")
      required = [fixture, "formal/ML50/#{mod}.lean", "tools/ml50_#{lang}.lean.in", "tools/ml50_#{lang}.py"]
      required.concat(%w[adapters/ml50/python/fee.py formal/ML50/Semantics.lean formal/ML50/Profiles.lean
                         formal/ML50/Syntax.lean]) if number == 110
      required.concat(%w[adapters/ml50/c/bounds.py adapters/ml50/c/bounds.ast tools/ml50_native_process.py
                         formal/ML50/Memory.lean]) if number == 111
      required.concat(%w[adapters/ml50/cpp/fee.py adapters/ml50/cpp/fee.ast tools/ml50_native_process.py]) if number == 112
      required.concat(%w[adapters/ml50/java/Analyze.java adapters/ml50/java/policy.ast tools/ml50_native_process.py]) if number == 113
      required.concat(%w[tools/ml50_r.R tools/ml50_native_process.py formal/ML50/ExtendedIR.lean]) if number == 118
      required.concat(%w[tools/ml50_scratch_driver.js tools/ml50_native_process.py formal/ML50/ExtendedIR.lean]) if number == 121
      required.concat(%w[adapters/ml50/kotlin/Main.kt adapters/ml50/kotlin/packages.sha256
                         tools/ml50_native_process.py formal/ML50/ExtendedIR.lean]) if number == 137
      required.concat(%w[tools/ml50_ada_native.py tools/ml50_native_process.py adapters/ml50/ada/packages.sha256
                         formal/ML50/ExtendedIR.lean]) if number == 130
      required.concat(%w[tools/ml50_assembly_driver.c tools/ml50_assembly_flags.c tools/ml50_assembly_native.py
                         tools/ml50_native_process.py adapters/ml50/assembly/packages.sha256 formal/ML50/ExtendedIR.lean]) if number == 129
      required.concat(%w[tools/ml50_cobol_exhaustive.py tools/ml50_cobol_native.py tools/ml50_native_process.py
                         adapters/ml50/cobol/packages.sha256 formal/ML50/ExtendedIR.lean]) if number == 128
      required.concat(%w[tools/ml50_perl_driver.pl tools/ml50_perl_native.py adapters/ml50/perl/packages.sha256
                         tools/ml50_native_process.py formal/ML50/ExtendedIR.lean]) if number == 127
      required.concat(%w[tools/ml50_swift_driver.swift tools/ml50_swift_native.py tools/ml50_native_process.py
                         formal/ML50/GoFee.lean formal/ML50/ExtendedIR.lean]) if number == 126
      required.concat(%w[test/fixtures/ml50/ruby125/leave.rbs tools/ml50_ruby_driver.rb test/fixtures/ml50/policy/policy.rb
                         import_examples/paid_leave.rb import_examples/paid_leave.rbs tools/ml50_native_process.py
                         formal/ML50/ExtendedIR.lean formal/ML50/Semantics.lean formal/ML50/Profiles.lean
                         adapters/ml50/ruby/adapter.rb lib/ml50/adapters.rb lib/ml50/adapter_sdk.rb]) if number == 125
      required.concat(%w[tools/ml50_fortran_driver.f90 tools/ml50_fortran_native.py
                         tools/ml50_native_process.py formal/ML50/ExtendedIR.lean]) if number == 124
      required.concat(%w[tools/ml50_go_driver.go test/fixtures/ml50/policy/policy.go tools/ml50_native_process.py
                         formal/ML50/ExtendedIR.lean adapters/ml50/go123/go.mod adapters/ml50/go123/go.sum
                         adapters/ml50/go123/main.go]) if number == 123
      required.concat(%w[tools/ml50_php_ast.php tools/ml50_php_driver.php tools/ml50_php_native.py
                         tools/ml50_native_process.py formal/ML50/ExtendedIR.lean]) if number == 122
      required.concat(%w[tools/ml50_pascal_driver.pas tools/ml50_pascal_native.py tools/ml50_native_process.py
                         formal/ML50/ExtendedIR.lean]) if number == 120
      required.concat(%w[adapters/ml50/rust/fee.mir tools/ml50_rust_driver.rs tools/ml50_native_process.py
                         formal/ML50/ExtendedIR.lean]) if number == 119
      required.concat(%w[adapters/ml50/sql/permissions.ast adapters/ml50/sql/requirements.txt
                         tools/ml50_native_process.py tools/ml50_sql_pg.py formal/ML50/ExtendedIR.lean]) if number == 117
      required.concat(%w[adapters/ml50/javascript/analyze.cjs adapters/ml50/javascript/authorize.ast
                         adapters/ml50/javascript/run.mjs tools/ml50_native_process.py formal/ML50/Numeric.lean]) if number == 115
      if [114, 116].include?(number)
        tree = number == 114 ? "payroll.ast" : "decision.ast"
        required.concat([tree, "Program.cs", "Runner.csproj"].map { |file| "adapters/ml50/#{lang}/#{file}" })
        required.concat(%w[tools/ml50_native_process.py tools/ml50_roslyn.py])
        required << "formal/ML50/JavaPolicy.lean" if number == 114
      end
      raise "missing inputs" unless (required - files.keys).empty?
      head, status = Open3.capture2("git", "rev-parse", "HEAD")
      raise "commit mismatch" unless status.success? && report.fetch("commit") == head.strip
      extra = [INDEX, "lib/ml50/profile_evidence.rb", "lib/ml50/lean_audit.rb",
               "lib/rails_formal/ml50_evidence.rb", "tools/ml50_#{lang}.rb", "lean-toolchain"]
      extra << "lib/ml50/java_policy_evidence.rb" if number == 113
      extra << "lib/ml50/sql_evidence.rb" if number == 117
      extra << "lib/ml50/r_vector_evidence.rb" if number == 118
      extra << "lib/ml50/rust_fee_evidence.rb" if number == 119
      extra << "lib/ml50/pascal_evidence.rb" if number == 120
      extra << "lib/ml50/scratch_evidence.rb" if number == 121
      extra << "lib/ml50/native_json.rb" if [120, 122, 124, 126, 127, 128, 129, 130].include?(number)
      extra << "lib/ml50/ada_evidence.rb" if number == 130
      extra << "lib/ml50/kotlin_evidence.rb" if number == 137
      extra << "lib/ml50/assembly_evidence.rb" if number == 129
      extra << "lib/ml50/cobol_evidence.rb" if number == 128
      extra << "lib/ml50/perl_evidence.rb" if number == 127
      extra << "lib/ml50/swift_evidence.rb" if number == 126
      extra << "lib/ml50/fortran_evidence.rb" if number == 124
      extra << "lib/ml50/ruby_leave_evidence.rb" if number == 125
      extra << "lib/ml50/php_evidence.rb" if number == 122
      extra << "lib/ml50/go_fee_evidence.rb" if number == 123
      extra << "lib/ml50/javascript_evidence.rb" if number == 115
      extra << "lib/ml50/roslyn_evidence.rb" if [114, 116].include?(number)
      paths = (files.keys + extra).uniq
      raise "untracked inputs" unless system("git", "ls-files", "--error-unmatch", "--", *paths, out: File::NULL)
      raise "modified inputs" unless system("git", "diff", "--quiet", "HEAD", "--", *paths)
      hashes = paths.to_h { |path| [path, Digest::SHA256.hexdigest(File.binread(path).gsub("\r\n", "\n"))] }
      raise "source digest mismatch" unless hashes.slice(*files.keys) == files
      source = File.binread(fixture).gsub("\r\n", "\n")
      report.fetch("mutants").each do |m|
        a, b = m.fetch("change")
        changed = source.gsub(a) { b }
        raise "mutation digest mismatch" unless changed != source && Digest::SHA256.hexdigest(changed) == m["sha256"]
      end
      snapshot = JSON.parse(File.binread(INDEX))
      GATE.validate_snapshot!(snapshot)
      issue = snapshot.fetch("issues").find { |i| i["number"] == number }
      conditions = issue.fetch("conditions")
      raise "unreviewed condition set" unless conditions.map { |c| c["id"] } == (1..5).map { |i| "#{number}.C#{i}" }
      parts = [%w[ir files], %w[axioms statements observations], %w[mutants observations],
               %w[reverse invalid observations], %w[commit tcb command]]
      parts[1..3].each { |fields| fields << "exhaustive" } if number == 128
      if number == 137
        parts[0].concat(%w[sdk jvm log])
        parts[1].concat(%w[inputs expected log])
        parts[2].concat(%w[inputs expected seed log])
        parts[3] << "log"
        parts[4].concat(%w[sdk jvm lean generated_sha256 reverse_sha256 log])
      end
      if number == 130
        parts[0].concat(%w[sdk runs log])
        parts[1].concat(%w[inputs expected runs log])
        parts[2].concat(%w[inputs expected seed runs log])
        parts[3].concat(%w[runs log])
        parts[4].concat(%w[sdk lean generated_sha256 reverse_sha256 runs log])
      end
      if number == 129
        parts[0].concat(%w[sdk log])
        parts[1].concat(%w[count add_flags log])
        parts[2].concat(%w[count log])
        parts[3] << "log"
        parts[4].concat(%w[sdk lean generated_sha256 reverse_sha256 log])
      end
      if [127, 128].include?(number)
        parts[0].concat(%w[sdk log])
        parts[1].concat(%w[inputs expected log])
        parts[2].concat(%w[inputs expected seed log])
        parts[3] << "log"
        parts[4].concat(%w[sdk lean generated_sha256 reverse_sha256 log])
      end
      if number == 125
        parts[0].concat(%w[sdk versions rejected log])
        parts[1].concat(%w[inputs expected migration rubycore policy log])
        parts[2].concat(%w[inputs expected seed log])
        parts[3].concat(%w[policy log])
        parts[4].concat(%w[sdk versions lean rubycore generated_sha256 reverse_sha256 log])
      end
      if [124, 126].include?(number)
        parts[0].concat(%w[compiler log])
        parts[0] << "rejected" if number == 126
        parts[1].concat(%w[inputs expected builds log])
        parts[2].concat(%w[inputs expected seed builds replay log])
        parts[3].concat(%w[builds log])
        parts[4].concat(%w[compiler lean generated_sha256 reverse_sha256 builds replay log])
      end
      if number == 123
        parts[0].concat(%w[sdk rejected log])
        parts[1].concat(%w[inputs expected policy log])
        parts[2].concat(%w[inputs expected seed log])
        parts[3].concat(%w[policy log])
        parts[4].concat(%w[sdk lean generated_sha256 reverse_sha256 log])
      end
      if number == 122
        parts[0].concat(%w[compiler rejected log])
        parts[1].concat(%w[inputs expected log])
        parts[2].concat(%w[inputs expected seed log])
        parts[3] << "log"
        parts[4].concat(%w[compiler lean generated_sha256 reverse_sha256 log])
      end
      if number == 121
        parts[0].concat(%w[sdk bundle])
        parts[1].concat(%w[inputs expected log])
        parts[2].concat(%w[inputs expected seed log])
        parts[3].concat(%w[guard log])
        parts[4].concat(%w[sdk bundle lean generated_sha256 reverse_sha256 log])
      end
      if number == 120
        parts[0].concat(%w[compiler delphi])
        parts[1].concat(%w[inputs expected compiler log])
        parts[2].concat(%w[inputs expected seed compiler replay log])
        parts[3].concat(%w[compiler log])
        parts[4].concat(%w[compiler replay delphi lean generated_sha256 reverse_sha256 log])
      end
      if number == 119
        parts[0].concat(%w[sdk rejected log])
        parts[1].concat(%w[inputs expected log])
        parts[2].concat(%w[inputs expected seed log])
        parts[3] << "log"
        parts[4].concat(%w[sdk lean generated_sha256 reverse_sha256 log])
      end
      if number == 118
        parts[0].concat(%w[sdk log])
        parts[1].concat(%w[inputs expected log])
        parts[2].concat(%w[inputs expected seed log])
        parts[3] << "log"
        parts[4].concat(%w[sdk lean generated_sha256 reverse_sha256 log])
      end
      if number == 117
        parts[0].concat(%w[sdk rejected])
        parts[1].concat(%w[inputs expected db log])
        parts[2].concat(%w[inputs expected seed db replay log])
        parts[3].concat(%w[db log])
        parts[4].concat(%w[sdk db replay lean generated_sha256 reverse_sha256 log])
      end
      if number == 115
        parts[0].concat(%w[node rejected log])
        parts[1].concat(%w[inputs expected log])
        parts[2].concat(%w[inputs expected seed log])
        parts[3] << "log"
        parts[4].concat(%w[node lean generated_sha256 reverse_sha256 log])
      end
      if [114, 116].include?(number)
        parts[0].concat(%w[sdk rejected log])
        parts[1].concat(%w[inputs expected runtime log])
        parts[2].concat(%w[inputs expected seed log])
        parts[3] << "log"
        parts[4].concat(%w[sdk runtime lean generated_sha256 reverse_sha256 log])
      end
      if number == 113
        parts[0].concat(%w[javac rejected log])
        parts[1].concat(%w[inputs expected java log])
        parts[2].concat(%w[inputs expected seed log])
        parts[3] << "log"
        parts[4].concat(%w[javac java lean generated_sha256 reverse_sha256 log])
      end
      if number == 112
        parts[0].concat(%w[gcc clang log])
        parts[1].concat(%w[lifetime_probe inputs_sha256 log])
        parts[2].concat(%w[inputs_sha256 count log])
        parts[3] << "log"
        parts[4].concat(%w[gcc clang lean generated_sha256 log])
      end
      if number == 111
        parts[0].concat(%w[versions log])
        parts[1].concat(%w[inputs expected faults log])
        parts[2].concat(%w[inputs expected seed log])
        parts[3].concat(%w[guards log])
        parts[4].concat(%w[versions lean generated_sha256 reverse_sha256 log])
      end
      if number == 110
        parts[0].concat(%w[frontend_rejections python])
        parts[1].concat(%w[inputs expected])
        parts[2].concat(%w[inputs expected seed])
        parts[3] << "guard_results"
        parts[4].concat(%w[python lean generated_sha256 reverse_sha256])
      end
      report["criterion_bindings"] = {
        "repository" => snapshot.fetch("repository"), "revision" => issue.fetch("revision"),
        "body_sha256" => issue.fetch("body_sha256"), "inputs" => hashes,
        "propositions" => report.fetch("statements").transform_values { |s| GATE.proposition_sha256(s) },
        "conditions" => conditions.zip(parts).map do |c, fields|
          evidence = fields.to_h { |f| [f, GATE.canonical_contract_sha256({ "value" => report.fetch(f) })] }
          c.merge("artifact_digests" => evidence, "status" => "unverified")
        end,
        "release_eligible" => false
      }
    end
  end
end
