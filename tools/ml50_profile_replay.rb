# frozen_string_literal: true

require "open3"
require "tempfile"
require_relative "../lib/ml50/profile_probe"
require_relative "../lib/ml50/canonical"

module ML50
  # Generate closed Lean propositions from observed results, never from arbitrary
  # Lean text supplied by the report. This checks correspondence on fixed inputs.
  module ProfileReplay
    module_function

    ROOT = File.expand_path("..", __dir__)
    NAMES = {
      "vbscript_wsh" => "vbscriptProfile",
      "assembly_x86_64" => "assemblyProfile",
      "fortran_2018" => "fortranProfile",
      "lua_5_4_8" => "luaProfile",
      "scala_3_3_6" => "scalaProfile",
      "kotlin_2_2_21" => "kotlinProfile",
      "dotnet_vb_16_9" => "vbIntegerProfile",
      "perl_5_42_integer" => "perlIntegerProfile",
      "c_17" => "cProfile", "cpp_20" => "cppProfile", "csharp_12" => "csharpProfile",
      "go_1_22" => "goProfile", "java_21" => "javaProfile", "javascript_es2024" => "jsProfile",
      "python_3_12" => "pythonProfile", "ruby_4" => "rubyProfile", "rust_1" => "rustProfile",
      "sqlite_3" => "sqliteProfile", "typescript_5" => "tsProfile"
    }.freeze
    CASES = %w[neg_lhs neg_rhs zero max_plus_one null short_circuit unicode].freeze
    # Each version must come from its own successful subprocess. The remaining
    # entries are compile and run commands, in the order used by ProfileProbe.
    NODE_VERSION = /\Av(?:2[2-9]|[3-9]\d)\./
    COMMANDS = {
      "vbscript_wsh" => [/Windows Script Host Version \d+\.\d+/, nil],
      "assembly_x86_64" => [/\ANASM version \d+\.\d+/, /\d+\.\d+/, nil, nil, nil],
      "fortran_2018" => [/\d+\.\d+/, nil, nil],
      "lua_5_4_8" => [/\ALua 5\.4\.8 /, nil],
      "scala_3_3_6" => [/\A(?:openjdk|java) 21\./, nil, nil],
      "kotlin_2_2_21" => [/\A(?:openjdk|java) 21\./, nil, nil],
      "dotnet_vb_16_9" => [/\A8\./, nil, nil],
      "perl_5_42_integer" => [/\Av5\.42\./, nil],
      "c_17" => [/\d+\.\d+/, nil, nil], "cpp_20" => [/\d+\.\d+/, nil, nil],
      "csharp_12" => [/\A8\./, nil, nil], "go_1_22" => [/\Ago version go1\.22\./, nil],
      "java_21" => [/\A(?:openjdk|java) 21\./, nil], "javascript_es2024" => [NODE_VERSION, nil],
      "python_3_12" => [/\APython 3\.12\./, nil], "ruby_4" => [/\Aruby 4\./, nil],
      "rust_1" => [/\Arustc 1\./, nil, nil], "sqlite_3" => [/\A3\./, nil],
      "typescript_5" => [NODE_VERSION, /\AVersion 5\./, nil, nil]
    }.freeze
    MODES = {
      "div_mode" => { "floor" => "floorDiv", "trunc" => "truncDiv", "binary64" => "binary64" },
      "int_width" => { "unbounded" => "unbounded", "signed32" => "signed32", "signed64" => "signed64",
                       "binary64" => "ieee754Safe" },
      "overflow_mode" => { "arbitrary" => "arbitrary", "wrap" => "wrap", "ub_error" => "ubError",
                           "binary64" => "exactBinary64", "panic" => "panic", "promote_real" => "promoteReal" },
      "truthiness" => { "strict_bool" => "strictBool", "ecmascript" => "ecmascript",
                        "rubyish" => "rubyish", "pythonic" => "pythonic" }
    }.freeze

    def profile_spec(id)
      p = AdapterSDK::PROFILES.fetch(id)
      raise "invalid profile metadata" unless p["id"] == id && [true, false].include?(p["bool_as_int"])
      fields = MODES.map { |field, values| "." + values.fetch(p.fetch(field)) }
      fields[0] = ".sqlite" if id == "sqlite_3" && fields[0] == ".truncDiv"
      "SemanticProfile.mk \"#{id}\" #{fields.join(' ')} #{p['bool_as_int']}"
    end

    def outcome(value)
      case value
      when Integer
        raise "oversized integer" if value.abs > 2**64
        ".ok (.int (#{value}))"
      when Float
        return ".ok (.half (-3))" if value == -1.5
        return ".ok (.realInt 9223372036854775808)" if value == 2**63
        raise "unsupported real observation"
      when nil then ".ok .none"
      when "Infinity" then ".ok (.infinity false)"
      when "div_by_zero", "undefined_division" then ".err .divByZero"
      when "undefined_overflow" then ".err .overflowUB"
      when "overflow_panic" then ".err .overflowPanic"
      else raise "unexpected observation"
      end
    end

    def proposition(id, key, observed)
      profile = NAMES.fetch(id)
      run = "eval #{profile} 4 []"
      case key
      when "short_circuit"
        expected = id == "sqlite_3" ? [0, 0] : [false, 0]
        raise "wrong short circuit observation" unless observed.eql?(expected)
        # Missing RHS is a sentinel. A forced read must fail in the positive control.
        return "#{run} (.bin .and (.lit (.bool false)) (.var \"touch\")) = .ok (.bool false) ∧ " \
               "#{run} (.bin .and (.lit (.bool true)) (.var \"touch\")) = .err .unboundVar"
      when "unicode"
        raise "Unicode changed" unless observed == "猫🙂"
        return "#{run} (.lit (.str \"猫🙂\")) = .ok (.str \"猫🙂\") ∧ " \
               "\"猫🙂\".toUTF8.data.toList = [#{observed.bytes.join(', ')}]"
      when "null"
        raise "not null" unless observed.nil?
        return "#{run} (.lit .none) = .ok .none"
      end
      width = AdapterSDK::PROFILES.fetch(id).fetch("int_width")
      max = { "signed32" => 2**31 - 1, "binary64" => 2**53 - 1 }.fetch(width, 2**63 - 1)
      op, a, b = { "neg_lhs" => ["div", -3, 2], "neg_rhs" => ["div", 3, -2],
                   "zero" => ["div", 1, 0], "max_plus_one" => ["add", max, 1] }.fetch(key)
      "#{run} (.bin .#{op} (.lit (.int (#{a}))) (.lit (.int (#{b})))) = #{outcome(observed)}"
    end

    def check_digest(file, recorded)
      data = File.binread(File.join(ROOT, file)).gsub("\r\n", "\n")
      hashes = [data, data.gsub("\n", "\r\n")].map { |s| Digest::SHA256.hexdigest(s) }
      raise "stale source #{file}" unless hashes.include?(recorded)
    end

    # The executable path may vary across hosts. Bind every argument and
    # require compilation and execution to refer to the same output.
    def check_commands(id, log, fixture)
      argv = log.map { |entry| entry.fetch("command") }
      unless argv.flatten(1).all? { |arg| arg.is_a?(String) && !arg.empty? }
        raise "invalid command argument #{id}"
      end
      tool = argv.first.first
      version = [tool, "--version"]
      source = "<fixtures>/#{fixture}"
      expected = case id
                 when "vbscript_wsh"
                   [[tool, "//?"], [tool, "//Nologo", source]]
                 when "assembly_x86_64"
                   cc = argv[1].first
                   fmt = argv[2][2]
                   exe = argv.last.first
                   raise "invalid format #{id}" unless %w[win64 elf64].include?(fmt)
                   raise "invalid executable #{id}" unless %w[<tmp>/oracle <tmp>/oracle.exe].include?(exe)
                   [[tool, "-v"], [cc, "--version"], [tool, "-f", fmt, source, "-o", "<tmp>/oracle.obj"],
                    [cc, "<tmp>/oracle.obj", "-o", exe], [exe]]
                 when "fortran_2018"
                   exe = argv.last.first
                   raise "invalid executable #{id}" unless %w[<tmp>/oracle <tmp>/oracle.exe].include?(exe)
                   [version, [tool, "-std=f2018", source, "-o", exe], [exe]]
                 when "lua_5_4_8"
                   [[tool, "-v"], [tool, "-E", source]]
                 when "scala_3_3_6"
                   cp = File.readlines(ScalaRuntime::LOCK).map { |line| "<scala>/#{line.split.fetch(1)}" }.join(":")
                   [version, [tool, "-Xmx384m", "-XX:ActiveProcessorCount=2", "-cp", cp, "dotty.tools.dotc.Main",
                              "-Werror", "-release", "21", "-classpath", cp, "-d", "<tmp>/oracle.jar", source],
                    [tool, "-Dfile.encoding=UTF-8", "-Dstdout.encoding=UTF-8", "-cp", "<tmp>/oracle.jar:#{cp}", "ScalaOracle"]]
                 when "kotlin_2_2_21"
                   jars = File.readlines(KotlinRuntime::LOCK).map { |line| "<kotlin>/#{line.split.fetch(1)}" }
                   lib = "<kotlin>/kotlin-stdlib-2.2.21.jar"
                   [version, [tool, "-Xmx384m", "-XX:ActiveProcessorCount=2", "-cp", jars.join(":"),
                              "org.jetbrains.kotlin.cli.jvm.K2JVMCompiler", "-no-stdlib", "-no-reflect",
                              "-Werror", "-jvm-target", "21", "-classpath", lib, "-d", "<tmp>/classes", source],
                    [tool, "-Dfile.encoding=UTF-8", "-Dstdout.encoding=UTF-8", "-cp", "<tmp>/classes:#{lib}", "KotlinOracleKt"]]
                 when "perl_5_42_integer" then [[tool, "-e", "print $^V"], [tool, source]]
                 when "go_1_22" then [[tool, "version"], [tool, "run", source]]
                 when "java_21" then [version, [tool, "-Dfile.encoding=UTF-8", source]]
                 when "sqlite_3" then [[tool, "-rsqlite3", "-e", "puts SQLite3::SQLITE_VERSION"], [tool, source]]
                 when "typescript_5"
                   tsc = argv[1][0...-1]
                   unless tsc.size == 1 || (tsc.size == 2 && tsc.first == tool)
                     raise "invalid compiler command #{id}"
                   end
                   [version, [*tsc, "--version"],
                    [*tsc, "--target", "ES2022", "--strict", "--outDir", "<tmp>", source],
                    [tool, "<tmp>/typescript_5.js"]]
                 when "csharp_12", "dotnet_vb_16_9"
                   ext = id == "dotnet_vb_16_9" ? "vb" : "cs"
                   [version, [tool, "build", "<tmp>/Oracle.#{ext}proj", "--nologo", "-o", "<tmp>/out"],
                    [tool, "<tmp>/out/Oracle.dll"]]
                 when "rust_1", "c_17", "cpp_20"
                   exe = argv.last.first
                   raise "invalid executable #{id}" unless %w[<tmp>/oracle <tmp>/oracle.exe].include?(exe)
                   flags = case id
                           when "rust_1" then %w[-C overflow-checks=yes -C panic=unwind]
                           when "c_17" then %w[-x c -std=c17 -fexec-charset=UTF-8]
                           else %w[-x c++ -std=c++20 -fexec-charset=UTF-8]
                           end
                   [version, [tool, *flags, source, "-o", exe], [exe]]
                 when "ruby_4", "python_3_12", "javascript_es2024"
                   [version, [tool, source]]
                 else raise "unrecognized profile #{id}"
                 end
      raise "unexpected command #{id}" unless argv == expected
    end

    SOURCES = %w[lib/ml50/adapter_sdk.rb lib/ml50/adapters.rb lib/ml50/profile_probe.rb tools/ml50_profile_probe.rb
                 lib/ml50/kotlin_runtime.rb adapters/ml50/kotlin/packages.sha256
                 lib/ml50/jvm_runtime.rb adapters/ml50/scala/packages.sha256].freeze

    def check_revision!(revision)
      raise "invalid probe commit" unless revision.is_a?(String) && revision.match?(/\A[0-9a-f]{40}\z/)
      fixtures = ProfileProbe::FILES.values.uniq.map { |name| "test/fixtures/ml50/oracles/#{name}" }
      (SOURCES + fixtures).each do |path|
        recorded, status = Open3.capture2("git", "show", "#{revision}:#{path}", chdir: ROOT, binmode: true)
        current = File.binread(File.join(ROOT, path))
        unless status.success? && recorded.gsub("\r\n", "\n") == current.gsub("\r\n", "\n")
          raise "probe source differs from recorded commit: #{path}"
        end
      end
    end

    # dotnet build prints temporary directories and elapsed time. Only that
    # stream is unstable. Keep the complete runtime and version transcripts.
    def comparable(row)
      return row unless %w[csharp_12 dotnet_vb_16_9].include?(row.fetch("profile"))

      commands = row.fetch("commands").dup
      commands[1] = commands.fetch(1).except("stdout_sha256")
      row.merge("commands" => commands)
    end

    def replay_profile!(recorded)
      id = recorded.fetch("profile")
      fresh = ProfileProbe.compare(id)
      raise "native probe failed for #{id}" unless fresh["status"] == "matched"
      unless Canonical.json(comparable(recorded)) == Canonical.json(comparable(fresh))
        raise "native probe differs for #{id}"
      end
      Canonical.sha256(comparable(fresh))
    end

    def contracts(report)
      raise "wrong report" unless report.values_at("issue", "criterion", "status") == [90, "#90.C1", "matched_with_guards"]
      raise "wrong probe command" unless report["command"] == "ruby tools/ml50_profile_probe.rb"
      rows = report.fetch("profiles")
      unless rows.map { |r| r.fetch("profile") }.sort == NAMES.keys.sort && AdapterSDK::PROFILES.keys.sort == NAMES.keys.sort
        raise "incomplete profile set"
      end
      SOURCES.each do |file|
        check_digest(file, report.fetch("sha256").fetch(file))
      end
      rows.flat_map do |row|
        id = row.fetch("profile")
        fixture = ProfileProbe::FILES.fetch(id)
        raise "wrong fixture" unless row.fetch("fixture") == fixture
        check_digest("test/fixtures/ml50/oracles/#{fixture}", row.fetch("sha256"))
        log = row.fetch("commands")
        commands = COMMANDS.fetch(id)
        raise "incomplete runtime log" unless log.length == commands.length
        raise "empty native output for #{id}" if log.last["stdout_sha256"] == Digest::SHA256.hexdigest("")
        log.zip(commands).each do |c, version|
          unless c["status"] == "ok" && c["exit_code"].eql?(0) && c["stdout_sha256"].to_s.match?(/\A[a-f0-9]{64}\z/) &&
                 c["command"].is_a?(Array) && !c["command"].empty?
            raise "invalid runtime log for #{id}"
          end
          if version ? !version.match?(c["version"].to_s) : c.key?("version")
            raise "unexpected runtime version for #{id}"
          end
        end
        check_commands(id, log, fixture)
        versions = log.filter_map { |c| c["version"] }
        checks = row.fetch("checks")
        raise "unexpected cases" unless checks.keys.sort == CASES.sort && row["status"] == "matched"
        model = ProfileProbe.model(id)
        statements = { "profile" => "#{NAMES.fetch(id)} = #{profile_spec(id)}" }
        CASES.each do |key|
          c = checks.fetch(key)
          guard = %w[c_17 cpp_20 fortran_2018].include?(id) && %w[zero max_plus_one].include?(key)
          expected = guard ? { "zero" => "undefined_division", "max_plus_one" => "undefined_overflow" }.fetch(key) : model.fetch(key)
          unless c.fetch("native").eql?(expected) && c.fetch("model").eql?(model.fetch(key)) &&
                 c["match"] == true && c["guard_only"] == guard
            raise "observation mismatch #{id} #{key}"
          end
          statements[key] = proposition(id, key, c.fetch("native"))
        end
        statements.map do |key, statement|
          { "profile" => id, "versions" => versions, "primitive" => key, "type" => statement,
            "theorem" => "probe_#{id}_#{key}", "guard_only" => key != "profile" && checks[key]["guard_only"] }
        end
      end
    end

    STANDARD_AXIOMS = %w[propext Classical.choice Quot.sound].freeze

    def dependencies(output, name)
      lines = output.lines.map(&:strip).select { |line| line.start_with?("'#{name}' ") }
      raise "missing or duplicate axiom output for #{name}" unless lines.length == 1
      line = lines.first.delete_prefix("'#{name}' ")
      return [] if line == "does not depend on any axioms"

      match = /\Adepends on axioms: \[([^\]]+)\]\z/.match(line)
      raise "invalid axiom output #{line}" unless match
      used = match[1].split(", ")
      raise "unapproved axioms #{used}" unless (used - STANDARD_AXIOMS).empty?

      used
    end

    def verify(rows)
      source = +"import ML50\nopen ML50\n"
      rows.each do |row|
        name = row.fetch("theorem")
        proof = row.fetch("type").include?("∧") ? "⟨rfl, rfl⟩" : "rfl"
        proof = yield(row) if block_given?
        source << "theorem #{name} : #{row.fetch('type')} := #{proof}\n#print axioms #{name}\n"
      end
      Tempfile.create(["Replay", ".lean"]) do |f|
        f.write(source)
        f.close
        output, status = Open3.capture2e("lake", "env", "lean", f.path, chdir: ROOT)
        raise output.lines.first(24).join unless status.success?
        rows.each do |row|
          row["axioms"] = dependencies(output, row.fetch("theorem"))
        end
      end
      Digest::SHA256.hexdigest(source)
    end
  end
end

if $PROGRAM_NAME == __FILE__
  probe = ML50::ProfileReplay
  file = File.expand_path(ARGV.fetch(0))
  input = File.binread(file)
  report = JSON.parse(input)
  rows = probe.contracts(report)
  probe.check_revision!(report.fetch("commit"))
  replays = report.fetch("profiles").to_h { |row| [row.fetch("profile"), probe.replay_profile!(row)] }
  Dir.chdir(probe::ROOT) do
    system("lake", "build", "ML50", out: $stderr, exception: true)
    digest = probe.verify(rows)
    revision = IO.popen(%w[git rev-parse HEAD], &:read).strip
    raise "missing Git revision" unless revision.match?(/\A[0-9a-f]{40}\z/)
    inputs = Dir["formal/ML50{,/*}.lean"] + %w[tools/ml50_profile_replay.rb lib/ml50/canonical.rb lean-toolchain lakefile.toml]
    puts JSON.pretty_generate({
      "criterion" => "#90.C3", "report_sha256" => Digest::SHA256.hexdigest(input),
      "probe_revision" => report.fetch("commit"), "native_replay_sha256" => replays,
      "revision" => revision, "inputs_sha256" => inputs.sort.to_h { |path| [path, Digest::SHA256.file(path).hexdigest] },
      "command" => "ruby tools/ml50_profile_replay.rb <profile-report.json>",
      "lean_version" => IO.popen(%w[lake env lean --version], &:read).strip,
      "lean_source_sha256" => digest, "axioms" => rows.flat_map { |r| r["axioms"] }.uniq, "contracts" => rows,
      "scope" => "Closed computations on the recorded inputs with independent local native reruns.",
      "assumptions" => ["Local compilers and runtimes", "Unsigned local logs", "dotnet build stdout excluded from comparison"],
      "limitations" => ["No general IEEE rounding theorem", "No native side effect trace proof",
                        "The null comparison is a value projection, not an assertion about memory representation",
                        "Unicode checks the observed scalar sequence and Lean UTF-8 encoding, not native string indexing",
                        "SQLite boolean 0 corresponds to false", "C/C++ guards exclude undefined executions"]
    })
  end
end
