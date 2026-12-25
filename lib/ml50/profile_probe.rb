# frozen_string_literal: true

require "json"
require "tmpdir"
require "fileutils"
require_relative "adapters"
require_relative "kotlin_runtime"

module ML50
  # Fixed inputs only. Source files, tools, observations and checks are kept
  # separate so a failed compilation cannot become a successful comparison.
  module ProfileProbe
    ROOT = File.expand_path("../../test/fixtures/ml50/oracles", __dir__)
    FILES = {
      "vbscript_wsh" => "vbscript_wsh.vbs",
      "assembly_x86_64" => "assembly_x86_64.asm",
      "fortran_2018" => "fortran_2018.f90",
      "lua_5_4_8" => "lua_5_4_8.lua",
      "scala_3_3_6" => "ScalaOracle.scala",
      "kotlin_2_2_21" => "KotlinOracle.kt",
      "dotnet_vb_16_9" => "dotnet_vb_16_9.vb",
      "perl_5_42_integer" => "perl_5_42_integer.pl",
      "ruby_4" => "ruby_4.rb", "python_3_12" => "python_3_12.py", "go_1_22" => "go_1_22.go",
      "typescript_5" => "typescript_5.ts", "javascript_es2024" => "javascript_es2024.mjs",
      "java_21" => "JavaOracle.java", "csharp_12" => "csharp_12.cs", "rust_1" => "rust_1.rs",
      "c_17" => "checked.c", "cpp_20" => "checked.c", "sqlite_3" => "sqlite.rb"
    }.freeze

    class ProbeError < StandardError; end

    class Native
      attr_reader :log

      def initialize
        @log = []
      end

      def command(*argv, version: nil)
        result = AdapterSDK.run_sandboxed(argv, timeout_seconds: 120)
        out = result.fetch("stdout").dup.force_encoding("UTF-8").strip
        display = ScalaRuntime.display(KotlinRuntime.display(argv)).map do |arg|
          token = arg.tr("\\", "/").gsub(ROOT, "<fixtures>").gsub(@dir.tr("\\", "/"), "<tmp>")
          token.match?(%r{\A(?:[A-Za-z]:)?/}) && !token.start_with?("//") ? File.basename(token) : token
        end
        @log << { "command" => display,
                  "status" => result["status"], "exit_code" => result["exit_code"],
                  "stdout_sha256" => Digest::SHA256.hexdigest(result["stdout"].b) }
        raise ProbeError, "#{result['status']} #{argv.first}: #{result['stderr'].to_s[0, 300]}" unless result["status"] == "ok"
        if version
          @log.last["version"] = out.lines.first.to_s.strip
          raise ProbeError, "unexpected runtime version: #{out}" unless version.match?(out)
        end
        out
      end

      def run(profile)
        path = File.join(ROOT, FILES.fetch(profile))
        Dir.mktmpdir("ml50-profile") do |dir|
          @dir = dir
          exe = File.join(dir, Gem.win_platform? ? "oracle.exe" : "oracle")
          argv = case profile
                 when "vbscript_wsh"
                   command(Adapters::CSCRIPT_BIN, "//?", version: /Windows Script Host Version \d+\.\d+/)
                   [Adapters::CSCRIPT_BIN, "//Nologo", path]
                 when "assembly_x86_64"
                   command(Adapters::NASM_BIN, "-v", version: /\ANASM version \d+\.\d+/)
                   command(Adapters::GCC_BIN, "--version", version: /\d+\.\d+/)
                   obj = File.join(dir, "oracle.obj")
                   command(Adapters::NASM_BIN, "-f", Gem.win_platform? ? "win64" : "elf64", path, "-o", obj)
                   command(Adapters::GCC_BIN, obj, "-o", exe)
                   [exe]
                 when "fortran_2018"
                   command(Adapters::GFORTRAN_BIN, "--version", version: /\d+\.\d+/)
                   command(Adapters::GFORTRAN_BIN, "-std=f2018", path, "-o", exe)
                   [exe]
                 when "lua_5_4_8"
                   command(Adapters::LUA_BIN, "-v", version: /\ALua 5\.4\.8 /)
                   [Adapters::LUA_BIN, "-E", path]
                 when "perl_5_42_integer"
                   command(Adapters::PERL_BIN, "-e", "print $^V", version: /\Av5\.42\./)
                   [Adapters::PERL_BIN, path]
                 when "ruby_4"
                   command(Adapters::RUBY_BIN, "--version", version: /ruby 4\./)
                   [Adapters::RUBY_BIN, path]
                 when "python_3_12"
                   command(Adapters::PYTHON_BIN, "--version", version: /Python 3\.12\./)
                   [Adapters::PYTHON_BIN, path]
                 when "go_1_22"
                   command(Adapters::GO_BIN, "version", version: /go1\.22\./)
                   [Adapters::GO_BIN, "run", path]
                 when "scala_3_3_6"
                   command(Adapters::JAVA_BIN, "--version", version: /\A(?:openjdk|java) 21\./)
                   build, run = ScalaRuntime.commands(Adapters::JAVA_BIN, path, File.join(dir, "oracle.jar"))
                   command(*build)
                   run
                 when "kotlin_2_2_21"
                   command(Adapters::JAVA_BIN, "--version", version: /\A(?:openjdk|java) 21\./)
                   build, run = KotlinRuntime.commands(Adapters::JAVA_BIN, path, File.join(dir, "classes"))
                   command(*build)
                   run
                 when "java_21"
                   command(Adapters::JAVA_BIN, "--version", version: /(?:openjdk|java) 21\./)
                   [Adapters::JAVA_BIN, "-Dfile.encoding=UTF-8", path]
                 when "javascript_es2024", "typescript_5"
                   command(Adapters::NODE_BIN, "--version", version: /\Av(?:2[2-9]|[3-9]\d)\./)
                   if profile == "typescript_5"
                     tsc = ENV["ML50_TSC_JS"] ? [Adapters::NODE_BIN, ENV.fetch("ML50_TSC_JS")] : ["tsc"]
                     command(*tsc, "--version", version: /Version 5\./)
                     command(*tsc, "--target", "ES2022", "--strict", "--outDir", dir, path)
                     path = File.join(dir, "typescript_5.js")
                   end
                   [Adapters::NODE_BIN, path]
                 when "c_17", "cpp_20"
                   cpp = profile == "cpp_20"
                   compiler = cpp ? Adapters::CXX_BIN : Adapters::GCC_BIN
                   command(compiler, "--version", version: /\d+\.\d+/)
                   command(compiler, "-x", cpp ? "c++" : "c", cpp ? "-std=c++20" : "-std=c17",
                           "-fexec-charset=UTF-8", path, "-o", exe)
                   [exe]
                 when "rust_1"
                   command(Adapters::RUSTC_BIN, "--version", version: /rustc 1\./)
                   command(Adapters::RUSTC_BIN, "-C", "overflow-checks=yes", "-C", "panic=unwind", path, "-o", exe)
                   [exe]
                 when "sqlite_3"
                   command(Adapters::RUBY_BIN, "-rsqlite3", "-e", "puts SQLite3::SQLITE_VERSION", version: /\A3\./)
                   [Adapters::RUBY_BIN, path]
                 when "csharp_12", "dotnet_vb_16_9"
                   dotnet = Adapters::DOTNET_BIN
                   command(dotnet, "--version", version: /\A8\./)
                   vb = profile == "dotnet_vb_16_9"
                   ext = vb ? "vb" : "cs"
                   FileUtils.cp(path, File.join(dir, "Program.#{ext}"))
                   project = File.join(dir, "Oracle.#{ext}proj")
                   File.write(project, vb ? Adapters::VB_PROJECT : Adapters::CSHARP_PROJECT)
                   command(dotnet, "build", project, "--nologo", "-o", File.join(dir, "out"))
                   [dotnet, File.join(dir, "out", "Oracle.dll")]
                 end
          JSON.parse(command(*argv))
        end
      end
    end

    module_function

    def literal(value)
      { "kind" => "lit", "value" => value }
    end

    def evaluate(profile, node, env = {})
      outcome = AdapterSDK.eval_ir(node, env, profile_id: profile)
      return outcome.fetch("kind") if outcome.fetch("status") == "err"

      value = outcome.fetch("value")
      value.is_a?(Float) && !value.finite? ? value.to_s : value
    end

    def model(profile)
      width = AdapterSDK.profile!(profile).fetch("int_width")
      maximum = { "signed32" => 2**31 - 1, "binary64" => 2**53 - 1 }.fetch(width, 2**63 - 1)
      binary = lambda do |op, a, b|
        evaluate(profile, { "kind" => "bin", "op" => op, "lhs" => literal(a), "rhs" => literal(b) })
      end
      reads = 0
      env = { "touch" => true }
      env.define_singleton_method(:key?) { |name| reads += 1; super(name) }
      expr = { "kind" => "bin", "op" => "and", "lhs" => literal(false), "rhs" => { "kind" => "var", "name" => "touch" } }
      short = evaluate(profile, expr, env)
      short = short ? 1 : 0 if profile == "sqlite_3" && [true, false].include?(short)
      pair = [short, reads]
      unless evaluate(profile, expr.merge("lhs" => literal(true)), env) == true && reads == 1
        raise ProbeError, "right operand positive control failed"
      end
      {
        "neg_lhs" => binary.call("div", -3, 2), "neg_rhs" => binary.call("div", 3, -2),
        "zero" => binary.call("div", 1, 0), "max_plus_one" => binary.call("add", maximum, 1),
        "null" => evaluate(profile, literal(nil)), "short_circuit" => pair,
        "unicode" => evaluate(profile, literal("猫🙂"))
      }
    end

    def compare(profile)
      native = Native.new
      actual = native.run(profile)
      expected = model(profile)
      raise ProbeError, "invalid result fields" unless actual.is_a?(Hash) && actual.keys.sort == expected.keys.sort

      checks = expected.to_h do |key, value|
        guard = %w[c_17 cpp_20 fortran_2018].include?(profile) && %w[zero max_plus_one].include?(key)
        matched = if guard
                    { "zero" => %w[div_by_zero undefined_division],
                      "max_plus_one" => %w[overflow_ub undefined_overflow] }.fetch(key) == [value, actual[key]]
                  else
                    value.eql?(actual.fetch(key))
                  end
        [key, { "model" => value, "native" => actual[key], "match" => matched, "guard_only" => guard }]
      end
      { "profile" => profile, "fixture" => FILES.fetch(profile),
        "sha256" => Digest::SHA256.file(File.join(ROOT, FILES.fetch(profile))).hexdigest,
        "commands" => native.log, "checks" => checks,
        "status" => checks.values.all? { |item| item["match"] } ? "matched" : "mismatch" }
    rescue ProbeError, JSON::ParserError, JvmRuntime::Unavailable => e
      { "profile" => profile, "commands" => native.log, "status" => "error", "reason" => e.message }
    end
  end
end
