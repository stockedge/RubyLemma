# frozen_string_literal: true

require "sqlite3"
require_relative "../lib/ml50/native_batch"
require_relative "../lib/ml50/guarded_roundtrip"
require_relative "../lib/ml50/lean_audit"

module ML50
  class RoundTripReplay
    ROOT = File.expand_path("..", __dir__)
    G = GuardedRoundTrip
    THEOREMS = %w[guard_complete guard_sound lean_roundtrip source_roundtrip preserve_forward preserve_reverse reject_prop_reference reject_nullable reject_division insufficient_fuel].freeze
    SOURCE = "unit * qty + qty"
    def source(lang)
      G::SIGILS.include?(lang) ? "$unit * $qty + $qty" : SOURCE
    end
    LANGS = (Adapters::ROUND_TRIP_LANGUAGES + G::LOCAL_PROFILES.keys).freeze
    ROWS = (1..31).flat_map { |u| (1..u).map { |q| G.guard!("unit" => u, "qty" => q) } }.freeze
    LEAN = %w[lake env lean --run tools/ml50_roundtrip.lean].freeze

    def command(*argv)
      r = @runner.run(argv, cwd: ROOT, timeout_ms: 90_000)
      unless r.spawned? && !r.timed_out? && r.exit_code == 0 && !r.stdout_truncated && !r.stderr_truncated
        raise "roundtrip oracle failed: #{r.spawn_error} #{r.stderr[0,400]} #{r.stdout[0,300]}"
      end
      @commands << { argv: [File.basename(argv.first), *argv.drop(1)], exit: r.exit_code,
                     stdout_sha256: Digest::SHA256.hexdigest(r.stdout), stderr_sha256: Digest::SHA256.hexdigest(r.stderr) }
      r.stdout
    end

    def self.check!(values, expected)
      raise "invalid row count" unless values.size == ROWS.size && expected.size == ROWS.size
      ROWS.each_with_index do |row, i|
        u, q = row.values_at("unit", "qty")
        x = (u + 3) * q
        y = u * q + q
        raise "Lean observation #{i}" unless expected[i].eql?([u, q, x, x, y])
        raise "forward mismatch #{i}" unless values[i].take(2).eql?([x, x])
        raise "reverse mismatch #{i}" unless values[i].drop(2).eql?([y, y])
      end
      true
    end

    def replay
      command("lake", "build", "ML50.RoundTrip")
      lines = command(*LEAN).lines(chomp: true)
      axioms, statements = LeanAudit.consume(lines, THEOREMS, namespace: "ML50.RoundTrip")
      raise "invalid forward fixture" unless lines.size == 1
      forward = lines.first
      inputs = LANGS.flat_map do |lang|
        generated = G.artifact(lang, forward).fetch("source")
        [G.import(lang, generated), G.import(lang, source(lang))]
      end
      results = command(*LEAN, *inputs).lines(chomp: true)
      raise "audit drift" unless LeanAudit.consume(results, THEOREMS, namespace: "ML50.RoundTrip") == [axioms, statements]
      raise "fixture drift" unless results.shift == forward
      languages = LANGS.each_with_index.to_h do |lang, i|
        profile, reverse = results.shift.split(":", 2)
        raise "wrong profile or import" unless profile == G.profile_for(lang) && reverse == inputs[2 * i + 1]
        expected = results.shift(ROWS.size).map { |line| line.split.map { |n| Integer(n, 10) } }
        expressions = [G.emit(lang, forward), G.emit(lang, inputs[2 * i]), source(lang), G.emit(lang, reverse)]
        raise "reverse reparse mismatch" unless G.import(lang, expressions.last) == reverse
        result = NativeBatch.run(lang, expressions, ROWS)
        raise "#{lang} failed #{result.inspect[0,1200]}" unless result["status"] == "ok"
        values = result.delete("values")
        self.class.check!(values, expected)
        [lang, result.merge(profile: profile, expressions: expressions, reverse_ir: reverse,
                            forward_rows: values.size, reverse_rows: values.size,
                            observations_sha256: Digest::SHA256.hexdigest(JSON.generate(values)))]
      end
      raise "extra observations" unless results.empty?
      { languages: languages, forward_ir: forward, axioms: axioms, statements: statements }
    end

    def run
      Dir.mktmpdir("rt104") do |dir|
        @commands = []
        @runner = SDK::ProcessRunner.new(stdout_path: File.join(dir, "out"), stderr_path: File.join(dir, "err"))
        commit = command("git", "rev-parse", "HEAD").strip
        versions = { ruby: RUBY_DESCRIPTION, sqlite: SQLite3::SQLITE_VERSION, sqlite_gem: SQLite3::VERSION,
          lean: command("lake", "env", "lean", "--version").strip }
        [Adapters::PYTHON_BIN, Adapters::NODE_BIN, Adapters::GCC_BIN, Adapters::CXX_BIN, Adapters::GFORTRAN_BIN,
         Adapters::JAVA_BIN, Adapters::RUSTC_BIN, Adapters::DOTNET_BIN, Adapters::GO_BIN].each do |exe|
          versions[File.basename(exe)] = command(exe, exe == Adapters::GO_BIN ? "version" : "--version").lines.first.strip
        end
        versions["perl"] = command(Adapters::PERL_BIN, "-e", "print $^V").strip
        versions["lua"] = command(Adapters::LUA_BIN, "-v").strip
        versions["cscript"] = command(Adapters::CSCRIPT_BIN, "//?").lines.first.strip
        versions["nasm"] = command(Adapters::NASM_BIN, "-v").lines.first.strip
        versions["powershell"] = command(ENV.fetch("PWSH_BIN", "pwsh"), "-NoProfile", "-Version").strip
        raise "unexpected Lua version" unless versions["lua"].start_with?("Lua 5.4.8 ")
        raise "unexpected PowerShell version" unless versions["powershell"] == "PowerShell 7.6.9"
        versions["kotlin"] = File.basename(KotlinRuntime.jars.find { |path| path.include?("/kotlin-compiler-") })
        versions["scala"] = File.basename(ScalaRuntime.jars.find { |path| path.include?("/scala3-compiler_3-") })
        files = %w[formal/ML50/RoundTrip.lean formal/ML50/Semantics.lean formal/ML50/Profiles.lean
                   lib/ml50/jvm_runtime.rb lib/ml50/kotlin_runtime.rb adapters/ml50/kotlin/packages.sha256
                   adapters/ml50/scala/packages.sha256
                   tools/ml50_roundtrip.lean tools/ml50_roundtrip.rb lib/ml50/guarded_roundtrip.rb
                   lib/ml50/adapters.rb lib/ml50/adapter_sdk.rb lib/ml50/native_batch.rb lib/ml50/lean_audit.rb
                   lib/ml50/sdk/process_runner.rb lean-toolchain test/ml50_roundtrip_test.rb .github/workflows/ml50-profiles.yml]
        replay.merge(commit: commit, versions: versions, commands: @commands, criteria: %w[104.C1 104.C2 104.C3 104.C4],
          contract: G::CONTRACT, inputs_sha256: Digest::SHA256.hexdigest(JSON.generate(ROWS)),
          enumeration: "all 1 <= qty <= unit < 32", fuel: 32,
          files: files.to_h { |f| [f, Digest::SHA256.file(File.join(ROOT, f)).hexdigest] },
          trusted: %w[Lean.kernel Lean.runtime Ruby native_toolchains SQLite],
          excluded: %w[unregistered_emitters arbitrary_Prop proof_reconstruction negative_literals
                       unbounded_arithmetic universal_parser_proof native_codegen_proof])
      end
    end
  end
end

puts JSON.pretty_generate(ML50::RoundTripReplay.new.run) if $PROGRAM_NAME == __FILE__
