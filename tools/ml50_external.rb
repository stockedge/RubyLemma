# frozen_string_literal: true

require "fileutils"
require_relative "../lib/ml50/external_checker"

module ML50
  class ExternalReplay
    ROOT = File.expand_path("..", __dir__)
    FIX = "test/fixtures/ml50/external"
    CRITERIA = { "105.C1" => "tool selection and trust boundary", "105.C2" => "bound source, IR and solver query",
                 "105.C3" => "propagate non-decisions", "105.C4" => "independent C and Rust pipelines" }.freeze
    FILES = %w[tools/ml50_external.rb lib/ml50/external_checker.rb lib/ml50/sdk/process_runner.rb
               lib/ml50/sdk/evidence.rb test/ml50_external_test.rb ml50/adr-105.md .github/workflows/ml50-profiles.yml].freeze
    attr_reader :commands

    # Local consistency only. Independent provenance requires the release gate.
    def self.bound?(report)
      return false unless report["issue"] == 105 && report["criteria"] == CRITERIA &&
                          report["base_commit"].to_s.match?(/\A[0-9a-f]{40}\z/)
      return false unless report["files"] == FILES.to_h { |f| [f, Digest::SHA256.file(File.join(ROOT, f)).hexdigest] }
      rows = report.fetch("cases")
      pairs = %w[c rust].product(%w[positive negative])
      return false unless rows.map { |r| r.values_at("language", "kind") } == pairs
      rows.all? do |r|
        lang, kind = r.values_at("language", "kind")
        file = "#{FIX}/score.#{lang == 'c' ? 'c' : 'rs'}"
        fixture = File.binread(File.join(ROOT, file))
        positive = kind == "positive"
        source = positive ? fixture : fixture.sub("37", "38")
        expected = positive ? "unsat" : "sat"
        hashes = ExternalChecker.binding(source, r.fetch("llvm"), r.fetch("smt2"))
        log = r.fetch("commands")
        output = r.fetch("stdout")
        r["source"] == source && r["source_path"] == file &&
          r["id"] == "#{lang}-#{kind}" && r["criteria"] == CRITERIA.keys &&
          r["fixture_sha256"] == Digest::SHA256.hexdigest(fixture) &&
          r["sha256"] == %w[source llvm smt2].zip(hashes).to_h &&
          r["matched"] == true && r["checker"] == (positive ? "equivalent" : "counterexample") &&
          r["outcome"] == (positive ? "ok" : "counterexample") &&
          output.strip == expected && log.length == 2 &&
          log.last["stdout_sha256"] == Digest::SHA256.hexdigest(output) &&
          log.last["stderr_sha256"] == Digest::SHA256.hexdigest("") &&
          log.all? { |c| c["exit"] == 0 && c["timeout"] == false && c["spawned"] == true && !c["signal"] &&
                        c["stdout_truncated"] == false && c["stderr_truncated"] == false }
      end
    rescue KeyError, TypeError, NoMethodError, ExternalChecker::Unsupported
      false
    end

    def initialize
      @commands = []
      @base = ENV["ML50_WSL_LLVM"]
      @clang = [ENV.fetch("CLANG", "clang")]
      @solver = [ENV.fetch("Z3", "z3")]
      if @base
        @clang = ["wsl.exe", "-e", "env", "LD_LIBRARY_PATH=#{@base}/lib/x86_64-linux-gnu",
                  "#{@base}/lib/llvm-21/bin/clang"]
        @solver = ["wsl.exe", "-e", "z3"]
      end
      @rust = [ENV.fetch("RUSTC", "rustc")]
    end

    def invoke(argv)
      r = @runner.run(argv, timeout_ms: 60_000, cwd: ROOT)
      @commands << { "argv" => argv.map { |s| s.gsub(@dir, "$TMP").gsub(@base || "$NA", "$ML50_WSL_LLVM") },
                     "exit" => r.exit_code, "timeout" => r.timed_out?, "signal" => r.signal,
                     "spawned" => r.spawned?, "stdout_truncated" => r.stdout_truncated,
                     "stderr_truncated" => r.stderr_truncated, "stdout_sha256" => Digest::SHA256.hexdigest(r.stdout),
                     "stderr_sha256" => Digest::SHA256.hexdigest(r.stderr), "stderr" => r.stderr[0, 300] }
      r
    end

    def success?(r)
      r.spawned? && !r.timed_out? && r.exit_code == 0 && !r.stdout_truncated && !r.stderr_truncated
    end

    def version(argv)
      r = invoke(argv)
      raise "tool version unavailable #{r.stderr}" unless success?(r) && !r.stdout.strip.empty?
      r.stdout.lines.map(&:strip).reject { |s| s.start_with?("InstalledDir:") }
    end

    def check(language, mutant)
      first = @commands.length
      ext = language == "c" ? "c" : "rs"
      file = "#{FIX}/score.#{ext}"
      input = File.binread(File.join(ROOT, file))
      kind = mutant ? "negative" : "positive"
      entry = { "id" => "#{language}-#{kind}", "language" => language, "kind" => kind,
                "source_path" => file, "fixture_sha256" => Digest::SHA256.hexdigest(input),
                "criteria" => CRITERIA.keys, "matched" => false, "adapter_status" => "available" }
      source = mutant ? input.sub("37", "38") : input
      entry["source"] = source
      path = "#{@dir}/score.#{ext}"
      File.binwrite(File.join(ROOT, path), source)
      output = "#{@dir}/#{language}-#{kind}.ll"
      compiler = if language == "c"
                   [*@clang, "-std=c17", "-S", "-emit-llvm", "-O1", path, "-o", output]
                 else
                   [*@rust, "-O", "--crate-type=lib", "--emit=llvm-ir", path, "-o", output]
                 end
      r = invoke(compiler)
      unless success?(r)
        entry["outcome"] = r.timed_out? ? "timeout" : (r.spawned? ? "failure" : "unavailable")
        return entry
      end
      ir = File.binread(File.join(ROOT, output)).force_encoding("UTF-8")
      entry["llvm"] = ir
      query = ExternalChecker.translate(ir)
      entry["smt2"] = query
      hashes = ExternalChecker.binding(source, ir, query)
      entry["sha256"] = %w[source llvm smt2].zip(hashes).to_h
      script = "#{@dir}/query.smt2"
      File.binwrite(File.join(ROOT, script), query)
      result = invoke([*@solver, "-smt2", script])
      verdict = ExternalChecker.verdict(result)
      entry["checker"] = verdict
      entry["stdout"] = result.stdout
      entry["matched"] = verdict == (mutant ? "counterexample" : "equivalent")
      entry["outcome"] = verdict == "equivalent" ? "ok" : verdict
      entry
    rescue ExternalChecker::Unsupported => e
      entry.merge!("outcome" => "unsupported", "reason" => e.message)
    ensure
      entry["commands"] = @commands.drop(first) if entry
    end

    def run
      versions = { "ruby" => RUBY_DESCRIPTION }
      ledger = SDK::Evidence::Manifest.new(root: ROOT, issue: 105, toolchain: versions, criteria: CRITERIA)
      FileUtils.mkdir_p(File.join(ROOT, ".lake"))
      Dir.mktmpdir("external105", File.join(ROOT, ".lake")) do |dir|
        @dir = ".lake/#{File.basename(dir)}"
        @runner = SDK::ProcessRunner.new(stdout_path: File.join(dir, "out"), stderr_path: File.join(dir, "err"))
        versions["clang"] = version([*@clang, "--version"])
        versions["rustc"] = version([*@rust, "-vV"])
        versions["z3"] = version([*@solver, "-version"])
        version_log = commands.dup
        %w[c rust].product([false, true]).each { |lang, mutant| ledger.add_case(check(lang, mutant)) }
        ledger.to_h.merge("version_log" => version_log,
          "files" => FILES.to_h { |f| [f, Digest::SHA256.file(File.join(ROOT, f)).hexdigest] },
          "trusted" => %w[Clang rustc LLVM Ruby SSA_translator Z3],
          "excluded" => %w[proof_certificate general_LLVM FFI_callers native_machine_code memory concurrency],
          "contract" => "extern C score(u32 x,u32 y) -> u32; ((13*x+y) modulo 2^32) XOR 37; pure, total",
          "solver_scope" => "all 2^64 input pairs, QF_BV")
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  report = ML50::ExternalReplay.new.run
  puts JSON.pretty_generate(report)
  exit 1 unless report.dig("summary", "all_matched") && ML50::ExternalReplay.bound?(report)
end
