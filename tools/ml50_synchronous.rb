# frozen_string_literal: true

require "digest"
require "json"
require "tmpdir"
require_relative "../lib/ml50/lean_audit"
require_relative "../lib/ml50/sdk/process_runner"

module ML50
  class ScanReplay
    ROOT = File.expand_path("..", __dir__)
    FIXTURE = "test/fixtures/ml50/synchronous/scan.sv"
    THEOREMS = %w[reset_priority disabled_holds pipeline late_ignored initial_valid output_held invariant scan_tick trace_valid closed reachable_subset].freeze
    MUTANTS = %w[late_input bypass_register enable_over_reset unsaturated_timer].freeze
    ROWS = 4096 * 4

    def self.parse(line, width)
      fields = line.split
      raise "unknown signal or malformed sample" unless fields.size == width && fields.all? { |x| /\A\d+\z/.match?(x) }
      fields.map(&:to_i)
    end

    def self.compare(lean, simulation)
      raise "incomplete trace" unless lean.size == ROWS && simulation.size == ROWS
      counts = Hash.new(0)
      examples = {}
      previous = 0
      transitions = {}
      lean.each_with_index do |line, i|
        ref = parse(line, 8)
        observed = parse(simulation[i], 12)
        seq, idx = i.divmod(4)
        pins = (seq >> (3 * idx)) & 7
        previous = 0 if idx.zero?
        stimulus = [seq, idx, seq * 30 + idx * 6 + 12, pins, pins ^ 7, previous]
        raise "wrong stimulus or stale state" unless ref.take(6) == stimulus
        raise "simulation mismatch #{ref} vs #{observed}" unless ref == observed.take(8)
        work, result = ref.last(2)
        raise "out of range" if observed.drop(5).any? { |x| x > 31 }
        raise "premature output" unless work & 1 == previous & 1
        raise "unstable registers" unless work >> 1 == result >> 1
        age = (result >> 1) & 3
        raise "timer invariant" unless age <= 2 && result.odd? == (age == 2)
        key = [previous, pins]
        raise "nondeterministic transition" unless (transitions[key] ||= result) == result
        MUTANTS.each_with_index do |name, j|
          next if observed[8 + j] == result
          counts[name] += 1
          examples[name] ||= { sequence: seq, cycle: idx, expected: result, got: observed[8 + j] }
        end
        previous = result
      end
      raise "undetected mutant" unless counts.keys.sort == MUTANTS.sort
      raise "missing state/input pair" unless transitions.keys.sort == [0, 8, 18, 29].product((0..7).to_a)
      { traces: ROWS / 4, cycles: ROWS, distinct_transitions: transitions.size, differences: counts, witnesses: examples }
    end

    def command(*argv, version: false)
      r = @runner.run(argv, cwd: ROOT, timeout_ms: 90_000)
      unless r.spawned? && !r.timed_out? && r.exit_code == 0 && !r.stdout_truncated && !r.stderr_truncated
        raise "scan oracle failed: #{r.spawn_error} #{r.stderr[0,400]} #{r.stdout[0,200]}"
      end
      clean = argv.map { |arg| arg.gsub(@relative, "$TMP").gsub(@wsl || "$NO_WSL", "$ML50_WSL_IV") }
      @commands << { argv: clean, exit: r.exit_code, stdout_sha256: Digest::SHA256.hexdigest(r.stdout),
                     stderr_sha256: Digest::SHA256.hexdigest(r.stderr) }
      version ? (r.stdout + r.stderr).lines.first.to_s.strip : r.stdout
    end

    def run
      Dir.mktmpdir("scan103", ROOT) do |dir|
        @relative = File.basename(dir)
        @wsl = ENV["ML50_WSL_IV"]
        @runner = SDK::ProcessRunner.new(stdout_path: File.join(dir, "out"), stderr_path: File.join(dir, "err"))
        @commands = []
        compiler = ["iverilog"]
        runtime = ["vvp"]
        if @wsl
          modules = "#{@wsl}/lib/x86_64-linux-gnu/ivl"
          compiler = ["wsl.exe", "-e", "#{@wsl}/bin/iverilog", "-B", modules]
          runtime = ["wsl.exe", "-e", "#{@wsl}/bin/vvp", "-M", modules]
        end
        commit = command("git", "rev-parse", "HEAD").strip
        versions = { ruby: RUBY_DESCRIPTION, lean: command("lake", "env", "lean", "--version").strip,
                     compiler: command(*compiler, "-V", version: true), simulator: command(*runtime, "-V", version: true) }
        raise "wrong simulator" unless versions[:compiler].include?("Icarus") && versions[:simulator].include?("Icarus")
        command("lake", "build", "ML50.Synchronous")
        lines = command("lake", "env", "lean", "--run", "tools/ml50_synchronous.lean").lines(chomp: true)
        axioms, statements = LeanAudit.consume(lines, THEOREMS, namespace: "ML50.Synchronous")
        path = "#{@relative}/bench.vvp"
        command(*compiler, "-g2012", "-s", "bench", "-o", path, FIXTURE)
        simulation = command(*runtime, path).lines(chomp: true)
        files = %W[formal/ML50/Synchronous.lean tools/ml50_synchronous.lean tools/ml50_synchronous.rb
                   #{FIXTURE} lib/ml50/lean_audit.rb lib/ml50/sdk/process_runner.rb
                   test/ml50_synchronous_test.rb lean-toolchain .github/workflows/ml50-profiles.yml]
        self.class.compare(lines, simulation).merge(
          commit: commit, criteria: %w[103.C1 103.C2 103.C3 103.C4], commands: @commands, versions: versions,
          axioms: axioms, statements: statements, files: files.to_h { |f| [f, Digest::SHA256.file(File.join(ROOT, f)).hexdigest] },
          simulator_artifact_sha256: Digest::SHA256.file(File.join(ROOT, path)).hexdigest,
          input_sha256: Digest::SHA256.hexdigest(lines.map { |s| s.split.take(5).join(" ") }.join("\n")),
          enumeration: "reset then all four-scan sequences of 3-bit inputs, low digit first, invert pins after sample",
          phase_ns: { sample: 1, invert: 2, compute: 3, publish: 5, observe: 6 }, precision_ps: 1,
          assumptions: %w[binary_inputs deterministic_single_writer stable_at_edges synchronous_reset nonblocking_updates],
          trusted: %w[Lean.kernel Lean.runtime Ruby Icarus.Verilog vvp],
          excluded: %w[X_Z_logic clock_domain_crossing physical_timing metastability PLC_runtime synthesis hardware],
          physical_hardware_validated: false)
      end
    end
  end
end

puts JSON.pretty_generate(ML50::ScanReplay.new.run) if $PROGRAM_NAME == __FILE__
