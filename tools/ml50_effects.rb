#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require_relative "../lib/ml50/effects"
require_relative "../lib/ml50/lean_audit"
require_relative "../lib/ml50/sdk/process_runner"

module ML50
  class EffectsReplay
    ROOT = File.expand_path("..", __dir__)
    CLI = "tools/quint/node_modules/@informalsystems/quint/dist/src/cli.js"
    THEOREMS = %w[pure_frame insert_pure effect_order trace_order trace_finish rollback_empty
                  partial_visible http_after_commit queue_after_http atomic_prefix_safety ordered_delivery].freeze
    BOUNDS = { seed: 97, max_steps: 7, max_samples: 40 }.freeze
    CASES = { "buggy" => "no_partial_terminal", "outage" => "delivery_never_fails" }.freeze

    def command(*argv, exit_code: 0)
      result = @runner.run(argv, cwd: ROOT, timeout_ms: 90_000)
      unless result.spawned? && !result.timed_out? && result.exit_code == exit_code &&
             !result.stdout_truncated && !result.stderr_truncated
        raise "effect command failed: #{result.spawn_error} #{result.stderr[0,250]} #{result.stdout[0,350]}"
      end
      @log << { argv: argv.map { |arg| arg.gsub(@tmp, "<tmp>") }, exit_code: result.exit_code,
                stdout_sha256: Digest::SHA256.hexdigest(result.stdout),
                stderr_sha256: Digest::SHA256.hexdigest(result.stderr) }
      [result.stdout, result.stderr]
    end

    def quint(init, invariant, itf: nil)
      args = ["node", CLI, "run", Effects::MODEL, "--backend=typescript", "--verbosity=1",
              "--init", init, "--invariant", invariant, "--seed", BOUNDS[:seed].to_s,
              "--max-steps", BOUNDS[:max_steps].to_s, "--max-samples", BOUNDS[:max_samples].to_s]
      args += ["--out-itf", itf] if itf
      text = command(*args, exit_code: itf ? 1 : 0).join("\n")
      if itf
        unless text.include?("[violation]") && text.include?("Invariant violated") && text.include?(invariant)
          raise "expected Quint violation of #{invariant}"
        end
      elsif !text.include?("[ok] No violation found") || text.include?("[violation]")
        raise "missing bounded safety result"
      end
    end

    def run
      Dir.mktmpdir("effects97") do |dir|
        @tmp = dir
        @runner = SDK::ProcessRunner.new(stdout_path: File.join(dir, "out"), stderr_path: File.join(dir, "err"))
        @log = []
        commit = command("git", "rev-parse", "HEAD").first.strip
        versions = { ruby: RUBY_DESCRIPTION, sqlite3: SQLite3::SQLITE_VERSION, gem: SQLite3::VERSION,
                     lean: command("lake", "env", "lean", "--version").first.strip,
                     node: command("node", "--version").first.strip,
                     quint: command("node", CLI, "--version").first.strip }
        raise "wrong Quint CLI" unless versions[:quint] == "0.35.0"
        command("lake", "build", "ML50.Effects")
        lines = command("lake", "env", "lean", "--run", "tools/ml50_effects.lean").first.lines(chomp: true)
        axioms, statements = LeanAudit.consume(lines, THEOREMS, namespace: "ML50.ExtendedIR.Effects")
        traces = [true, false].product((0..3).to_a).map do |atomic, fault|
          Effects.run(atomic: atomic, fault: fault)
        end
        fields = %w[atomic fault phase durable pending http queued]
        observed = traces.flatten.map { |state| state.values_at(*fields).join(",") }
        raise "Lean and runtime effect traces differ" unless lines == observed

        quint("init", "safe")
        replays = CASES.map do |init, property|
          path = File.join(dir, "#{init}.itf.json")
          quint(init, property, itf: path)
          doc = JSON.parse(File.binread(path))
          trace = Effects.replay(doc, init)
          { init: init, invariant: property, terminal: trace.last, steps: trace.length - 1,
            itf: doc.merge("#meta" => doc.fetch("#meta").slice("format", "source", "status")) }
        end
        files = [Effects::MODEL, "formal/ML50/Effects.lean", "formal/ML50/ExtendedIR.lean", "tools/ml50_effects.lean",
                 "tools/ml50_effects.rb", "lib/ml50/effects.rb", "lib/ml50/lean_audit.rb", "lib/ml50/sdk/process_runner.rb",
                 "tools/quint/package-lock.json", "lean-toolchain"]
        { commit: commit, criteria: %w[97.C1 97.C2 97.C3 97.C4], versions: versions, commands: @log,
          files: files.to_h { |file| [file, Digest::SHA256.file(File.join(ROOT, file)).hexdigest] },
          axioms: axioms, statements: statements, traces: traces, counterexamples: replays,
          safety: BOUNDS.merge(invariant: "safe", result: "no_violation_in_sample", scope: "atomic"),
          liveness: { status: "unproved", fairness: "none assumed for safety",
                      assumptions_for_eventual_delivery: %w[fair_retry_scheduler eventual_HTTP_recovery available_queue],
                      retry_modelled: false },
          trusted: %w[Lean.kernel Lean.runtime Quint.typescript Ruby SQLite Net::HTTP Thread::Queue],
          limitations: %w[fixed_clock local_HTTP single_process_queue isolated_database no_production_refinement] }
      end
    end
  end
end

puts JSON.pretty_generate(ML50::EffectsReplay.new.run) if $PROGRAM_NAME == __FILE__
