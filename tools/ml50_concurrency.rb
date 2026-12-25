# frozen_string_literal: true

require "digest"
require "json"
require "tmpdir"
require_relative "../lib/ml50/concurrency"
require_relative "../lib/ml50/lean_audit"
require_relative "../lib/ml50/sdk/process_runner"

module ML50
  class ScheduleAudit
    ROOT = File.expand_path("..", __dir__)
    THEOREMS = %w[progress_rank opposite_cycle lost_update conflict_before_finish sc_increment atomic_safe ordered_safe].freeze
    FILES = %w[formal/ML50/Concurrency.lean tools/ml50_concurrency.lean lib/ml50/concurrency.rb
               tools/ml50_concurrency.rb lib/ml50/lean_audit.rb lib/ml50/sdk/process_runner.rb
               lean-toolchain test/ml50_concurrency_test.rb .github/workflows/ml50-profiles.yml].freeze
    # Independent counts for total schedules, races, lost updates and terminal blocks.
    EXPECTED = { "plain" => [6, 6, 4, 0], "splitSC" => [6, 0, 4, 0], "fetchAddSC" => [2, 0, 0, 0],
                 "ordered" => [2, 0, 0, 0], "inverted" => [6, 0, 0, 2] }.freeze

    def self.audit(records)
      traces = ConcurrentReplay.verify(records)
      counts = traces.group_by { |x| x[:profile] }.transform_values do |group|
        [group.size, group.count { |x| x[:safety][:race] }, group.count { |x| x[:safety][:lost_update] },
         group.count { |x| x[:progress] == "deadlock" }]
      end
      raise "unexpected outcomes #{counts}" unless counts == EXPECTED
      { columns: %w[schedules race lost_update deadlock], counts: counts, traces: traces }
    end

    def self.run
      Dir.mktmpdir("schedule100") do |dir|
        runner = SDK::ProcessRunner.new(stdout_path: File.join(dir, "out"), stderr_path: File.join(dir, "err"))
        commands = []
        command = lambda do |*argv|
          r = runner.run(argv, cwd: ROOT, timeout_ms: 90_000)
          unless r.spawned? && !r.timed_out? && r.exit_code == 0 && !r.stdout_truncated && !r.stderr_truncated
            raise "schedule oracle failed: #{r.spawn_error} #{r.stderr[0,200]} #{r.stdout[0,300]}"
          end
          commands << { argv: argv, exit: r.exit_code, stdout_sha256: Digest::SHA256.hexdigest(r.stdout),
                        stderr_sha256: Digest::SHA256.hexdigest(r.stderr) }
          r.stdout
        end
        commit = command.call("git", "rev-parse", "HEAD").strip
        lean = command.call("lake", "env", "lean", "--version").strip
        command.call("lake", "build", "ML50.Concurrency")
        lines = command.call("lake", "env", "lean", "--run", "tools/ml50_concurrency.lean").lines(chomp: true)
        axioms, statements = LeanAudit.consume(lines, THEOREMS, namespace: "ML50.Concurrency")
        records = lines.map { |line| JSON.parse(line) }
        audit(records).merge(
          commit: commit, criteria: %w[100.C1 100.C2 100.C3 100.C4], ruby: RUBY_DESCRIPTION, lean: lean,
          commands: commands, profiles: ConcurrentReplay::PROFILES, threads: 2, increments_per_worker: 1,
          bounds: { plain: 4, splitSC: 4, fetchAddSC: 2, ordered: 12, inverted: 12 },
          scheduler: "exhaustive enabled transitions, no stuttering or fairness assumption",
          safety: "unordered conflicting plain accesses and incorrect completed counter",
          progress: "maximal finite traces only, no unbounded starvation claim",
          snapshot: %w[remaining0 remaining1 counter local0 local1 lock0 lock1 race deadlock],
          inputs_sha256: Digest::SHA256.hexdigest(JSON.generate(records)), axioms: axioms, statements: statements,
          files: FILES.to_h { |f| [f, Digest::SHA256.file(File.join(ROOT, f)).hexdigest] },
          trusted: %w[Lean.kernel Lean.runtime Ruby Thread Queue Mutex],
          excluded: %w[weak_memory compiler_reordering native_data_race arbitrary_programs OS_fairness infinite_traces])
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  if ARGV.empty?
    puts JSON.pretty_generate(ML50::ScheduleAudit.run)
  elsif ARGV.size == 2 && ARGV.first == "--replay"
    saved = JSON.parse(File.read(ARGV.last))
    records = saved.fetch("traces").map do |trace|
      ["ML50.Concurrency.Mode.#{trace.fetch('profile')}", trace.fetch("schedule"), trace.fetch("states")]
    end
    actual = JSON.parse(JSON.generate(ML50::ScheduleAudit.audit(records)))
    actual.each { |k, v| raise "changed #{k}" unless saved.fetch(k).eql?(v) }
    puts JSON.generate(actual.fetch("counts"))
  else
    abort "usage: ruby tools/ml50_concurrency.rb [--replay report.json]"
  end
end
