# frozen_string_literal: true

require "digest"
require "json"
require "tmpdir"
require_relative "../lib/ml50/lean_audit"
require_relative "../lib/ml50/sdk/process_runner"

module ML50
  class FunctionalReplay
    ROOT = File.expand_path("..", __dir__)
    FIX = "test/fixtures/ml50/functional"
    THEOREMS = %w[loop_exhausts eager_demands lazy_ignores lexical_eager lexical_lazy insert_membership answers_membership order_observable same_answers repeated_solution reject_open].freeze
    MODES = %w[strict name need].freeze
    TICKS = { "higher_ignore" => [1, 0, 0], "higher_unused" => [1, 0, 0], "higher_twice" => [1, 2, 1] }.freeze
    LABELS = (5.times.flat_map { |x| 5.times.map { |y| "capture_#{x}_#{y}" } } +
              %w[unused_loop unused_fail forced higher_ignore higher_twice higher_unused]).freeze

    def self.check_paths(expected, actual)
      raise "missing query" unless actual.size == 2187 && expected.size == actual.size
      counts = Hash.new(0)
      witnesses = {}
      seen = {}
      actual.each_with_index do |row, i|
        facts, x, trace, answers = row
        raise "duplicate query" if seen[[facts, x]]
        seen[[facts, x]] = true
        ref = expected.fetch(i)
        raise "wrong query" unless [facts, x] == ref.take(2) && row.size == 4
        raise "answer set mismatch" unless answers.eql?(ref.last) && answers.eql?(trace.uniq.sort)
        raise "search order mismatch" unless trace.eql?(ref[2])
        counts["empty"] += 1 if trace.empty?
        counts["duplicates"] += 1 if trace.size > answers.size
        counts["order"] += 1 if trace != trace.sort
        witnesses["duplicates"] ||= row if trace.size > answers.size
        witnesses["order"] ||= row if trace != trace.sort
      end
      raise "incomplete Prolog coverage" unless counts.size == 3
      { queries: actual.size, counts: counts, examples: witnesses }
    end

    def self.check_js(expected, actual)
      raise "invalid domain" unless expected.map { |row| row.take(2) } == LABELS.product(MODES)
      raise "wrong JS length" unless expected.size == actual.size
      expected.each_with_index do |row, i|
        raise "JS divergence #{row} vs #{actual[i]}" unless row.eql?(actual[i])
      end
      true
    end

    def swipl
      return [ENV.fetch("SWIPL", "swipl")] unless ENV.key?("ML50_WSL_SWI")
      ["wsl.exe", "-e", "sh", "-c",
       'base=$1; shift; export LD_LIBRARY_PATH=$base/lib/x86_64-linux-gnu; exec "$base/lib/swi-prolog/bin/x86_64-linux/swipl" --home="$base/lib/swi-prolog" "$@"',
       "swipl", ENV.fetch("ML50_WSL_SWI")]
    end

    def command(*argv)
      r = @runner.run(argv, cwd: ROOT, timeout_ms: 90_000)
      unless r.spawned? && !r.timed_out? && r.exit_code == 0 && !r.stdout_truncated && !r.stderr_truncated
        raise "unexpected result #{argv}: #{r.spawn_error} #{r.stderr[0,400]} #{r.stdout[0,300]}"
      end
      log = argv.map { |s| s == ENV["ML50_WSL_SWI"] ? "$ML50_WSL_SWI" : s.gsub(@dir, "$TMP") }
      @commands << { argv: log, exit: r.exit_code, stdout_sha256: Digest::SHA256.hexdigest(r.stdout),
                     stderr_sha256: Digest::SHA256.hexdigest(r.stderr) }
      r.stdout
    end

    def run
      Dir.mktmpdir("functional102") do |dir|
        @dir = dir
        @commands = []
        @runner = SDK::ProcessRunner.new(stdout_path: File.join(dir, "out"), stderr_path: File.join(dir, "err"))
        commit = command("git", "rev-parse", "HEAD").strip
        versions = { lean: command("lake", "env", "lean", "--version").strip, node: command("node", "-v").strip,
                     prolog: command(*swipl, "-q", "-f", "none", "-g", "current_prolog_flag(version_data,V),writeln(V)", "-t", "halt").strip, ruby: RUBY_DESCRIPTION }
        command("lake", "build", "ML50.Functional")
        lines = command("lake", "env", "lean", "--run", "tools/ml50_functional.lean").lines(chomp: true)
        axioms, statements = LeanAudit.consume(lines, THEOREMS, namespace: "ML50.Functional")
        expected = []
        source = File.read(File.join(ROOT, FIX, "harness.js"))
        lines.shift(LABELS.size * MODES.size).each do |line|
          label, mode, value, code = line.split("\t", 4)
          expected << [label, mode, value, TICKS.fetch(label, [0, 0, 0]).fetch(MODES.index(mode))]
          source << "\nprobe(#{JSON.generate(label)},#{JSON.generate(mode)},()=>#{code});"
        end
        path = File.join(dir, "generated.js")
        File.binwrite(path, source)
        actual = command("node", path).lines.map { |line| JSON.parse(line) }
        self.class.check_js(expected, actual)
        paths = command(*swipl, "-q", "-f", "none", "-s", "#{FIX}/paths.pl", "-g", "main", "-t", "halt")
        logic = self.class.check_paths(lines.map { |s| JSON.parse(s) }, paths.lines.map { |s| JSON.parse(s) })
        files = %W[formal/ML50/Functional.lean tools/ml50_functional.lean tools/ml50_functional.rb
                   #{FIX}/paths.pl #{FIX}/harness.js lib/ml50/lean_audit.rb lib/ml50/sdk/process_runner.rb
                   test/ml50_functional_test.rb lean-toolchain .github/workflows/ml50-profiles.yml]
        { commit: commit, criteria: %w[102.C1 102.C2 102.C3], commands: @commands, versions: versions,
          enumeration: "all triples of ordered edges on three nodes and each start node; fixed functional suite",
          generated_sha256: Digest::SHA256.hexdigest(source), js: actual, logic: logic, fuel: 64,
          axioms: axioms, statements: statements, trusted: %w[Lean.kernel Lean.runtime Node SWI-Prolog Ruby],
          files: files.to_h { |f| [f, Digest::SHA256.file(File.join(ROOT, f)).hexdigest] },
          assumptions: %w[closed_terms safe_naturals pure_results explicit_tick_instrumentation symbolic_loop_marker],
          excluded: %w[general_termination recursive_Prolog arbitrary_unification cut effects universal_codegen_proof] }
      end
    end
  end
end

puts JSON.pretty_generate(ML50::FunctionalReplay.new.run) if $PROGRAM_NAME == __FILE__
