# frozen_string_literal: true

require "digest"
require "json"
require "tmpdir"
require_relative "../lib/ml50/adapters"
require_relative "../lib/ml50/lean_audit"
require_relative "../lib/ml50/sdk/process_runner"

module ML50
  class NumericReplay
    ROOT = File.expand_path("..", __dir__)
    THEOREMS = %w[reject_real exact_bits ulp_bound exact_cents half_cent_bound even_tie normalized_bound offset_bound zero_axis].freeze
    COUNTS = { "fp" => 11, "cmp" => 81, "decimal" => 4001, "broadcast" => 7225, "index" => 1057, "rank" => 1 }.freeze
    MUTATIONS = {
      "fp negative_zero -zero" => "fp negative_zero +zero",
      "fp invalid nan" => "fp invalid +inf",
      "fp overflow +inf" => "fp overflow 0",
      "cmp 0 0 true false false" => "cmp 0 0 true false true",
      "cmp 4607182418800017408 4607182418800017410 false false false" =>
        "cmp 4607182418800017408 4607182418800017410 false true false",
      "decimal -5 0 true" => "decimal -5 -1 true",
      "broadcast ([0, 3], [1, 3]) [0, 3]" => "broadcast ([0, 3], [1, 3]) [1, 3]",
      "broadcast ([2], [3]) error" => "broadcast ([2], [3]) [3]",
      "index ([2], [2]) error" => "index ([2], [2]) 2"
    }.freeze

    class Mismatch < StandardError; end

    def self.compare(expected, actual)
      raise Mismatch, "wrong record count" unless expected.size == COUNTS.values.sum && actual.size == expected.size
      expected.each_with_index do |line, i|
        raise Mismatch, "record #{i}: #{line} vs #{actual[i]}" unless actual[i] == line
      end
      raise Mismatch, "coverage" unless expected.uniq.size == expected.size &&
                                        expected.map { |s| s.partition(" ").first }.tally == COUNTS
      true
    end

    def self.mutate(expected, actual)
      MUTATIONS.map do |line, mutant|
        index = actual.index(line) or raise "missing mutation target #{line}"
        changed = actual.dup
        changed[index] = mutant
        begin
          compare(expected, changed)
        rescue Mismatch => e
          next e.message
        end
        raise "undetected #{mutant}"
      end
    end

    def self.run
      Dir.mktmpdir("numeric101") do |dir|
        py = ENV.fetch("ML50_NUMERIC_PYTHON", Adapters::PYTHON_BIN)
        runner = SDK::ProcessRunner.new(stdout_path: File.join(dir, "out"), stderr_path: File.join(dir, "err"))
        commands = []
        command = lambda do |*argv|
          r = runner.run(argv, cwd: ROOT, timeout_ms: 90_000)
          unless r.spawned? && !r.timed_out? && r.exit_code == 0 && !r.stdout_truncated && !r.stderr_truncated
            raise "numeric oracle failed: #{r.spawn_error} #{r.stderr[0,300]} #{r.stdout[0,300]}"
          end
          commands << { argv: argv.map { |a| a == py ? "$ML50_NUMERIC_PYTHON" : a }, exit: r.exit_code,
                        stdout_sha256: Digest::SHA256.hexdigest(r.stdout), stderr_sha256: Digest::SHA256.hexdigest(r.stderr) }
          r.stdout
        end
        commit = command.call("git", "rev-parse", "HEAD").strip
        lean = command.call("lake", "env", "lean", "--version").strip
        python = command.call(py, "-I", "-c", "import sys,numpy,decimal;print(sys.version,numpy.__version__,decimal.__libmpdec_version__)").strip
        raise "unexpected numpy" unless python.split[-2] == "2.5.1"
        command.call("lake", "build", "ML50.Numeric")
        lines = command.call("lake", "env", "lean", "--run", "tools/ml50_numeric.lean").lines(chomp: true)
        axioms, statements = LeanAudit.consume(lines, THEOREMS, namespace: "ML50.Numeric")
        reference = command.call(py, "-I", "tools/ml50_numeric.py").lines(chomp: true)
        compare(reference, lines)
        files = %w[formal/ML50/Numeric.lean tools/ml50_numeric.lean tools/ml50_numeric.py tools/ml50_numeric.rb
                   tools/numeric/requirements.txt lib/ml50/lean_audit.rb lib/ml50/sdk/process_runner.rb
                   test/ml50_numeric_test.rb lean-toolchain .github/workflows/ml50-profiles.yml]
        { commit: commit, criteria: %w[101.C1 101.C2 101.C3 101.C4], commands: commands, lean: lean,
          python_numpy_libmpdec: python, ruby: RUBY_DESCRIPTION, counts: COUNTS, fp: lines.grep(/^fp /),
          mutations: mutate(reference, lines), enumeration: "deterministic exhaustive within listed domains",
          inputs: { thousandths: [-2000, 2000], dimensions: [0, 1, 2, 3], broadcast_rank: [0, 3],
                    index_rank: [0, 2], indices: [-4, 3], comparison_bits: lines.grep(/^cmp /).map { |s| s.split[1] }.uniq },
          files: files.to_h { |f| [f, Digest::SHA256.file(File.join(ROOT, f)).hexdigest] },
          records_sha256: Digest::SHA256.hexdigest(lines.join("\n")), axioms: axioms, statements: statements,
          trusted: %w[Lean.kernel Lean.Float.runtime Python Decimal NumPy Ruby],
          excluded: %w[arbitrary_IEEE_operations NaN_payload_propagation arbitrary_Decimal_context
                       mutable_broadcast_views partial_slices unconditional_real_conversion] }
      end
    end
  end
end

puts JSON.pretty_generate(ML50::NumericReplay.run) if $PROGRAM_NAME == __FILE__
