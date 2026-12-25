# frozen_string_literal: true

require "digest"
require "json"
require "tmpdir"
require_relative "../lib/ml50/lean_audit"
require_relative "../lib/ml50/sdk/process_runner"

module ML50
  class MemoryReplay
    ROOT = File.expand_path("..", __dir__)
    FIX = "test/fixtures/ml50/memory"
    THEOREMS = %w[failed_read failed_write uninitialized_read freed_alias fresh_id other_block shared_no_write free_invalidates outside
                  alias_read_after_write].freeze
    CASES = {
      c: %w[uninitialized_read negative_offset past_end_write interior_free wrong_model alias_read
            untouched_cell double_free stale_read stale_write fresh_read invalid_id zero_size],
      rust: %w[shared_write borrowed_free surviving_reader exclusive_conflict owner_write double_release
               exclusive_owner_read shared_conflict borrowed_handle_free unique_read stale_read owner_read freed]
    }.freeze
    EXPECT = %w[uninitialized bounds bounds nonBase wrongModel 37 uninitialized freed freed freed 91 invalid bounds
                conflict conflict 11 conflict conflict expired conflict conflict conflict 42 expired 42 freed].map do |x|
      x.match?(/\A\d+\z/) ? x : "ML50.Memory.Fault.#{x}"
    end.freeze

    def self.check(lines)
      labels = CASES.flat_map { |model, names| names.map { |name| "#{model}.#{name}" } }
      raise "memory fixture count" unless lines.size == labels.size && labels.size == EXPECT.size
      labels.each_with_index.to_h do |label, i|
        raise "#{label} expected #{EXPECT[i]}, got #{lines[i]}" unless lines[i] == EXPECT[i]
        [label, lines[i]]
      end
    end

    def command(*argv, reject: false)
      r = @runner.run(argv, timeout_ms: 90_000, cwd: ROOT)
      expected = reject ? (r.exit_code == 1 && r.stderr.include?("error[E0502]")) : r.exit_code == 0
      unless expected && r.spawned? && !r.timed_out? && !r.stdout_truncated && !r.stderr_truncated
        raise "unexpected result #{argv}: #{r.spawn_error} #{r.stderr[0,400]} #{r.stdout[0,300]}"
      end
      @commands << { argv: argv.map { |s| s.gsub(@dir, "$TMP") }, exit: r.exit_code,
                     stdout_sha256: Digest::SHA256.hexdigest(r.stdout),
                     stderr_sha256: Digest::SHA256.hexdigest(r.stderr) }
      r.stdout
    end

    def run
      Dir.mktmpdir("memory99") do |dir|
        @dir = dir
        @commands = []
        @runner = SDK::ProcessRunner.new(stdout_path: File.join(dir, "out"), stderr_path: File.join(dir, "err"))
        revision = command("git", "rev-parse", "HEAD").strip
        versions = %w[gcc g++ rustc].to_h { |cc| [cc, command(cc, "--version").lines.first.strip] }
        versions["lean"] = command("lake", "env", "lean", "--version").strip
        command("lake", "build", "ML50.Memory")
        lines = command("lake", "env", "lean", "--run", "tools/ml50_memory.lean").lines(chomp: true)
        axioms, statements = LeanAudit.consume(lines, THEOREMS, namespace: "ML50.Memory")
        results = self.class.check(lines)
        native = {}
        { "gcc" => %W[-std=c17 #{FIX}/alias.c], "g++" => %W[-x c++ -std=c++17 #{FIX}/alias.c],
          "rustc" => %W[--edition=2021 #{FIX}/borrow.rs] }.each do |cc, flags|
          exe = File.join(dir, "#{cc}.exe")
          command(cc, *flags, "-o", exe)
          labels = cc == "rustc" ? %w[rust.surviving_reader rust.unique_read rust.owner_read] : %w[c.alias_read c.fresh_read]
          values = command(exe).lines(chomp: true)
          raise "#{cc} diverged" unless values == results.fetch_values(*labels)
          native[cc] = { values: labels.zip(values).to_h, sha256: Digest::SHA256.file(exe).hexdigest }
        end
        command("rustc", "--edition=2021", "--cfg", "conflict", "#{FIX}/borrow.rs",
                "-o", File.join(dir, "conflict.exe"), reject: true)
        files = %W[formal/ML50/Memory.lean tools/ml50_memory.lean tools/ml50_memory.rb #{FIX}/alias.c
                   #{FIX}/borrow.rs test/ml50_memory_test.rb lean-toolchain lib/ml50/lean_audit.rb
                   lib/ml50/sdk/process_runner.rb .github/workflows/ml50-profiles.yml]
        { commit: revision, criteria: %w[99.C1 99.C2 99.C3 99.C4], ruby: RUBY_DESCRIPTION,
          versions: versions, commands: @commands, axioms: axioms, statements: statements,
          enumeration: "fixed operation traces", fixtures: results, native: native, rejected: "E0502",
          files: files.to_h { |f| [f, Digest::SHA256.file(File.join(ROOT, f)).hexdigest] },
          assumptions: { c: %w[typed_integer_arrays fresh_provenance base_free raw_aliases],
                         cpp: %w[new_array delete_array trivial_int],
                         rust: %w[one_owner whole_block_loans explicit_release unforgeable_handles] },
          trusted: %w[Lean.kernel Lean.runtime Ruby gcc g++ rustc],
          excluded: %w[executing_C_UB pointer_casts concurrency allocation_failure reborrowing
                       moves byte_layout lifetime_inference compiler_correctness] }
      end
    end
  end
end

puts JSON.pretty_generate(ML50::MemoryReplay.new.run) if $PROGRAM_NAME == __FILE__
