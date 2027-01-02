# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "json"
require "open3"
require "tmpdir"
require_relative "../tools/rails_formal"

class Rf36NativeTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  SOURCE = File.join(__dir__, "fixtures/rf36/reference.rs")
  FIELDS = %w[role actor_tenant request_tenant actor_id requester_id total used requested].freeze
  COMPILER = ENV.fetch("RUSTC", "rustc")

  def build(dir, source)
    binary = File.join(dir, Gem.win_platform? ? "reference.exe" : "reference")
    _, err, status = Open3.capture3(COMPILER, "--edition=2021", "-Dwarnings", source, "-o", binary)
    assert status.success?, err
    binary
  end

  def test_reference_rejects_empty_malformed_and_out_of_range_input
    Dir.mktmpdir do |dir|
      binary = build(dir, SOURCE)
      ["", "only one field", "manager\ta\ta\t2\t1\t9223372036854775808\t0\t1"].each do |input|
        out, _, status = Open3.capture3(binary, stdin_data: input)
        refute status.success?
        assert_empty out
      end
    end
  end

  def reference(binary, calls)
    input = calls.map do |call|
      values = call.fetch_values(*FIELDS)
      raise "unsupported label" unless values.take(3).all? { |s| s.match?(/\A[a-zA-Z0-9_-]+\z/) }

      (values.take(3) + values.drop(3).map { |v| JSON.generate(v) }).join("\t")
    end.join("\n")
    out, err, status = Open3.capture3(binary, stdin_data: input, binmode: true)
    assert status.success?, err
    results = out.lines(chomp: true)
    assert_equal calls.size, results.size
    assert_empty results.uniq - %w[allow deny invalid]
    { input_sha256: Digest::SHA256.hexdigest(input), stdout_sha256: Digest::SHA256.hexdigest(out),
      exit: status.exitstatus, decisions: results }
  end

  def test_reference_exposes_shared_errors_and_matches_live_generated_calls
    Dir.mktmpdir do |dir|
      binary = build(dir, SOURCE)
      binary_sha = Digest::SHA256.file(binary).hexdigest
      shared_path = File.join(dir, "shared.json")
      trace_path = File.join(dir, "trace.json")
      specs = [["shared_error", "RF36_SHARED_REPORT", shared_path, 1],
               ["quint_policy", "RF36_OBSERVATIONS", trace_path, 3]]
      workers = specs.map do |name, env, path, expected_runs|
        Thread.new do
          begin
            out, err, status = Open3.capture3({ env => path }, RbConfig.ruby,
                                              "test/rf36_#{name}_test.rb", "--seed", "36", chdir: ROOT)
            { name: name, expected_runs: expected_runs, path: path, out: out, err: err, status: status }
          rescue StandardError => e
            { name: name, expected_runs: expected_runs, path: path, out: "", err: "#{e.class}: #{e.message}",
              status: nil }
          end
        end
      end
      workers.each(&:join)
      child_results = workers.map(&:value)
      child_failures = []
      child_results.each do |child|
        begin
          assert child.fetch(:status)&.success?,
                 "#{child.fetch(:name)} subprocess failed\n#{child.fetch(:out)}\n#{child.fetch(:err)}"
        rescue Minitest::Assertion => e
          child_failures << e.message
        end
        counts = RailsFormalCLI.minitest_counts(child.fetch(:out))
        begin
          assert_equal child.fetch(:expected_runs), counts&.fetch("runs"), child.fetch(:out)
        rescue Minitest::Assertion => e
          child_failures << e.message
        end
        begin
          assert RailsFormalCLI.minitest_complete?(counts, child.fetch(:expected_runs)), child.fetch(:out)
        rescue Minitest::Assertion => e
          child_failures << e.message
        end
        begin
          assert File.file?(child.fetch(:path)), "missing #{child.fetch(:name)} report"
        rescue Minitest::Assertion => e
          child_failures << e.message
        end
      end
      flunk child_failures.join("\n") unless child_failures.empty?
      shared = JSON.parse(File.binread(shared_path))
      trace = JSON.parse(File.binread(trace_path))
      controls = shared.fetch("controls")
      assert_equal 13, controls.size
      calls = controls.values.map { |row| row.fetch("call") }
      fixed = reference(binary, calls)
      expected = { { "allowed" => true } => "allow", { "allowed" => false } => "deny",
                   { "error_class" => "ArgumentError" } => "invalid" }
      assert_equal controls.values.map { |row| expected.fetch(row.fetch("expected")) }, fixed[:decisions]
      witnesses = shared.fetch("runs").map do |run|
        responses = run.fetch("responses")
        controls.keys.each_with_index.filter_map do |id, index|
          id unless fixed[:decisions].fetch(index) == expected.fetch(responses.fetch(id).last)
        end
      end
      assert_equal [[], %w[manager_same_tenant_exact_balance], %w[other_tenant_manager_denied],
                    %w[member_same_tenant_denied unknown_role_denied], %w[self_approval_denied]], witnesses

      rows = trace.fetch("observations")
      assert_equal 36, trace.dig("pbt", "seed")
      assert_equal 4096, trace.dig("pbt", "attempted")
      assert_equal trace.dig("pbt", "tested"), rows.size
      assert_operator rows.size, :>=, 1800
      sampled = reference(binary, rows.map { |row| row.fetch("call") })
      rows.each_with_index do |row, index|
        decision = sampled[:decisions].fetch(index)
        assert_equal [index, decision, decision, decision == "allow", decision == "allow"],
                     row.fetch_values("index", "lean", "quint", "result", "rspec"), "row #{index}"
      end

      # Also give Rust the same faults as Rails, the policy IR and Z3.
      # Agreement across all four must still contradict a fixed control.
      source = File.read(SOURCE)
      faults = {
        %w[manager_same_tenant_exact_balance] => ["spent > budget", "spent >= budget"],
        %w[other_tenant_manager_denied] => [" || owner != tenant", " || (owner != tenant && false)"],
        %w[member_same_tenant_denied unknown_role_denied] => [' || role != "manager"', ""],
        %w[self_approval_denied] => ["actor_id == requester_id", "(actor_id == requester_id && false)"]
      }
      common_errors = faults.to_h do |ids, (before, after)|
        id = ids.first
        mutant_dir = File.join(dir, id)
        Dir.mkdir(mutant_dir)
        mutant = File.join(mutant_dir, "mutant.rs")
        assert_equal 1, source.scan(before).size
        intended_bytes = source.sub(before, after).b
        File.binwrite(mutant, intended_bytes)
        assert_equal intended_bytes, File.binread(mutant), "mutant source bytes for #{id}"
        mutated_binary = build(mutant_dir, mutant)
        assert_equal binary_sha, Digest::SHA256.file(binary).hexdigest
        changed = reference(mutated_binary, calls)
        assert_equal fixed[:input_sha256], changed[:input_sha256]
        matches = shared.fetch("runs").select { |run| run.fetch("differences") == ids }
        assert_equal 1, matches.size
        run = matches.first
        assert_equal controls.keys.map { |key| expected.fetch(run.fetch("responses").fetch(key).last) },
                     changed[:decisions]
        differences = controls.keys.each_with_index.filter_map do |key, index|
          key unless expected.fetch(controls.fetch(key).fetch("expected")) == changed[:decisions].fetch(index)
        end
        assert_equal ids, differences
        ids.each do |key|
          assert_equal run.fetch("ir").fetch(key), changed[:decisions].fetch(controls.keys.index(key)) == "allow", key
        end
        refute_equal binary_sha, Digest::SHA256.file(mutated_binary).hexdigest
        [id, changed.merge(source_sha256: Digest::SHA256.file(mutant).hexdigest,
                           binary_sha256: Digest::SHA256.file(mutated_binary).hexdigest,
                           differences: differences, ruby_sha256: run.fetch("ruby_sha256"),
                           policy_sha256: run.fetch("policy_sha256"))]
      end
      return unless (output = ENV["RF36_NATIVE_REPORT"])

      version, err, status = Open3.capture3(COMPILER, "-Vv")
      assert status.success?, err
      report = {
        compiler: version, flags: %w[--edition=2021 -Dwarnings], normative_approved: false,
        source_sha256: Digest::SHA256.file(SOURCE).hexdigest, binary_sha256: binary_sha,
        fixed: fixed, sampled: sampled, shared_error_witnesses: witnesses,
        mutant: common_errors.fetch("manager_same_tenant_exact_balance"),
        common_errors: common_errors,
        shared: shared, trace: trace
      }
      report[:run_id] = ENV.fetch("RF36_NATIVE_RUN_ID") if ENV.key?("RF36_NATIVE_RUN_ID")
      bytes = JSON.generate(report)
      File.open(output, "wbx") { |file| file.write(bytes) }
      puts "\nRF36_NATIVE_SHA256=#{Digest::SHA256.hexdigest(bytes)}"
    end
  end
end
