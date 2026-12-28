# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "json"
require "open3"
require "tmpdir"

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

  def run_suite(name, env, path)
    out, err, status = Open3.capture3({ env => path }, RbConfig.ruby, "test/rf36_#{name}_test.rb",
                                     "--seed", "36", chdir: ROOT)
    assert status.success?, "#{out}\n#{err}"
    assert_match(/^[1-9]\d* runs, [1-9]\d* assertions, 0 failures, 0 errors, 0 skips$/, out)
    JSON.parse(File.binread(path))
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
      shared = run_suite("shared_error", "RF36_SHARED_REPORT", shared_path)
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
      assert_equal [[], ["manager_same_tenant_exact_balance"], ["other_tenant_manager_denied"]], witnesses

      trace = run_suite("quint_policy", "RF36_OBSERVATIONS", trace_path)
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

      # Mutate the independent implementation too. The fixed controls must catch it.
      mutant = File.join(dir, "mutant.rs")
      source = File.read(SOURCE)
      assert_equal 1, source.scan("spent > budget").size
      File.write(mutant, source.sub("spent > budget", "spent >= budget"))
      assert_equal binary_sha, Digest::SHA256.file(binary).hexdigest
      mutant_dir = File.join(dir, "changed")
      Dir.mkdir(mutant_dir)
      mutated_binary = build(mutant_dir, mutant)
      changed = reference(mutated_binary, calls)
      differences = controls.keys.each_index.select { |i| changed[:decisions][i] != fixed[:decisions][i] }
      assert_equal ["manager_same_tenant_exact_balance"], differences.map { |i| controls.keys[i] }
      return unless (output = ENV["RF36_NATIVE_REPORT"])

      version, err, status = Open3.capture3(COMPILER, "-Vv")
      assert status.success?, err
      report = {
        compiler: version, flags: %w[--edition=2021 -Dwarnings], normative_approved: false,
        source_sha256: Digest::SHA256.file(SOURCE).hexdigest, binary_sha256: binary_sha,
        fixed: fixed, sampled: sampled, shared_error_witnesses: witnesses,
        mutant: changed.merge(source_sha256: Digest::SHA256.file(mutant).hexdigest,
                              binary_sha256: Digest::SHA256.file(mutated_binary).hexdigest,
                              differences: differences.map { |i| controls.keys[i] }),
        shared: shared, trace: trace
      }
      File.open(output, "wbx") { |file| file.write(JSON.generate(report)) }
    end
  end
end
