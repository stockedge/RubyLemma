# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"

class Rf33SampleCliTest < Minitest::Test
  CLI = ENV.fetch("RF33_TEST_CLI", File.expand_path("../bin/rubylemma", __dir__))

  def invoke(dir, *args, env: {})
    Open3.capture3(env, RbConfig.ruby, CLI, "replay-request-sample", *args, chdir: dir)
  end

  def test_disposable_sample_contains_top_level_relative_requires
    require "prism"
    require_relative "../lib/rails_formal/request_sample"
    root = RailsFormal::RequestSample::ROOT
    files = RailsFormal::RequestSample::FILES
    missing = []
    files.grep(/\.rb\z/).each do |file|
      path = File.join(root, file)
      source = Prism.parse_file(path)
      assert source.success?, file
      source.value.statements.body.each do |node|
        next unless node.is_a?(Prism::CallNode) && %i[require require_relative].include?(node.name)

        argument = node.arguments&.arguments&.first
        next unless argument.is_a?(Prism::StringNode)
        next unless argument.unescaped.start_with?("rails_formal/") || node.name == :require_relative

        target = argument.unescaped.delete_suffix(".rb") + ".rb"
        relative = if node.name == :require_relative
                     File.expand_path(target, File.dirname(path)).delete_prefix("#{root}/")
                   else
                     "lib/#{target}"
                   end
        missing << [file, relative] unless files.include?(relative)
      end
    end
    assert_empty missing
  end

  def test_requires_opt_in_and_new_directory
    Dir.mktmpdir do |dir|
      _, err, status = invoke(dir, "sample")
      assert_equal 2, status.exitstatus
      assert_includes err, "--allow-execution"
      refute File.exist?(File.join(dir, "sample"))
      _, _, status = invoke(dir, "--allow-execution", ".")
      assert_equal 2, status.exitstatus
      assert_empty Dir.children(dir)
    end
  end

  def test_missing_quint_does_not_publish_a_success
    Dir.mktmpdir do |dir|
      out, err, status = invoke(dir, "--allow-execution", "missing",
                                env: { "QUINT_BIN" => File.join(dir, "missing-quint") })
      assert_equal 2, status.exitstatus
      assert_empty out
      assert_includes err, "request sample incomplete"
      refute File.exist?(File.join(dir, "missing", "report.json"))
    end
  end

  def check_exported_proof(output, report, evidence)
    sources = report.fetch("proof_sources")
    imports = %w[Examples/Authorization Examples/PaidLeave Rails/RequestCreation]
    contract = "test/rf33_request_contract.lean"
    expected = imports.map { |name| "#{name}.lean" } + [contract, "lean-toolchain"]
    assert_equal expected.sort, sources.keys.sort
    assert_equal evidence.dig("theorem", "statement_sha256"), sources.fetch(contract)
    proof = File.join(output, "proof")
    sources.each do |name, sha|
      assert_equal sha, Digest::SHA256.file(File.join(proof, name)).hexdigest
    end
    env = { "LEAN_PATH" => proof, "LEAN_SRC_PATH" => nil }
    imports.each do |name|
      out, status = Open3.capture2e(env, "lean", "-o", "#{name}.olean", "#{name}.lean", chdir: proof)
      assert status.success?, out
    end
    out, status = Open3.capture2e(env, "lean", contract, chdir: proof)
    assert status.success?, out
    refute_includes out, "sorry"
    assert_equal evidence.dig("theorem", "stdout_sha256"), Digest::SHA256.hexdigest(out)

    # Change the claimed outcome, keeping the original proof term.
    original = File.binread(File.join(proof, contract))
    changed = original.sub(" = .conflict :=", " = .replayed :=")
    refute_equal original, changed
    File.binwrite(File.join(proof, "Changed.lean"), changed)
    out, status = Open3.capture2e(env, "lean", "Changed.lean", chdir: proof)
    refute status.success?, out
    assert_match(/type mismatch/i, out)
    assert_includes out, "payload_conflict_preserves_existing_rows"
  end

  def check_request_inputs(traces)
    require_relative "../lib/rails_formal/request_trials"
    verifier = RailsFormal::RequestTrials
    assert verifier.verify!(traces)
    assert_equal ["h", 1], traces.first.first.fetch_values("key", "days")
    [
      ->(rows) { rows[1] = rows[0] },
      ->(rows) { rows.reverse! },
      ->(rows) { rows[0].each { |r| r["stored_key"] = r["key"] = "other" } },
      ->(rows) { rows[0][0]["days"] = 1.0 },
      ->(rows) { rows[0][0]["audits"] = 0 },
      ->(rows) { rows[0][0]["used"] = 1 }
    ].each do |change|
      copy = JSON.parse(JSON.generate(traces))
      change.call(copy)
      error = assert_raises(ArgumentError) { verifier.verify!(copy) }
      assert_match(/seed 33 request mismatch at trial/, error.message)
    end
    assert_raises(JSON::ParserError) { verifier.parse('[{"used":1,"used":0}]') }
  end

  def test_packaged_sample_runs_from_outside_checkout
    Dir.mktmpdir do |dir|
      foreign = File.join(dir, "unrelated.git")
      out, err, status = invoke(dir, "--allow-execution", "sample run", env: { "GIT_DIR" => foreign })
      assert status.success?, err
      refute File.exist?(foreign)
      assert_equal ["sample run"], Dir.children(dir)
      path = File.join(dir, "sample run", "report.json")
      assert_equal path, out.strip
      report = JSON.parse(File.binread(path))
      assert_equal "disposable_packaged_sample", report.fetch("revision_scope")
      assert_equal 0, report.dig("ci", "strict_exit_code")
      evidence = report.fetch("properties").fetch(0).fetch("method_evidence")
      assert_includes report.dig("properties", 0, "required_methods"), "contract_test"
      assert_equal 15, evidence.dig("contract_test", "cases_executed")
      assert_equal ["passed"], evidence.dig("contract_test", "examples").map { |row| row.fetch("status") }.uniq
      assert_equal "POST /leave/requests", evidence.dig("contract_test", "input_scope", "adapter")
      assert_equal 32, evidence.dig("pbt", "accepted")
      assert_equal 160, evidence.dig("differential", "cases_executed")
      assert_equal 0, evidence.dig("differential", "disagreements")
      assert_equal 160, evidence.dig("model_check", "states_explored")
      assert evidence.dig("theorem", "lean_verified")
      assert_equal [report.fetch("sample_commit")], evidence.values.map { |e| e.fetch("commit") }.uniq
      check_exported_proof(File.dirname(path), report, evidence)
      files = report.fetch("sample_artifacts")
      assert_equal %w[conflict.qnt conflict_inputs.json conflict_replay.json key_contract.json observations.json], files.keys.sort
      files.each do |name, sha|
        assert_equal sha, Digest::SHA256.file(File.join(dir, "sample run", name)).hexdigest
      end
      assert_equal evidence.dig("contract_test", "report_sha256"), files.fetch("key_contract.json")
      contract = JSON.parse(File.binread(File.join(dir, "sample run", "key_contract.json")))
      assert_equal evidence.dig("contract_test", "examples"),
                   contract.fetch("examples").map { |e| e.slice("id", "description", "status") }
      calls = evidence.dig("contract_test", "calls")
      assert_equal 49, calls.size
      assert_equal [400], calls.select { |c| c.dig("fields", "idempotency_key") == false }.map { |c| c.fetch("status") }
      assert_equal [201, 200], calls.select { |c| c.dig("fields", "idempotency_key") == "false" }.map { |c| c.fetch("status") }
      assert_equal evidence.dig("differential", "observations_sha256"), files.fetch("observations.json")
      observations = JSON.parse(File.binread(File.join(dir, "sample run", "observations.json")))
      failures = JSON.parse(File.binread(File.join(dir, "sample run", "conflict_replay.json")))
      check_request_inputs(observations.fetch("traces"))
      rows = observations.fetch("traces").flatten
      conflicts = rows.each_index.select { |i| rows[i].fetch("status") == 409 }
      assert_equal 64, conflicts.size
      assert_equal conflicts, failures.fetch("conflict_indices")
      assert_equal 160, failures.fetch("mutant_states").size
      changed = failures.fetch("mutant_states").each_index.select do |i|
        failures.fetch("mutant_states")[i] != observations.fetch("quint")[i]
      end
      assert_equal conflicts, changed
      first = failures.fetch("start_index")
      assert_equal 0, first % 5
      inputs = JSON.parse(File.binread(File.join(dir, "sample run", "conflict_inputs.json")))
      assert_equal rows.slice(first, 2).map { |row| row.slice("key", "days") }, inputs
      assert_equal 1, inputs.map { |row| row.fetch("key") }.uniq.size
      assert_equal 2, inputs.map { |row| row.fetch("days") }.uniq.size
      assert_equal [201, 409], rows.slice(first, 2).map { |r| r.fetch("status") }
      assert_equal [201, 200], failures.fetch("prefix_states").map { |r| r.fetch(1) }
      assert_equal failures.fetch("mutant_states").slice(first, 2), failures.fetch("prefix_states")
      assert_equal files.fetch("conflict.qnt"), failures.fetch("model_sha256")
      assert_equal false, failures.fetch("close_allowed")
      require_relative "../lib/rails_formal/request_sample"
      advice = report.fetch("conflict_review")
      assert_equal "pending", advice.fetch("decision")
      assert_equal "reject_changed_days", advice.fetch("recommendation")
      assert_equal inputs, advice.fetch("inputs")
      assert_equal [201, 409], advice.fetch("rails_and_quint")
      assert_equal [201, 200], advice.fetch("hypothetical_quint")
      assert_equal [*inputs.first.fetch_values("key", "days"), 200],
                   advice.fetch("unchanged_retry").fetch_values("key", "days", "status")
      sample = RailsFormal::RequestSample
      advice.fetch("sources").each do |name, hash|
        assert_equal Digest::SHA256.file(File.join(sample::ROOT, name)).hexdigest, hash
      end
      review = -> { sample.conflict_review(report, File.dirname(path), sample::ROOT) }
      assert_equal advice, review.call
      failures.fetch("prefix_states").last[1] = 409
      replay_path = File.join(File.dirname(path), "conflict_replay.json")
      File.binwrite(replay_path, JSON.generate(failures))
      files["conflict_replay.json"] = Digest::SHA256.file(replay_path).hexdigest
      assert_equal "withhold", review.call.fetch("recommendation")
      failures.fetch("prefix_states").last[1] = 200
      File.delete(replay_path)
      assert_equal "withhold", review.call.fetch("recommendation")
      quint = ENV.fetch("QUINT_BIN", "quint")
      out, err, code = Open3.capture3(quint, "run", "conflict.qnt", "--main=request_retries",
                                     "--backend=typescript", "--seed=33", "--max-samples=1", "--max-steps=2",
                                     "--out-itf", "prefix-{seq}.itf.json", chdir: File.dirname(path))
      assert code.success?, "#{out} #{err}"
      traces = Dir.glob(File.join(File.dirname(path), "prefix-*.itf.json"))
      assert_equal 1, traces.size
      states = JSON.parse(File.binread(traces.first)).fetch("states").drop(1)
      assert_equal failures.fetch("prefix_states"), states.map { |state|
        [state.fetch("stored_key"), *%w[status stored_days audits used].map { |k| Integer(state.fetch(k).fetch("#bigint")) }]
      }
    end
  end
end
