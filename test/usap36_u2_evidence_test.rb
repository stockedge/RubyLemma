# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require "fileutils"
require "rbconfig"
require "time"
require "timeout"
require_relative "../tools/usap36_u2_evidence"

class Usap36U2EvidenceTest < Minitest::Test
  S = RailsFormal::AssuranceSync
  TOOL = RailsFormal::Usap36U2Evidence
  SNAPSHOT = File.join(TOOL::ROOT, "rails_formal/assurance/github_issue_state.json")
  PACKET = TOOL::PACKET

  def setup
    @dir = Dir.mktmpdir("usap36-u2-")
    @snapshot_path = File.join(@dir, "snapshot.json")
    @snapshot = JSON.parse(File.binread(SNAPSHOT))
    @snapshot["captured_at"] = Time.now.utc.iso8601
    File.binwrite(@snapshot_path, JSON.generate(@snapshot))
  end

  def teardown
    FileUtils.remove_entry(@dir)
  end

  def record(number)
    @snapshot.fetch("issues").find { |item| item.fetch("number") == number }
  end

  def refresh_record_hash(number)
    item = record(number)
    item["body_sha256"] = S.body_sha256(item.fetch("body"))
    File.binwrite(@snapshot_path, JSON.generate(@snapshot))
  end

  def with_temporary_git_trust(root)
    trust = {
      "GIT_CONFIG_COUNT" => "1",
      "GIT_CONFIG_KEY_0" => "safe.directory",
      "GIT_CONFIG_VALUE_0" => File.expand_path(root).tr("\\", "/")
    }
    original = trust.to_h { |key, _| [key, ENV[key]] }
    trust.each { |key, value| ENV[key] = value }
    yield
  ensure
    original&.each { |key, value| value.nil? ? ENV.delete(key) : ENV[key] = value }
  end

  def assert_error(reason)
    error = assert_raises(ArgumentError) { yield }
    assert_match(reason, error.message)
  end

  def assert_owned_process_stopped(pid_file)
    assert File.file?(pid_file), "timed child did not start and record its PID"
    pid = Integer(File.read(pid_file))
    alive = owned_process_alive?(pid)
    refute alive, "timed child process #{pid} is still running"
  end

  def owned_process_alive?(pid)
    proc_stat = "/proc/#{pid}/stat"
    if File.file?(proc_stat)
      state = File.read(proc_stat).split(") ", 2).last.to_s.split.first
      return state != "Z"
    end

    Process.kill(0, pid)
    true
  rescue Errno::ESRCH
    false
  end

  def synthetic_native_report
    rows = JSON.parse(File.binread(File.join(TOOL::ROOT, "test/fixtures/rf36/independent_expectation.json")))
                .fetch("expectation").fetch("policy_cases")
    decisions = rows.values.map { |row| TOOL.expected_native_decision(row.fetch("expected")) }
    observations = Array.new(2213) do |index|
      allowed = index.even?
      decision = allowed ? "allow" : "deny"
      { "call" => { "role" => allowed ? "manager" : "member", "actor_tenant" => "tenant-a",
                    "request_tenant" => "tenant-a", "actor_id" => 1, "requester_id" => 2,
                    "total" => 10, "used" => 0, "requested" => 1 },
        "index" => index, "result" => allowed, "rspec" => allowed, "lean" => decision, "quint" => decision }
    end
    fixed_input_sha = TOOL.native_input_sha256(rows.values.map { |row| row.fetch("call") })
    fixed_stdout_sha = TOOL.native_stdout_sha256(decisions)
    generated_decisions = observations.map { |row| row.fetch("result") ? "allow" : "deny" }
    generated_input_sha = TOOL.native_input_sha256(observations.map { |row| row.fetch("call") })
    generated_stdout_sha = TOOL.native_stdout_sha256(generated_decisions)
    mutants = TOOL::NATIVE_MUTANT_WITNESSES.to_h do |name, differences|
      mutated_decisions = decisions.dup
      differences.each do |id|
        index = rows.keys.index(id)
        mutated_decisions[index] = mutated_decisions[index] == "allow" ? "deny" : "allow"
      end
      [name, { "source_sha256" => Digest::SHA256.hexdigest("#{name}-source"),
               "binary_sha256" => Digest::SHA256.hexdigest("#{name}-binary"),
               "input_sha256" => fixed_input_sha,
               "stdout_sha256" => TOOL.native_stdout_sha256(mutated_decisions),
               "decisions" => mutated_decisions, "differences" => differences, "exit" => 0 }]
    end
    { "normative_approved" => false, "compiler" => "rustc test version",
      "source_sha256" => Digest::SHA256.file(File.join(TOOL::ROOT, "test/fixtures/rf36/reference.rs")).hexdigest,
      "binary_sha256" => Digest::SHA256.hexdigest("baseline-binary"),
      "fixed" => { "input_sha256" => fixed_input_sha,
                   "stdout_sha256" => fixed_stdout_sha, "exit" => 0,
                   "decisions" => decisions },
      "sampled" => { "input_sha256" => generated_input_sha,
                     "stdout_sha256" => generated_stdout_sha, "exit" => 0,
                     "decisions" => generated_decisions },
      "shared_error_witnesses" => [[], *TOOL::NATIVE_MUTANT_WITNESSES.values],
      "trace" => { "pbt" => { "status" => "passed", "seed" => 36, "attempted" => 4096,
                               "tested" => 2213, "discarded" => 1883 },
                   "rspec" => { "version" => "3.13.7" }, "observations" => observations },
      "mutant" => mutants.fetch("manager_same_tenant_exact_balance"), "common_errors" => mutants }
  end

  def test_real_snapshot_parses_required_ids_and_builds_unverified_report_with_digest_gap
    ids36 = TOOL.conditions(@snapshot, 36).map { |item| item.fetch("id") }
    ids84 = TOOL.conditions(@snapshot, 84).map { |item| item.fetch("id") }
    ids161 = TOOL.conditions(@snapshot, 161).map { |item| item.fetch("id") }
    assert_equal 1, ids36.count("36.U1")
    assert_equal 1, ids36.count("36.U2")
    assert_equal (1..9).map { |n| "84.SYNC.C#{n}" }, ids84.grep(/\A84\.SYNC\./)
    assert ids161.all? { |id| id.match?(/\A161\./) }
    report = with_temporary_git_trust(TOOL::ROOT) do
      TOOL.build(snapshot_path: @snapshot_path, max_snapshot_age_hours: 100_000)
    end
    refute report.fetch("verified")
    assert_equal "unverified_gap", report.fetch("snapshot_provenance")
    assert_equal Digest::SHA256.file(PACKET).hexdigest, report.fetch("historical_packet_sha256")
    assert_equal Digest::SHA256.file(@snapshot_path).hexdigest, report.fetch("current_snapshot_sha256")
    assert_equal 15, report.fetch("gates_161").size
    assert report.fetch("gates_161").values.all? { |gate| gate.fetch("status") == "unverified" }
    assert_empty report.dig("gates_161", "D13", "criterion_ids")
    assert_equal ["36.U2", *(1..9).map { |n| "84.SYNC.C#{n}" }], report.dig("gates_161", "D13", "candidate_criterion_ids")
    %w[D01 D08 D09 D15].each do |gate|
      assert_empty report.dig("gates_161", gate, "criterion_ids")
      assert_equal ["36.U2"], report.dig("gates_161", gate, "candidate_criterion_ids")
    end
    assert_equal ids161, report.dig("gates_161", "D15", "evidence", "current_161_ids")
    assert_includes report.dig("gates_161", "D04", "evidence", "proof_scope"), "pure models only"
    assert_equal TOOL::U1_ARTIFACTS, report.dig("applicability", "36.U1", "artifacts")
  end

  def test_rejects_gate_meaning_drift_in_historical_packet
    original = File.binread(PACKET)
    packet = JSON.parse(original)
    packet.fetch("gates").fetch("D01")["requirement"] = "unrelated requirement"
    File.binwrite(PACKET, JSON.generate(packet))
    assert_error(/historical packet modified/) do
      with_temporary_git_trust(TOOL::ROOT) { TOOL.build(snapshot_path: @snapshot_path, max_snapshot_age_hours: 100_000) }
    end
  ensure
    File.binwrite(PACKET, original) if original
  end

  def test_rejects_missing_current_issue_161_required_id
    record(161)["body"].gsub!(/^- \[ \] USAP\.E1[^\r\n]*(?:\r?\n|\z)/, "")
    refresh_record_hash(161)
    assert_error(/#161 required criterion IDs missing: 161\.USAP\.E1/) do
      with_temporary_git_trust(TOOL::ROOT) { TOOL.build(snapshot_path: @snapshot_path, max_snapshot_age_hours: 100_000) }
    end
  end

  def test_rejects_malformed_current_issue_161_criterion_id
    record(161)["body"].gsub!("USAP.E1", "USAP.EX")
    refresh_record_hash(161)
    assert_error(/unparsed checkbox condition .*USAP\.EX/) do
      with_temporary_git_trust(TOOL::ROOT) { TOOL.build(snapshot_path: @snapshot_path, max_snapshot_age_hours: 100_000) }
    end
  end

  def test_rejects_altered_historical_packet
    copy = File.join(@dir, "different_packet.json")
    File.binwrite(copy, File.binread(PACKET) + " ")
    assert_error(/historical packet path mismatch/) do
      TOOL.build(packet_path: copy, snapshot_path: @snapshot_path, max_snapshot_age_hours: 100_000)
    end
  end

  def test_rejects_wrong_repository_checkout
    root = Dir.mktmpdir("usap36-wrong-repo-")
    system(RailsFormal::CheckoutGit::ENVIRONMENT, "git", "-C", root, "init", "-q", exception: true)
    assert_error(/historical packet path mismatch/) do
      with_temporary_git_trust(root) { TOOL.build(snapshot_path: @snapshot_path, root: root, max_snapshot_age_hours: 100_000) }
    end
  ensure
    FileUtils.remove_entry(root) if root && File.directory?(root)
  end

  def test_rejects_missing_duplicate_36_and_84_ids_for_specific_reason
    record(36)["body"].gsub!("USAP.36.U2", "USAP.36.U9")
    refresh_record_hash(36)
    assert_error(/#36 criterion 36\.U2 missing or duplicated/) do
      with_temporary_git_trust(TOOL::ROOT) { TOOL.build(snapshot_path: @snapshot_path, max_snapshot_age_hours: 100_000) }
    end
  end

  def test_rejects_duplicate_u1_at_parser_boundary
    record(36)["body"] << "\n## 追加受入条件\n- [ ] USAP.36.U1 duplicate\n"
    refresh_record_hash(36)
    assert_error(/duplicate criterion id 36\.U1/) do
      with_temporary_git_trust(TOOL::ROOT) { TOOL.build(snapshot_path: @snapshot_path, max_snapshot_age_hours: 100_000) }
    end
  end

  def test_rejects_missing_84_sync_id_for_specific_reason
    record(84)["body"].gsub!("SYNC.C1", "SYNC.C9")
    refresh_record_hash(84)
    assert_error(/duplicate criterion id 84\.SYNC\.C9/) do
      with_temporary_git_trust(TOOL::ROOT) { TOOL.build(snapshot_path: @snapshot_path, max_snapshot_age_hours: 100_000) }
    end
  end

  def test_rejects_modified_tracked_artifact_for_specific_reason
    FileUtils.mkdir_p(File.join(@dir, "checkout"))
    root = File.join(@dir, "checkout")
    tracked_paths = [TOOL::PACKET_PATH, *TOOL::ARTIFACTS]
    tracked_paths.each do |rel|
      dest = File.join(root, rel)
      FileUtils.mkdir_p(File.dirname(dest))
      File.binwrite(dest, File.binread(File.join(TOOL::ROOT, rel)))
    end
    system(RailsFormal::CheckoutGit::ENVIRONMENT, "git", "-C", root, "init", "-q", exception: true)
    system(RailsFormal::CheckoutGit::ENVIRONMENT, "git", "-C", root, "config", "user.email", "test@example.invalid", exception: true)
    system(RailsFormal::CheckoutGit::ENVIRONMENT, "git", "-C", root, "config", "user.name", "test", exception: true)
    system(RailsFormal::CheckoutGit::ENVIRONMENT, "git", "-C", root, "config", "core.autocrlf", "false", exception: true)
    system(RailsFormal::CheckoutGit::ENVIRONMENT, "git", "-C", root, "add", "--", *tracked_paths, exception: true)
    system(RailsFormal::CheckoutGit::ENVIRONMENT, "git", "-C", root, "commit", "-qm", "fixtures", exception: true)
    with_temporary_git_trust(root) do
      packet_path = File.join(root, TOOL::PACKET_PATH)
      report = TOOL.build(packet_path: packet_path, snapshot_path: @snapshot_path,
                          root: root, max_snapshot_age_hours: 100_000)
      refute report.fetch("verified")

      artifact_path = File.join(root, TOOL::ARTIFACTS.first)
      artifact_original = File.binread(artifact_path)
      File.binwrite(artifact_path, artifact_original + "\n")
      assert_error(/modified artifact #{Regexp.escape(TOOL::ARTIFACTS.first)}/) do
        TOOL.build(packet_path: packet_path, snapshot_path: @snapshot_path,
                   root: root, max_snapshot_age_hours: 100_000)
      end
      File.binwrite(artifact_path, artifact_original)

      File.binwrite(packet_path, File.binread(packet_path) + " ")
      assert_error(/historical packet modified/) do
        TOOL.build(packet_path: packet_path, snapshot_path: @snapshot_path,
                   root: root, max_snapshot_age_hours: 100_000)
      end
    end
  end

  def test_rejects_stale_quint_model_that_was_outside_the_original_inventory
    root = File.join(@dir, "checkout")
    FileUtils.mkdir_p(root)
    tracked_paths = [TOOL::PACKET_PATH, *TOOL::ARTIFACTS]
    tracked_paths.each do |rel|
      dest = File.join(root, rel)
      FileUtils.mkdir_p(File.dirname(dest))
      File.binwrite(dest, File.binread(File.join(TOOL::ROOT, rel)))
    end
    system(RailsFormal::CheckoutGit::ENVIRONMENT, "git", "-C", root, "init", "-q", exception: true)
    system(RailsFormal::CheckoutGit::ENVIRONMENT, "git", "-C", root, "config", "user.email", "test@example.invalid", exception: true)
    system(RailsFormal::CheckoutGit::ENVIRONMENT, "git", "-C", root, "config", "user.name", "test", exception: true)
    system(RailsFormal::CheckoutGit::ENVIRONMENT, "git", "-C", root, "add", "--", *tracked_paths, exception: true)
    system(RailsFormal::CheckoutGit::ENVIRONMENT, "git", "-C", root, "commit", "-qm", "fixtures", exception: true)

    with_temporary_git_trust(root) do
      packet_path = File.join(root, TOOL::PACKET_PATH)
      report = TOOL.build(packet_path: packet_path, snapshot_path: @snapshot_path,
                          root: root, max_snapshot_age_hours: 100_000)
      refute report.fetch("verified")

      model = File.join(root, "test/fixtures/rf36/leave_policy.qnt")
      File.binwrite(model, File.binread(model) + "\n// stale input reproduced\n")
      assert_error(/modified artifact test\/fixtures\/rf36\/leave_policy\.qnt/) do
        TOOL.build(packet_path: packet_path, snapshot_path: @snapshot_path,
                   root: root, max_snapshot_age_hours: 100_000)
      end
    end
  end
  def test_cli_returns_two_for_invalid_snapshots_and_malformed_structures
    [
      JSON.generate({ "issues" => [] }),
      JSON.generate({ "repository_id" => 1, "issues" => [nil] })
    ].each_with_index do |bytes, index|
      path = File.join(@dir, "invalid-#{index}.json")
      File.binwrite(path, bytes)
      stdout, stderr, status = Open3.capture3(
        RailsFormal::CheckoutGit::ENVIRONMENT,
        RbConfig.ruby, File.join(TOOL::ROOT, "tools/usap36_u2_evidence.rb"), path
      )
      assert_equal 2, status.exitstatus
      assert_empty stdout
      assert_match(/USAP\.36\.U2 diagnostic:/, stderr)
    end
  end

  def test_reproducibility_rejects_dirty_checkout_before_running_anything
    root = reproduction_checkout
    File.write(File.join(root, "untracked.txt"), "dirty\n")
    assert_error(/checkout is dirty or has untracked files/) { with_temporary_git_trust(root) { TOOL.reproduce(root: root, lean_bin: "lean") } }
  end

  def test_native_reproduction_rejects_dirty_checkout_before_tool_discovery
    root = reproduction_checkout(paths: TOOL::NATIVE_EXECUTION_INPUTS)
    File.write(File.join(root, "untracked.txt"), "dirty\n")
    assert_error(/checkout is dirty or has untracked files/) do
      with_temporary_git_trust(root) do
        TOOL.reproduce_native(root: root, lean_bin: "missing-lean", rustc_bin: "missing-rustc", quint_bin: "missing-quint")
      end
    end
  end

  def test_rails_d03_is_digest_bound_to_replay_and_native_inputs
    path = "test/fixtures/rf36/RailsD03.lean"
    root = reproduction_checkout(paths: (TOOL::EXECUTION_INPUTS + TOOL::NATIVE_EXECUTION_INPUTS).uniq)
    expected = Digest::SHA256.file(File.join(TOOL::ROOT, path)).hexdigest

    [TOOL::EXECUTION_INPUTS, TOOL::NATIVE_EXECUTION_INPUTS].each do |inputs|
      assert_includes inputs, path
      bound = with_temporary_git_trust(root) { TOOL.execution_inputs!(root, paths: inputs) }
      assert_equal expected, bound.fetch("inputs").fetch(path).fetch("sha256")
    end

    file = File.join(root, path)
    original = File.binread(file)
    File.binwrite(file, original + "\n-- changed after replay input capture\n")
    [TOOL::EXECUTION_INPUTS, TOOL::NATIVE_EXECUTION_INPUTS].each do |inputs|
      assert_error(/execution input differs from HEAD: #{Regexp.escape(path)}/) do
        with_temporary_git_trust(root) { TOOL.execution_inputs!(root, paths: inputs) }
      end
    end
  end
  def test_native_reproduction_rejects_each_missing_required_tool
    root = reproduction_checkout(paths: TOOL::NATIVE_EXECUTION_INPUTS)
    valid = RbConfig.ruby
    missing = File.join(@dir, "missing-native-tool.exe")
    cases = [
      [:lean_bin, /LEAN_BIN must name an existing executable/],
      [:rustc_bin, /RUSTC must name an existing executable/],
      [:quint_bin, /QUINT_BIN must name an existing executable/]
    ]
    cases.each do |key, error|
      options = { lean_bin: valid, rustc_bin: valid, quint_bin: valid }
      options[key] = missing
      assert_error(error) do
        with_temporary_git_trust(root) { TOOL.reproduce_native(root: root, **options) }
      end
    end
  end

  def test_cli_usage_exposes_native_replay_as_separate_opt_in
    stdout, stderr, status = Open3.capture3(
      RailsFormal::CheckoutGit::ENVIRONMENT,
      RbConfig.ruby, File.join(TOOL::ROOT, "tools/usap36_u2_evidence.rb")
    )
    assert_equal 1, status.exitstatus
    assert_empty stdout
    assert_match(/--reproduce \| --reproduce-native/, stderr)
  end

  def reproduction_checkout(paths: TOOL::EXECUTION_INPUTS)
    root = File.join(@dir, "clean-checkout")
    FileUtils.mkdir_p(root)
    paths.each do |rel|
      dest = File.join(root, rel)
      FileUtils.mkdir_p(File.dirname(dest))
      File.binwrite(dest, File.binread(File.join(TOOL::ROOT, rel)))
    end
    with_temporary_git_trust(root) do
      Dir.chdir(root) do
        system(RailsFormal::CheckoutGit::ENVIRONMENT, "git", "init", "-q", exception: true)
        system(RailsFormal::CheckoutGit::ENVIRONMENT, "git", "config", "user.email", "test@example.invalid", exception: true)
        system(RailsFormal::CheckoutGit::ENVIRONMENT, "git", "config", "user.name", "test", exception: true)
        system(RailsFormal::CheckoutGit::ENVIRONMENT, "git", "-C", root, "config", "core.autocrlf", "false", exception: true)
        system(RailsFormal::CheckoutGit::ENVIRONMENT, "git", "add", "--all", exception: true)
        system(RailsFormal::CheckoutGit::ENVIRONMENT, "git", "commit", "-qm", "fixture", exception: true)
      end
    end
    root
  end

  def test_reproducibility_rejects_missing_lean_bin
    root = reproduction_checkout
    assert_error(/LEAN_BIN must name an existing executable/) do
      with_temporary_git_trust(root) { TOOL.reproduce(root: root, lean_bin: File.join(@dir, "missing-lean.exe")) }
    end
  end

  def test_replay_result_parser_rejects_zero_runs_skips_and_synthetic_success
    status = Struct.new(:success?, :exitstatus).new(true, 0)
    ["0 runs, 89 assertions, 0 failures, 0 errors, 0 skips\n",
     "5 runs, 89 assertions, 0 failures, 0 errors, 1 skips\n",
     "5 runs, 89 assertions, 0 failures, 0 errors, 0 skips\n5 runs, 89 assertions, 0 failures, 0 errors, 0 skips\n",
     "5 runs, 62 assertions, 0 failures, 0 errors, 0 skips\n",
     "success"].each do |output|
      capture = ->(*, **kwargs) { [output, "", status] }
      assert_error(/exactly one anchored|failed or was skipped/) do
        TOOL.execute_replay(["ruby", "test.rb"], root: @dir, lean_bin: "lean", capture: capture)
      end
    end
  end

  def test_replay_result_parser_accepts_real_success_summary_and_digests_output
    summary = "5 runs, 89 assertions, 0 failures, 0 errors, 0 skips\n"
    status = Struct.new(:success?, :exitstatus).new(true, 0)
    capture = ->(env, *argv, **kwargs) { assert_equal "lean", env.fetch("LEAN_BIN"); assert_equal ["ruby", "test/rf36_lean_test.rb", "--seed", "36"], argv; [summary, "Lean ok\n", status] }
    result = TOOL.execute_replay(["ruby", "test/rf36_lean_test.rb", "--seed", "36"], root: @dir, lean_bin: "lean", capture: capture)
    assert_equal [5, 89, 0, 0, 0], result.fetch("counts")
    assert_equal summary.strip, result.fetch("summary")
    assert_equal Digest::SHA256.hexdigest(summary), result.fetch("stdout_sha256")
    assert_equal Digest::SHA256.hexdigest("Lean ok\n"), result.fetch("stderr_sha256")
    assert_equal TOOL.replay_timeout_seconds, result.fetch("timeout_seconds")
  end

  def test_replay_result_parser_rejects_trailing_nonblank_text
    summary = "5 runs, 89 assertions, 0 failures, 0 errors, 0 skips\nUnexpected output\n"
    status = Struct.new(:success?, :exitstatus).new(true, 0)
    capture = ->(*, **kwargs) { [summary, "", status] }
    assert_error(/trailing nonblank text after summary/) do
      TOOL.execute_replay(["ruby", "test/rf36_lean_test.rb", "--seed", "36"], root: @dir, lean_bin: "lean", capture: capture)
    end
  end

  def test_replay_runner_rejects_timeout_and_interrupted_exit
    timeout_capture = ->(*, **) { raise Timeout::Error, "simulated bounded child timeout" }
    assert_raises(Timeout::Error) do
      TOOL.execute_replay(["ruby", "test/rf36_lean_test.rb", "--seed", "36"],
                          root: @dir, lean_bin: "lean", capture: timeout_capture)
    end

    summary = "5 runs, 89 assertions, 0 failures, 0 errors, 0 skips\n"
    interrupted = Struct.new(:success?, :exitstatus).new(false, 130)
    interrupted_capture = ->(*, **) { [summary, "interrupted\n", interrupted] }
    assert_error(/replay failed or was skipped/) do
      TOOL.execute_replay(["ruby", "test/rf36_lean_test.rb", "--seed", "36"],
                          root: @dir, lean_bin: "lean", capture: interrupted_capture)
    end
  end

  def test_native_replay_binds_actual_summary_and_positive_negative_report
    report = synthetic_native_report
    bytes = JSON.generate(report)
    digest = Digest::SHA256.hexdigest(bytes)
    status = Struct.new(:success?, :exitstatus).new(true, 0)
    capture = lambda do |env, *argv, **options|
      assert_equal ["ruby", *TOOL::NATIVE_REPLAY_TEST], argv
      assert_equal TOOL::ROOT, options.fetch(:chdir)
      File.binwrite(env.fetch("RF36_NATIVE_REPORT"), bytes)
      ["RF36_NATIVE_SHA256=#{digest}\n2 runs, 2300 assertions, 0 failures, 0 errors, 0 skips\n", "", status]
    end
    inputs = { "test/fixtures/rf36/reference.rs" => {
      "sha256" => Digest::SHA256.file(File.join(TOOL::ROOT, "test/fixtures/rf36/reference.rs")).hexdigest
    } }
    result = TOOL.execute_native_replay(["ruby", *TOOL::NATIVE_REPLAY_TEST], root: TOOL::ROOT,
                                        child_env: { "RF36_NATIVE_REPORT" => File.join(@dir, "native.json") },
                                        report_path: File.join(@dir, "native.json"), input_hashes: inputs,
                                        rustc_version: "rustc test version", capture: capture)
    assert_equal [2, 2300, 0, 0, 0], result.fetch("counts")
    assert_equal digest, result.fetch("native_report_sha256")
    assert_equal({ "allow" => 2, "deny" => 6, "invalid" => 5 }, result.dig("comparison", "fixed_decisions"))
    assert_equal 2213, result.dig("comparison", "generated_calls")
    assert_equal 4, result.dig("comparison", "mutant_count")
    assert_equal "pending", result.dig("comparison", "independent_expectation_approval")
    assert_equal TOOL.native_replay_timeout_seconds, result.fetch("timeout_seconds")
  end

  def test_saved_native_observation_rejects_changed_outputs_and_checkout_inputs
    root = reproduction_checkout(paths: TOOL::NATIVE_EXECUTION_INPUTS)
    bound = with_temporary_git_trust(root) { TOOL.execution_inputs!(root, paths: TOOL::NATIVE_EXECUTION_INPUTS) }
    packet, packet_sha = with_temporary_git_trust(root) do
      TOOL.tracked_packet!(root, File.join(root, TOOL::PACKET_PATH))
    end
    report = synthetic_native_report
    report_bytes = JSON.generate(report)
    report_sha = Digest::SHA256.hexdigest(report_bytes)
    summary = "2 runs, 2300 assertions, 0 failures, 0 errors, 0 skips"
    stdout = "RF36_NATIVE_SHA256=#{report_sha}\n#{summary}\n"
    observation = {
      "head" => bound.fetch("head"), "head_tree" => bound.fetch("tree"),
      "execution_inputs" => bound.fetch("inputs"),
      "reference_packet" => { "path" => TOOL::PACKET_PATH, "sha256" => packet_sha,
                               "commit" => packet.fetch("commit") },
      "tool_versions" => { "rustc" => { "version" => "rustc test version",
                                          "sha256" => Digest::SHA256.hexdigest("rustc binary") } },
      "exit_code" => 0, "summary" => summary, "counts" => [2, 2300, 0, 0, 0],
      "timeout_seconds" => 300, "native_report_sha256" => report_sha,
      "native_report" => report, "native_report_bytes" => report_bytes,
      "replay_stdout" => stdout, "replay_stderr" => "captured native stderr\n"
    }
    assert_error(/must be outside checkout/) do
      TOOL.persist_native_observation(output_dir: File.join(root, "saved-inside"), root: root, observation: observation)
    end
    output_dir = File.join(@dir, "saved-native-observation")
    saved = TOOL.persist_native_observation(output_dir: output_dir, root: root, observation: observation)
    matched = with_temporary_git_trust(root) do
      TOOL.verify_native_observation(output_dir: output_dir, root: root)
    end
    assert_error(/already exists/) do
      TOOL.persist_native_observation(output_dir: output_dir, root: root, observation: observation)
    end
    assert_equal "saved_local", saved.fetch("status")
    assert_equal "matched_saved_outputs", matched.fetch("status")
    assert_equal false, matched.fetch("verified")
    assert_equal packet_sha, matched.dig("reference_packet", "sha256")
    assert_equal report_sha, matched.fetch("native_report_sha256")

    stdout_path = File.join(output_dir, "replay.stdout")
    original_stdout = File.binread(stdout_path)
    File.binwrite(stdout_path, original_stdout + "changed after capture\n")
    assert_error(/saved native output digest mismatch: replay\.stdout/) do
      with_temporary_git_trust(root) { TOOL.verify_native_observation(output_dir: output_dir, root: root) }
    end
    File.binwrite(stdout_path, original_stdout)

    report_path = File.join(output_dir, "native_report.json")
    original_report = File.binread(report_path)
    File.binwrite(report_path, original_report + " ")
    assert_error(/saved native output digest mismatch: native_report\.json/) do
      with_temporary_git_trust(root) { TOOL.verify_native_observation(output_dir: output_dir, root: root) }
    end
    File.binwrite(report_path, original_report)

    input_path = File.join(root, "test/fixtures/rf36/RailsD03.lean")
    original_input = File.binread(input_path)
    File.binwrite(input_path, original_input + "\n-- modified after saved replay\n")
    system(RailsFormal::CheckoutGit::ENVIRONMENT, "git", "-C", root, "add", "--", "test/fixtures/rf36/RailsD03.lean", exception: true)
    system(RailsFormal::CheckoutGit::ENVIRONMENT, "git", "-C", root, "-c", "user.name=Test", "-c", "user.email=test@example.invalid", "commit", "-qm", "mutated D03 input", exception: true)
    assert_error(/saved native observation checkout HEAD differs/) do
      with_temporary_git_trust(root) { TOOL.verify_native_observation(output_dir: output_dir, root: root) }
    end
  end
  def test_native_reproduction_saves_real_packet_and_output_bindings
    root = reproduction_checkout(paths: TOOL::NATIVE_EXECUTION_INPUTS)
    ruby = File.realpath(RbConfig.ruby)
    lean = TOOL.resolve_executable(ENV["LEAN_BIN"] || "lean", root)
    rustc = TOOL.resolve_executable(ENV["RUSTC"] || "rustc", root)
    quint = TOOL.resolve_executable(ENV["QUINT_BIN"] || File.join(TOOL::ROOT, "tools/quint/node_modules/.bin/quint.cmd"), root)
    rust_version = TOOL.executable_identity(rustc, ["-Vv"], root).fetch("version")
    status = Struct.new(:success?, :exitstatus).new(true, 0)
    capture = lambda do |env, *argv, **options|
      assert_equal root, options.fetch(:chdir)
      report = synthetic_native_report.merge("compiler" => rust_version)
        bytes = JSON.generate(report)
        File.binwrite(env.fetch("RF36_NATIVE_REPORT"), bytes)
        stdout = "RF36_NATIVE_SHA256=#{Digest::SHA256.hexdigest(bytes)}\n"
        [stdout + "2 runs, 2300 assertions, 0 failures, 0 errors, 0 skips\n", "captured stderr\n", status]
      end
    output_dir = File.join(@dir, "integrated-saved-native")
    result = with_temporary_git_trust(root) do
      TOOL.reproduce_native(root: root, lean_bin: lean, rustc_bin: rustc, quint_bin: quint,
                            output_dir: output_dir, capture: capture)
    end
    matched = with_temporary_git_trust(root) do
      TOOL.verify_native_observation(output_dir: output_dir, root: root)
    end
    assert_equal "observed_local", result.fetch("status")
    assert_equal "saved_local", result.dig("saved_outputs", "status")
    assert_equal "matched_saved_outputs", matched.fetch("status")
    assert_equal result.fetch("reference_packet"), matched.fetch("reference_packet")
    assert_equal result.fetch("native_report_sha256"), matched.fetch("native_report_sha256")
    assert_equal result.fetch("head"), matched.fetch("head")
  end

  def test_saved_native_output_rejects_parent_link_resolving_into_checkout
    root = reproduction_checkout(paths: TOOL::NATIVE_EXECUTION_INPUTS)
    linked_parent = File.join(@dir, "checkout-parent-link")
    begin
      File.symlink(root, linked_parent)
    rescue NotImplementedError, Errno::EPERM, Errno::EACCES
      skip "directory symlink creation is unavailable on this host"
    end
    observation = { "head" => "unused" }
    assert_error(/must be outside checkout/) do
      TOOL.persist_native_observation(output_dir: File.join(linked_parent, "saved"), root: root,
                                      observation: observation)
    end
  end

  def test_u2_timeout_factor_is_bounded_and_reported
    original = ENV[TOOL::TIMEOUT_FACTOR_ENV]
    ENV[TOOL::TIMEOUT_FACTOR_ENV] = "3"
    assert_equal 540, TOOL.replay_timeout_seconds
    assert_equal 900, TOOL.native_replay_timeout_seconds
    assert_equal 30, TOOL.tool_version_timeout_seconds
    %w[0 11 1.5 invalid].each do |value|
      ENV[TOOL::TIMEOUT_FACTOR_ENV] = value
      assert_error(/must be an integer from 1 through 10/) { TOOL.replay_timeout_seconds }
    end
  ensure
    original.nil? ? ENV.delete(TOOL::TIMEOUT_FACTOR_ENV) : ENV[TOOL::TIMEOUT_FACTOR_ENV] = original
  end

  def test_native_replay_rejects_timeout_interruption_and_missing_report
    timeout_capture = ->(*, **) { raise Timeout::Error, "simulated bounded child timeout" }
    assert_raises(Timeout::Error) do
      TOOL.execute_native_replay(["ruby", *TOOL::NATIVE_REPLAY_TEST], root: TOOL::ROOT,
                                 child_env: {}, report_path: File.join(@dir, "timeout.json"),
                                 input_hashes: {}, rustc_version: "rustc", capture: timeout_capture)
    end

    summary = "2 runs, 2300 assertions, 0 failures, 0 errors, 0 skips\n"
    interrupted = Struct.new(:success?, :exitstatus).new(false, 130)
    interrupted_capture = ->(*, **) { [summary, "interrupted\n", interrupted] }
    assert_error(/native replay failed, skipped, or had no assertions/) do
      TOOL.execute_native_replay(["ruby", *TOOL::NATIVE_REPLAY_TEST], root: TOOL::ROOT,
                                 child_env: {}, report_path: File.join(@dir, "interrupted.json"),
                                 input_hashes: {}, rustc_version: "rustc", capture: interrupted_capture)
    end

    success = Struct.new(:success?, :exitstatus).new(true, 0)
    missing_report_capture = lambda do |*_args, **_options|
      ["RF36_NATIVE_SHA256=#{'0' * 64}\n#{summary}", "", success]
    end
    assert_error(/native replay report missing/) do
      TOOL.execute_native_replay(["ruby", *TOOL::NATIVE_REPLAY_TEST], root: TOOL::ROOT,
                                 child_env: {}, report_path: File.join(@dir, "missing.json"),
                                 input_hashes: {}, rustc_version: "rustc", capture: missing_report_capture)
    end
  end

  def test_replay_child_starts_and_returns_positive_summary
    good = File.join(@dir, "complete_replay.rb")
    summary = "5 runs, 89 assertions, 0 failures, 0 errors, 0 skips\n"
    File.write(good, "STDOUT.write(#{summary.dump})\n")
    result = TOOL.execute_replay([RbConfig.ruby, "--disable-gems", good], root: @dir,
                                 lean_bin: "lean", timeout_seconds: 10)
    assert_equal 0, result.fetch("exit_code")
    assert_equal [5, 89, 0, 0, 0], result.fetch("counts")
  end

  def test_real_timeout_and_parent_interrupt_kill_owned_replay_children
    child = "File.binwrite(ARGV.fetch(0), Process.pid.to_s); STDOUT.sync = true; sleep 30"
    replay_pid_file = File.join(@dir, "replay-child.pid")
    assert_raises(Timeout::Error) do
      TOOL.execute_replay([RbConfig.ruby, "--disable-gems", "-e", child, replay_pid_file], root: @dir,
                          lean_bin: "lean", timeout_seconds: 5)
    end
    assert_owned_process_stopped(replay_pid_file)

    native_pid_file = File.join(@dir, "native-child.pid")
    assert_raises(Timeout::Error) do
      TOOL.execute_native_replay([RbConfig.ruby, "--disable-gems", "-e", child, native_pid_file], root: @dir,
                                 child_env: {}, report_path: File.join(@dir, "never-written.json"),
                                 input_hashes: {}, rustc_version: "test", timeout_seconds: 5)
    end
    assert_owned_process_stopped(native_pid_file)

    interrupted_pid_file = File.join(@dir, "interrupted-child.pid")
    interrupted_child = Thread.new do
      TOOL.execute_replay([RbConfig.ruby, "--disable-gems", "-e", child, interrupted_pid_file], root: @dir,
                          lean_bin: "lean", timeout_seconds: 10)
    end
    interrupted_child.report_on_exception = false
    Timeout.timeout(5) { sleep 0.01 until File.file?(interrupted_pid_file) }
    interrupted_child.raise(Interrupt, "test cancellation")
    assert_raises(Interrupt) { interrupted_child.value }
    assert_owned_process_stopped(interrupted_pid_file)
  end

  def test_capture_drains_large_stdout_and_stderr_before_closing
    script = "STDOUT.write('o' * 262_144); STDERR.write('e' * 262_144)"
    stdout, stderr, status = TOOL.capture_subprocess({}, RbConfig.ruby, "-e", script,
                                                     chdir: @dir, timeout_seconds: 10)
    assert status.success?
    assert_equal "o" * 262_144, stdout
    assert_equal "e" * 262_144, stderr
  end

  def test_unix_timeout_kills_term_ignoring_grandchild_after_parent_exits
    return if Gem.win_platform?

    grandchild_pid_file = File.join(@dir, "term-ignoring-grandchild.pid")
    parent_pid_file = File.join(@dir, "grandchild-parent.pid")
    grandchild_code = "Signal.trap('TERM', 'IGNORE'); File.binwrite(ARGV.fetch(0), Process.pid.to_s); sleep 30"
    parent_code = "pid = Process.spawn(#{RbConfig.ruby.dump}, '--disable-gems', '-e', #{grandchild_code.dump}, ARGV.fetch(0)); Process.detach(pid); File.binwrite(ARGV.fetch(1), Process.pid.to_s); sleep 30"
    assert_raises(Timeout::Error) do
      TOOL.execute_replay([RbConfig.ruby, "--disable-gems", "-e", parent_code,
                           grandchild_pid_file, parent_pid_file], root: @dir,
                          lean_bin: "lean", timeout_seconds: 5)
    end
    assert_owned_process_stopped(parent_pid_file)
    assert_owned_process_stopped(grandchild_pid_file)
  end

  def test_native_replay_rejects_changed_expectation_target_runtime_and_mutant_evidence
    report = synthetic_native_report
    inputs = { "test/fixtures/rf36/reference.rs" => {
      "sha256" => report.fetch("source_sha256")
    } }
    report["normative_approved"] = true
    assert_error(/remain non-normative/) do
      TOOL.validate_native_report(report, root: TOOL::ROOT, input_hashes: inputs, rustc_version: "rustc test version")
    end

    report = synthetic_native_report
    report.fetch("trace").fetch("observations")[0]["quint"] = "deny"
    assert_error(/runtimes disagree/) do
      TOOL.validate_native_report(report, root: TOOL::ROOT, input_hashes: inputs, rustc_version: "rustc test version")
    end

    report = synthetic_native_report
    report.fetch("common_errors").delete("self_approval_denied")
    assert_error(/mutant set differs/) do
      TOOL.validate_native_report(report, root: TOOL::ROOT, input_hashes: inputs, rustc_version: "rustc test version")
    end

    report = synthetic_native_report
    report["source_sha256"] = "0" * 64
    assert_error(/does not match bound Rust input/) do
      TOOL.validate_native_report(report, root: TOOL::ROOT, input_hashes: inputs, rustc_version: "rustc test version")
    end

    report = synthetic_native_report
    report["compiler"] = "different Rust compiler"
    assert_error(/version differs from measured tool/) do
      TOOL.validate_native_report(report, root: TOOL::ROOT, input_hashes: inputs, rustc_version: "rustc test version")
    end

    report = synthetic_native_report
    report.fetch("fixed").fetch("decisions")[0] = "deny"
    assert_error(/fixed controls differ/) do
      TOOL.validate_native_report(report, root: TOOL::ROOT, input_hashes: inputs, rustc_version: "rustc test version")
    end
  end

  def test_native_replay_rejects_unbound_input_stdout_and_malformed_vectors
    inputs = { "test/fixtures/rf36/reference.rs" => {
      "sha256" => Digest::SHA256.file(File.join(TOOL::ROOT, "test/fixtures/rf36/reference.rs")).hexdigest
    } }
    mutations = [
      ["Rust generated output differs", ->(report) { report.fetch("trace").fetch("observations")[0].fetch("call")["requested"] = 2 }],
      ["native fixed controls differ", ->(report) { report.fetch("fixed")["stdout_sha256"] = "0" * 64 }],
      ["Rust generated output differs", ->(report) { report.fetch("sampled")["stdout_sha256"] = "0" * 64 }],
      ["native mutant stdout digest", ->(report) { report.fetch("common_errors").fetch("manager_same_tenant_exact_balance")["stdout_sha256"] = "0" * 64 }],
      ["native fixed decision vector has an unexpected length", ->(report) { report.fetch("fixed").fetch("decisions").pop }],
      ["native generated decision vector contains an unsupported value", ->(report) { report.fetch("sampled").fetch("decisions")[0] = "maybe" }],
      ["native generated runtimes disagree at row 0", ->(report) { report.fetch("trace").fetch("observations")[0]["result"] = "false" }],
      ["native generated runtimes disagree at row 0", ->(report) { report.fetch("trace").fetch("observations")[0]["rspec"] = 0 }]
    ]
    mutations.each do |reason, mutate|
      report = synthetic_native_report
      mutate.call(report)
      assert_error(Regexp.new(Regexp.escape(reason))) do
        TOOL.validate_native_report(report, root: TOOL::ROOT, input_hashes: inputs, rustc_version: "rustc test version")
      end
    end
  end

end
