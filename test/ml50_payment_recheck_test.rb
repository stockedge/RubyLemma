# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require_relative "../tools/ml50_payment_recheck"

class ML50PaymentRecheckTest < Minitest::Test
  R = PaymentRecheck
  RUBY_RAILS_TOOL = File.expand_path("../tools/ml50_payment_recheck.rb", __dir__)
  BOUNDARY_TOOL = File.expand_path("../tools/ml50_payment_boundary_evidence.rb", __dir__)

  def test_only_elapsed_measurements_may_change_in_a_successful_log
    log = <<~LOG
      Run options: -n "/^(test_python_payment_policy)$/" --seed 95

      # Running:

      .

      Finished in 30.175450s, 0.0331 runs/s, 2.4855 assertions/s.

      1 runs, 75 assertions, 0 failures, 0 errors, 0 skips
    LOG
    fresh = log.sub("30.175450s, 0.0331 runs/s, 2.4855", "1.000000s, 1.0000 runs/s, 75.0000")
    assert_equal R.test_receipt(log), R.test_receipt(fresh.gsub("\n", "\r\n"))
    refute_equal R.test_receipt(log), R.test_receipt(log.sub("python", "kotlin"))
    refute_equal R.test_receipt(log), R.test_receipt(log.sub("95", "96"))
    failures = log.lines.last.sub("0 failures", "1 failures")
    [log + failures, failures + log, log + log.lines.last, log.lines.last,
     log.sub("75 assertions", "0 assertions"), log.sub("1 runs,", "2 runs,"),
     log.sub("\n.\n", "\nS\n"), log.sub("0 skips", "1 skips")].each do |invalid|
      error = assert_raises(R::Rejection) { R.test_receipt(invalid) }
      assert_equal "test_summary_mismatch", error.message
    end
  end

  def test_rejects_duplicate_keys
    assert_raises(ArgumentError) { R.parse('{"result":"failed","result":"executed"}') }
  end

  def test_cli_reports_only_trusted_diagnostic_fields
    Dir.mktmpdir do |dir|
      path = File.join(dir, "run.json")
      File.write(path, JSON.generate(id: "PRIVATE_SENTINEL"))
      pin = Digest::SHA256.file(path).hexdigest
      { "0" * 64 => "record_digest_mismatch", pin => "task_mismatch" }.each do |digest, reason|
        out, err, status = Open3.capture3(RbConfig.ruby, R::RUNNER.sub("packets.rb", "recheck.rb"),
                                          "W95.2.ruby", dir, digest, dir)
        assert_equal 1, status.exitstatus
        assert_empty out
        refute_includes err, "PRIVATE_SENTINEL"
        assert_equal({ "result" => "rejected", "reason" => reason, "close_allowed" => false }, JSON.parse(err))
      end
      assert_equal ["run.json"], Dir.children(dir)
    end
  end

  def test_ruby_rails_binding_is_independently_replayed_and_native_tampering_is_rejected
    require_relative "../tools/ml50_payment_boundary_evidence"
    Dir.mktmpdir do |dir|
      submitted = File.join(dir, "submitted")
      collector_out, collector_err, collector_status = Open3.capture3(
        RbConfig.ruby, BOUNDARY_TOOL, "ruby-rails", submitted
      )
      assert collector_status.success?, collector_err + collector_out
      assert_empty collector_out
      assert_empty collector_err
      evidence_path = File.join(submitted, "evidence.json")
      pin = Digest::SHA256.file(evidence_path).hexdigest
      recheck_out, recheck_err, recheck_status = Open3.capture3(
        RbConfig.ruby, RUBY_RAILS_TOOL, R::RUBY_RAILS_ID, submitted, pin, dir
      )
      assert recheck_status.success?, recheck_err + recheck_out
      assert_empty recheck_err
      verdict = JSON.parse(recheck_out)
      assert_equal "observations_reproduced", verdict.fetch("result")
      assert_equal R::RUBY_RAILS_ID, verdict.fetch("id")
      refute verdict.fetch("original_execution_authenticated")
      refute verdict.fetch("close_allowed")
      assert File.file?(verdict.fetch("replay"))
      assert_match R::SHA, verdict.dig("native_library_sha256", "submitted")
      assert_match R::SHA, verdict.dig("native_library_sha256", "replay")
      expected_build = verdict.dig("native_libraries_sha256", "submitted") ==
                       verdict.dig("native_libraries_sha256", "replay") ?
                         "identical_library_bytes" : "different_build_bytes_or_paths"
      assert_equal expected_build, verdict.fetch("build")

      cli_out, cli_err, cli_status = Open3.capture3(
        RbConfig.ruby, RUBY_RAILS_TOOL, R::RUBY_RAILS_ID, submitted, "0" * 64, dir
      )
      assert_equal 1, cli_status.exitstatus
      assert_empty cli_out
      assert_equal "record_digest_mismatch", JSON.parse(cli_err).fetch("reason")

      nested_output = File.join(submitted, "nested-output")
      Dir.mkdir(nested_output)
      nested_out, nested_err, nested_status = Open3.capture3(
        RbConfig.ruby, RUBY_RAILS_TOOL, R::RUBY_RAILS_ID, submitted, pin, nested_output
      )
      assert_equal 1, nested_status.exitstatus
      assert_empty nested_out
      assert_equal "invalid_output_directory", JSON.parse(nested_err).fetch("reason")

      tampered = File.join(dir, "tampered")
      FileUtils.cp_r(submitted, tampered)
      evidence_path = File.join(tampered, "evidence.json")
      evidence = JSON.parse(File.binread(evidence_path))
      native_path = File.join(tampered, "ruby-rails", "native.json")
      native = JSON.parse(File.binread(native_path))
      native.fetch("observations").fetch("calls").fetch(0)[1] = 1
      File.binwrite(native_path, JSON.generate(native))
      native_digest = Digest::SHA256.file(native_path).hexdigest
      evidence.fetch("output_sha256")["ruby-rails/native.json"] = native_digest
      evidence.fetch("dependency_evidence").fetch(0)["observation_sha256"] = native_digest
      File.binwrite(evidence_path, JSON.pretty_generate(evidence))
      tampered_pin = Digest::SHA256.file(evidence_path).hexdigest
      tampered_out, tampered_err, tampered_status = Open3.capture3(
        RbConfig.ruby, RUBY_RAILS_TOOL, R::RUBY_RAILS_ID, tampered, tampered_pin, dir
      )
      assert_equal 1, tampered_status.exitstatus
      assert_empty tampered_out
      assert_equal "native_observation_mismatch", JSON.parse(tampered_err).fetch("reason")

      changed_receipt = File.join(dir, "changed-receipt")
      FileUtils.cp_r(submitted, changed_receipt)
      File.write(File.join(changed_receipt, "ruby-rails", "test.log"), "changed receipt")
      receipt_error = assert_raises(R::Rejection) do
        R.check(R::RUBY_RAILS_ID, changed_receipt, pin, dir)
      end
      assert_equal "artifact_inventory_mismatch", receipt_error.message
    end
  end

  def test_ruby_rails_output_inventory_rejects_missing_or_changed_receipts
    Dir.mktmpdir do |dir|
      subdir = File.join(dir, "ruby-rails")
      Dir.mkdir(subdir)
      receipt = File.join(subdir, "test.log")
      File.binwrite(receipt, "one successful receipt\n")
      outputs = { "ruby-rails/test.log" => Digest::SHA256.file(receipt).hexdigest }
      assert R.valid_ruby_rails_outputs?(dir, outputs)
      File.binwrite(receipt, "changed receipt\n")
      refute R.valid_ruby_rails_outputs?(dir, outputs)
      File.delete(receipt)
      refute R.valid_ruby_rails_outputs?(dir, outputs)
    end
  end

  def test_ruby_rails_replay_requires_clean_same_revision_and_same_inputs
    record = { "dirty_at_start" => false, "clean_at_end" => true,
               "task" => R::RUBY_RAILS_ID, "result" => "observed", "exit" => 0,
               "head" => "a" * 40, "input_sha256" => { "native.c" => "b" * 64 },
               "comparison" => { "loaded_library_sha256" => "c" * 64, "range_errors" => 4 } }
    assert R.ruby_rails_replay_matches?(record, record)
    [
      record.merge("dirty_at_start" => true),
      record.merge("clean_at_end" => false),
      record.merge("head" => "d" * 40),
      record.merge("input_sha256" => {}),
      record.merge("input_sha256" => { "native.c" => "d" * 64 }),
      record.merge("comparison" => { "loaded_library_sha256" => "e" * 64, "range_errors" => 3 })
    ].each do |changed|
      refute R.ruby_rails_replay_matches?(record, changed)
      refute R.ruby_rails_replay_matches?(changed, record)
    end
  end

  def test_recheck_rejects_missing_wrong_next_work_and_cross_language_receipt
    Dir.mktmpdir do |dir|
      run = R.execute("W95.2.python", dir)
      folder = File.dirname(run.fetch("record"))
      record_path = run.fetch("record")
      original = File.binread(record_path)
      pin = Digest::SHA256.file(record_path).hexdigest
      verdict = R.check("W95.2.python", folder, pin, dir)
      assert_equal "W95.3", verdict.fetch(:next_work_id)
      [JSON.parse(original).except("next_work_id"), JSON.parse(original).merge("next_work_id" => "W95.5")].each do |tampered|
        File.binwrite(record_path, JSON.generate(tampered))
        pin = Digest::SHA256.file(record_path).hexdigest
        error = assert_raises(R::Rejection) { R.check("W95.2.python", folder, pin, dir) }
        assert_equal "next_work_mismatch", error.message
      end

      File.binwrite(record_path, original)
      pin = Digest::SHA256.file(record_path).hexdigest
      error = assert_raises(R::Rejection) { R.check("W95.2.ruby", folder, pin, dir) }
      assert_equal "task_mismatch", error.message
    end
  end

  def test_execution_record_rejects_unrecognized_fields
    digest = "0" * 64
    run = { "argv" => ["python"], "exit" => 0, "stdin_sha256" => digest,
            "stdout_sha256" => digest, "stderr_sha256" => digest, "note" => "PRIVATE_SENTINEL" }
    error = assert_raises(ArgumentError) { R.observations({ "runs" => [run] }, "python") }
    assert_equal "invalid_execution_fields", error.message
  end

  def test_execution_record_rejects_malformed_argv_and_digest_types
    digest = "0" * 64
    valid = { "argv" => ["cargo", "build"], "exit" => 0, "stdin_sha256" => digest,
              "stdout_sha256" => digest, "stderr_sha256" => digest }
    [[], "cargo build", [nil], [Object.new]].each do |argv|
      error = assert_raises(R::Rejection) do
        R.observations({ "runs" => [valid.merge("argv" => argv)] }, "rust")
      end
      assert_equal "invalid_execution_fields", error.message
    end
    [nil, 12, Object.new].each do |bad_digest|
      error = assert_raises(R::Rejection) do
        R.observations({ "runs" => [valid.merge("stderr_sha256" => bad_digest)] }, "rust")
      end
      assert_equal "missing_execution_digest", error.message
    end
  end

  def test_python_replay_rejects_substituted_stderr_receipt
    rows = (0..3).flat_map { |role| (0..751).map { |amount| [role, amount, 0, 0, 0, 0] } }
    run = { "argv" => ["python", "consumer.py"], "exit" => 0,
            "stdin_sha256" => Digest::SHA256.hexdigest("input"),
            "stdout_sha256" => "1" * 64, "stderr_sha256" => "2" * 64 }
    fresh = { "rows" => rows, "runs" => [run], "artifact_sha256" => { "consumer" => "3" * 64 } }
    assert_equal "identical", R.compare(fresh, Marshal.load(Marshal.dump(fresh)), "python")

    submitted = Marshal.load(Marshal.dump(fresh))
    submitted.fetch("runs").first["stderr_sha256"] = "4" * 64
    error = assert_raises(R::Rejection) { R.compare(submitted, fresh, "python") }
    assert_equal "observation_mismatch", error.message
  end

  def portable_python_artifact(checkout_root, oracle_argument: nil)
    relative = "test/fixtures/ml50/dogfood/ruby/oracle.py"
    digest = Digest::SHA256.hexdigest("oracle source")
    run = { "argv" => ["python.exe", oracle_argument || "REPO/#{relative}"], "exit" => 0,
            "stdin_sha256" => Digest::SHA256.hexdigest(""),
            "stdout_sha256" => Digest::SHA256.hexdigest("rows"),
            "stderr_sha256" => Digest::SHA256.hexdigest("") }
    { "rows" => complete_ruby_batch.fetch("rows"), "source_sha256" => { relative => digest },
      "runs" => [run], "artifact_sha256" => { "consumer" => "3" * 64 } }
  end

  def test_repo_relative_oracle_records_compare_across_checkout_roots
    first_root = File.join(Dir.tmpdir, "trusted-checkout-one")
    second_root = File.join(Dir.tmpdir, "trusted-checkout-two")
    first = portable_python_artifact(first_root)
    second = portable_python_artifact(second_root)
    assert_equal "identical", R.compare(first, second, "python")

    relative = "test/fixtures/ml50/dogfood/ruby/oracle.py"
    legacy_first = portable_python_artifact(first_root, oracle_argument: File.join(first_root, relative))
    legacy_second = portable_python_artifact(second_root, oracle_argument: File.join(second_root, relative))
    error = assert_raises(R::Rejection) { R.compare(legacy_first, legacy_second, "python") }
    assert_equal "observation_mismatch", error.message
    assert_equal "identical", R.compare(legacy_first, legacy_first.dup, "python")
  end

  def test_portable_repo_role_does_not_mask_other_arguments_sources_or_binary_digests
    first = portable_python_artifact("C:/trusted-one")
    fresh = portable_python_artifact("C:/trusted-two")
    altered_argv = Marshal.load(Marshal.dump(fresh))
    altered_argv.fetch("runs").first.fetch("argv").push("unexpected")
    error = assert_raises(R::Rejection) { R.compare(first, altered_argv, "python") }
    assert_equal "observation_mismatch", error.message

    altered_source = Marshal.load(Marshal.dump(first))
    altered_source.fetch("source_sha256")["test/fixtures/ml50/dogfood/ruby/oracle.py"] = "0" * 64
    error = assert_raises(R::Rejection) { R.compare(altered_source, fresh, "python") }
    assert_equal "source_digest_mismatch", error.message

    altered_binary = Marshal.load(Marshal.dump(first))
    altered_binary.fetch("artifact_sha256")["consumer"] = "4" * 64
    assert_equal "different_build_bytes_or_paths", R.compare(altered_binary, fresh, "python")
  end

  def test_rust_build_stderr_is_transient_but_consumer_stderr_is_bound
    rows = (0..3).flat_map { |role| (0..751).map { |amount| [role, amount, 0, 0, 0, 0] } }
    digest = ->(value) { Digest::SHA256.hexdigest(value) }
    build = { "argv" => ["cargo", "build", "--offline", "--locked", "--target-dir", "/WORK/target"],
              "exit" => 0, "stdin_sha256" => digest.call(""),
            "stdout_sha256" => digest.call(""), "stderr_sha256" => digest.call("timing /tmp/first") }
    consumer = { "argv" => ["/WORK/target/debug/consumer"], "exit" => 0,
                 "stdin_sha256" => digest.call("2 375\n"), "stdout_sha256" => digest.call("row"),
                 "stderr_sha256" => digest.call("") }
    fresh = { "rows" => rows, "runs" => [build, consumer],
              "artifact_sha256" => { "consumer" => "3" * 64 } }
    replay = Marshal.load(Marshal.dump(fresh))
    replay.fetch("runs").first["stderr_sha256"] = digest.call("timing /tmp/second")
    assert_equal "identical", R.compare(replay, fresh, "rust")

    replay.fetch("runs").last["stderr_sha256"] = digest.call("substituted diagnostic")
    error = assert_raises(R::Rejection) { R.compare(replay, fresh, "rust") }
    assert_equal "observation_mismatch", error.message
  end

  def test_invalid_local_input_is_never_echoed_as_a_counterexample
    malformed = { "generated" => [["PRIVATE_SENTINEL", 3, 1]] }
    error = assert_raises(R::Rejection) { R.compare(malformed, malformed, "ruby") }
    assert_equal "invalid_replay_domain", error.message
    assert_nil error.input
  end

  def complete_ruby_batch
    rows = (0..3).flat_map { |role| (0..751).map { |amount| [role, amount, 0, 0, 0, 0] } }
    rng = Random.new(125)
    generated = Array.new(4096) { rows.fetch(rng.rand(4) * 752 + rng.rand(752)) }
    { "rows" => rows, "generated" => generated, "seed" => 125 }
  end

  def test_equal_incomplete_or_corrupted_replays_are_not_evidence
    data = complete_ruby_batch
    assert_equal "generated_lean_compared", R.compare(data, data.dup, "ruby")
    rows = data.fetch("rows")
    calls = data.fetch("generated")
    [
      { "rows" => rows.drop(1) }, { "rows" => rows.take(3007) + [rows.first] },
      { "rows" => rows.reverse }, { "rows" => rows.map { |row| row.take(2) } },
      { "seed" => 126 }, { "generated" => calls.drop(1) }, { "generated" => calls.reverse },
      { "generated" => [calls.first.take(5) + [1]] + calls.drop(1) }
    ].each do |change|
      bad = data.merge(change)
      error = assert_raises(R::Rejection) { R.compare(bad, bad.dup, "ruby") }
      assert_equal "invalid_replay_domain", error.message
      assert_nil error.input
    end
  end

  def test_minimum_is_from_fresh_inputs_even_when_submission_changes_keys
    data = complete_ruby_batch
    rows = data.fetch("generated")
    submitted = rows.map(&:dup)
    submitted[0][2] = 1
    submitted[1][0, 2] = [0, 1]
    submitted[2][0] = 999
    error = assert_raises(R::Rejection) { R.compare(data.merge("generated" => submitted), data, "ruby") }
    assert_equal "decision_mismatch", error.message
    assert_equal rows.first(3).map { |row| row.take(2) }.min, error.input
  end

  %w[ruby python kotlin rust].each do |lang|
    define_method("test_#{lang}_replay") do
      Dir.mktmpdir do |dir|
        id = "W95.2.#{lang}"
        run = R.execute(id, dir).to_h
        folder = File.dirname(run.fetch("record"))
        pin = Digest::SHA256.file(run.fetch("record")).hexdigest
        args = [id, folder, pin, dir]
        verdict = R.check(*args)
        assert_equal "observations_reproduced", verdict.fetch(:result)
        refute verdict.fetch(:close_allowed)
        refute_equal run.fetch("record"), verdict.fetch(:replay)
        fresh = JSON.parse(File.binread(verdict.fetch(:replay)))
        data = JSON.parse(File.binread(run.fetch("artifact")))
        actual = JSON.parse(File.binread(fresh.fetch("artifact")))
        truncated = actual.merge("rows" => actual.fetch("rows").take(3007))
        error = assert_raises(R::Rejection) { R.compare(truncated, truncated.dup, lang) }
        assert_equal "invalid_replay_domain", error.message
        changed = data.fetch("rows").map(&:dup)
        changed.last[0] = 999
        error = assert_raises(R::Rejection) { R.compare(data.merge("rows" => changed), actual, lang) }
        assert_equal "decision_mismatch", error.message
        assert_equal [3, 751], error.input
        if lang == "ruby"
          assert_raises(ArgumentError) { R.compare(data.merge("generated" => []), actual, lang) }
          assert_equal 2, data.fetch("mutants").size
          data.fetch("mutants").each_with_index do |mutant, index|
            refute_empty mutant.fetch("generated_lean")
            missing = data.fetch("mutants").dup
            missing[index] = mutant.except("generated_lean")
            error = assert_raises(R::Rejection) { R.compare(data.merge("mutants" => missing), actual, lang) }
            assert_equal "observation_mismatch", error.message

            proof = mutant.fetch("generated_lean")
            other = data.fetch("mutants").fetch(1 - index).fetch("generated_lean").fetch("theorem")
            refute_equal proof.fetch("theorem"), other
            swapped = data.fetch("mutants").dup
            swapped[index] = mutant.merge("generated_lean" => proof.merge("theorem" => other))
            error = assert_raises(R::Rejection) { R.compare(data.merge("mutants" => swapped), actual, lang) }
            assert_equal "observation_mismatch", error.message
          end
        else
          assert_raises(ArgumentError) { R.compare(data.merge("rows" => []), actual, lang) }
          assert_raises(ArgumentError) { R.compare(data.merge("runs" => []), actual, lang) }
          runs = data.fetch("runs")
          lean = runs.fetch(1)
          assert_equal %w[lake env lean --run formal/ML50/DogfoodPolicy.lean], lean.fetch("argv")
          # Preserve all decisions and the independent oracle. Only the Lean receipt changes.
          [[], [lean.merge("stdout_sha256" => "0" * 64)], [lean.merge("exit" => 1)]].each do |replacement|
            changed = runs.dup
            changed[1, 1] = replacement
            error = assert_raises(R::Rejection) { R.compare(data.merge("runs" => changed), actual, lang) }
            assert_equal "observation_mismatch", error.message
          end
          data.fetch("runs").first["exit"] = 1
          assert_raises(ArgumentError) { R.compare(data, actual, lang) }
        end
        data = JSON.parse(File.binread(run.fetch("artifact")))
        sources = data.fetch("source_sha256")
        oracle = sources.keys.find { |name| name.end_with?("oracle.py") }
        refute_nil oracle
        sources[oracle] = "0" * 64
        assert_raises(ArgumentError) { R.compare(data, actual, lang) }
        original_log = File.binread(run.fetch("log"))
        File.binwrite(run.fetch("log"), "forged success")
        assert_raises(ArgumentError) { R.check(*args) }
        File.binwrite(run.fetch("log"), original_log)
        File.binwrite(run.fetch("artifact"), JSON.generate(data))
        assert_raises(ArgumentError) { R.check(*args) }
        run["artifact_sha256"] = Digest::SHA256.file(run.fetch("artifact")).hexdigest
        File.binwrite(run.fetch("record"), JSON.generate(run))
        assert_raises(ArgumentError) { R.check(*args) }
        run["exit"] = 1
        File.binwrite(run.fetch("record"), JSON.generate(run))
        assert_raises(ArgumentError) { R.check(id, folder, Digest::SHA256.file(run.fetch("record")).hexdigest, dir) }
      end
    end
  end
end
