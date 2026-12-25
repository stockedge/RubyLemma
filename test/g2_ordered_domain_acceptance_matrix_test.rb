# frozen_string_literal: true

require "json"
require "digest"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/g2_ordered_domain_acceptance_matrix"
require_relative "../tools/g2_real_runtime_probe"

class G2OrderedDomainAcceptanceMatrixTest < Minitest::Test
  V = RailsFormal::G2OrderedDomainAcceptanceMatrix
  ROOT = File.expand_path("..", __dir__)
  ARTIFACT = File.join(ROOT, "rails_formal", "evidence", "g2_ordered_domain_acceptance_matrix.json")
  PROBE = File.join(ROOT, "tools", "g2_real_runtime_probe.rb")
  WRITER = File.join(ROOT, "tools", "write_g2_ordered_domain_matrix.rb")

  def load_artifact
    JSON.parse(File.read(ARTIFACT, encoding: "utf-8"))
  end

  def deep_copy(value)
    JSON.parse(JSON.generate(value))
  end

  def valid_executed_observation
    domains = V::DOMAIN_ORDER.each_with_index.map do |domain, index|
      {
        "order_index" => index,
        "domain" => domain,
        "status" => "observed",
        "runtime_backend" => "test_runtime_backend",
        "used_database" => domain != "pure_calculation",
        "normal" => {
          "status" => "passed",
          "input" => { "case" => "normal" },
          "expected" => 1,
          "observed" => 1
        },
        "counterexample" => {
          "status" => "detected",
          "input" => { "case" => "mutant" },
          "expected" => 1,
          "observed" => 2,
          "mutant" => "test_mutant"
        },
        "unsupported" => {
          "status" => "unsupported",
          "input" => { "case" => "unsupported" },
          "reason" => "outside_modeled_domain",
          "counted_as_normal_pass" => false,
          "counted_as_counterexample" => false,
          "observed_token" => "unsupported"
        },
        "checks_passed" => true
      }
    end
    {
      "schema_version" => 1,
      "kind" => V::REAL_RUNTIME_OBSERVATION_KIND,
      "status" => "executed",
      "exit_code" => 0,
      "probe_exit_code" => 0,
      "probe_command" => ["ruby", "tools/g2_real_runtime_probe.rb"],
      "executed_command" => ["ruby", "tools/g2_real_runtime_probe.rb", "--child"],
      "executed_command_exit_code" => 0,
      "versions" => {
        "ruby" => "3.4.13",
        "rails" => "8.0.5.2",
        "activerecord" => "8.0.5.2",
        "activejob" => "8.0.5.2",
        "sqlite3_gem" => "2.6.0",
        "sqlite3_lib" => "3.49.1"
      },
      "rails_application_booted" => true,
      "native_extension" => {
        "name" => "sqlite3_native",
        "loaded" => true,
        "features" => ["sqlite3_native.so"]
      },
      "databases" => {
        "sqlite3" => { "executed" => true, "version" => "3.49.1" },
        "postgresql" => { "executed" => false, "status" => "blocked_missing_env" }
      },
      "quint" => {
        "executed" => false,
        "status" => "blocked_missing_runtime",
        "reason" => "quint executable not found"
      },
      "domains" => domains,
      "all_domain_checks_passed" => true
    }
  end

  def test_ordered_domain_matrix_covers_all_five_domains_with_normal_counterexample_unsupported_and_depth
    matrix = V.build_matrix
    assert_equal "deterministic_ruby_model_fixture", matrix["execution_kind"]
    assert_equal false, matrix.dig("runtime_claim", "real_rails_executed")
    assert_equal false, matrix.dig("runtime_claim", "real_db_executed")
    assert_equal false, matrix.dig("runtime_claim", "native_extension_executed")
    assert_equal false, matrix.dig("runtime_claim", "quint_executed")
    assert_equal "model_fixture_only", matrix.dig("runtime_claim", "evidence_level")
    refute matrix.key?("real_runtime_observation")
    assert V.validate_matrix!(matrix)

    expected_order = %w[pure_calculation auth_tenant join_duplicate_null update_rollback job_retry]
    assert_equal expected_order, matrix["domain_order"]
    assert_equal 5, matrix["domain_count"]
    assert_equal expected_order, matrix["domains"].map { |d| d["domain"] }

    matrix["domains"].each_with_index do |domain, index|
      assert_equal index, domain["order_index"]
      assert_equal "passed", domain.dig("normal", "status"), "#{domain['domain']} normal failed"
      assert_equal domain.dig("normal", "expected"), domain.dig("normal", "observed"),
                   "#{domain['domain']} normal expected/observed differ"
      assert_equal "detected", domain.dig("counterexample", "status"), "#{domain['domain']} counterexample missed"
      refute_equal domain.dig("counterexample", "expected"), domain.dig("counterexample", "observed")
      assert_equal "unsupported", domain.dig("unsupported", "status")
      refute_nil domain.dig("unsupported", "input")
      refute_empty domain.dig("unsupported", "reason").to_s
      assert_equal false, domain.dig("unsupported", "counted_as_normal_pass")
      assert_equal false, domain.dig("unsupported", "counted_as_counterexample")
      assert_equal "unsupported", domain.dig("unsupported", "observed_token")
      depth = domain.dig("finite_search", "search_depth")
      assert_kind_of Integer, depth
      assert_operator depth, :>, 0
      enumerated = domain.dig("finite_search", "enumerated_cases")
      assert_kind_of Integer, enumerated
      assert_operator enumerated, :>, 0
      assert_equal true, domain.dig("finite_search", "search_complete")
      assert_equal "deterministic_ruby_model_fixture", domain.dig("finite_search", "search_engine")
    end

    artifact = load_artifact
    assert V.validate_matrix!(artifact)
    assert_equal V::KIND, artifact["kind"]
    assert_equal matrix["domain_order"], artifact["domain_order"]
    assert_equal matrix["domains"], artifact["domains"]
    assert_equal matrix["limitations"], artifact["limitations"]
  end

  def test_job_retry_normal_counterexample_and_unsupported
    job = V.build_matrix["domains"].find { |d| d["domain"] == "job_retry" }
    refute_nil job

    normal = job["normal"]
    assert_equal "passed", normal["status"]
    assert_equal "modeled_idempotent_queue", normal.dig("input", "adapter")
    assert_equal 1, normal["expected"]
    assert_equal 1, normal["observed"]

    counterexample = job["counterexample"]
    assert_equal "detected", counterexample["status"]
    assert_equal 1, counterexample["expected"]
    assert_equal 2, counterexample["observed"]
    assert_includes counterexample["note"], "ignore_idempotency_key"

    unsupported = job["unsupported"]
    assert_equal "unsupported", unsupported["status"]
    assert_nil unsupported.dig("input", "idempotency_key")
    assert_equal false, unsupported["counted_as_normal_pass"]
    assert_equal false, unsupported["counted_as_counterexample"]

    assert_equal 3, job.dig("finite_search", "search_depth")
    assert_equal 3, job.dig("finite_search", "enumerated_cases")
    assert_equal true, job.dig("finite_search", "search_complete")
  end

  def test_matrix_limitations_disclaim_real_rails_db_and_quint
    matrix = V.build_matrix
    limitations = matrix["limitations"].join("\n").downcase
    assert_includes limitations, "no real rails"
    assert_includes limitations, "no sqlite/postgresql execution"
    assert_includes limitations, "bounded quint model checks finite contract examples"
    assert_includes limitations, "not a proof that the rails runtime refines the model"
  end

  def test_validator_rejects_unsupported_counted_as_pass_counterexample_or_malformed_rows
    base = V.build_matrix

    mutated = deep_copy(base)
    mutated["domains"][0]["unsupported"]["counted_as_normal_pass"] = true
    error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
    assert_match(/never be counted as normal pass/, error.message)

    mutated = deep_copy(base)
    mutated["domains"][1]["unsupported"]["counted_as_counterexample"] = true
    error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
    assert_match(/never be counted as counterexample/, error.message)

    mutated = deep_copy(base)
    mutated["domains"][2]["unsupported"]["status"] = "passed"
    error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
    assert_match(/must have status unsupported/, error.message)

    mutated = deep_copy(base)
    mutated["domains"][3]["unsupported"]["observed_token"] = "ok"
    error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
    assert_match(/observed_token must be unsupported/, error.message)

    mutated = deep_copy(base)
    mutated["domains"][4]["unsupported"]["reason"] = ""
    error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
    assert_match(/reason must be non-empty/, error.message)

    mutated = deep_copy(base)
    mutated["domains"][4].delete("unsupported")
    error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
    assert_match(/unsupported row missing/, error.message)

    mutated = deep_copy(base)
    mutated["domains"][1]["counterexample"]["status"] = "missed"
    error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
    assert_match(/counterexample must be detected/, error.message)

    mutated = deep_copy(base)
    mutated["domains"][1]["counterexample"]["observed"] = mutated["domains"][1]["counterexample"]["expected"]
    error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
    assert_match(/expected\/observed must differ/, error.message)

    mutated = deep_copy(base)
    mutated["domains"][3]["normal"]["status"] = "failed"
    error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
    assert_match(/normal row must be passed/, error.message)

    mutated = deep_copy(base)
    mutated["domains"][0]["finite_search"]["search_depth"] = 0
    error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
    assert_match(/search_depth must be a positive Integer/, error.message)
  end

  def test_attach_real_runtime_observation_derives_claims_and_keeps_blocked_or_failed_false
    base = V.build_matrix

    blocked = {
      "schema_version" => 1,
      "kind" => V::REAL_RUNTIME_OBSERVATION_KIND,
      "status" => "blocked",
      "exit_code" => 2,
      "reason" => "rails bundle unavailable in test",
      "attempted_runtimes" => []
    }
    attached_blocked = V.attach_real_runtime_observation(base, blocked)
    assert_equal V::EXECUTION_KIND, attached_blocked["execution_kind"]
    %w[real_rails_executed real_db_executed native_extension_executed quint_executed].each do |flag|
      assert_equal false, attached_blocked.dig("runtime_claim", flag), "#{flag} must stay false when blocked"
    end
    assert_equal V::EVIDENCE_LEVEL_BLOCKED, attached_blocked.dig("runtime_claim", "evidence_level")
    assert_equal "blocked", attached_blocked.dig("real_runtime_observation", "status")
    assert V.validate_matrix!(attached_blocked)

    failed = {
      "schema_version" => 1,
      "kind" => V::REAL_RUNTIME_OBSERVATION_KIND,
      "status" => "failed",
      "exit_code" => 1,
      "reason" => "observed counterexample missed"
    }
    attached_failed = V.attach_real_runtime_observation(base, failed)
    assert_equal V::EXECUTION_KIND, attached_failed["execution_kind"]
    %w[real_rails_executed real_db_executed native_extension_executed quint_executed].each do |flag|
      assert_equal false, attached_failed.dig("runtime_claim", flag), "#{flag} must stay false when failed"
    end
    assert_equal V::EVIDENCE_LEVEL_FAILED, attached_failed.dig("runtime_claim", "evidence_level")
    assert V.validate_matrix!(attached_failed)

    executed = V.attach_real_runtime_observation(base, valid_executed_observation)
    assert_equal V::EXECUTION_KIND_WITH_REAL_RUNTIME, executed["execution_kind"]
    assert_equal true, executed.dig("runtime_claim", "real_rails_executed")
    assert_equal true, executed.dig("runtime_claim", "real_db_executed")
    assert_equal true, executed.dig("runtime_claim", "native_extension_executed")
    assert_equal false, executed.dig("runtime_claim", "quint_executed")
    assert_equal V::EVIDENCE_LEVEL_REAL, executed.dig("runtime_claim", "evidence_level")
    assert V.validate_matrix!(executed)
  end

  def test_validator_rejects_overstated_or_inconsistent_runtime_evidence
    base = V.build_matrix
    %w[real_rails_executed real_db_executed native_extension_executed quint_executed].each do |flag|
      mutated = deep_copy(base)
      mutated["runtime_claim"][flag] = true
      error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
      assert_match(/requires real_runtime_observation evidence/, error.message)
    end

    valid_observation = valid_executed_observation
    attached = V.attach_real_runtime_observation(base, valid_observation)

    mutated = deep_copy(attached)
    mutated.delete("real_runtime_observation")
    error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
    assert_match(/requires real_runtime_observation evidence/, error.message)

    mutated = deep_copy(attached)
    mutated["real_runtime_observation"]["status"] = "blocked"
    error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
    assert_match(/requires status executed/, error.message)

    mutated = deep_copy(attached)
    mutated["real_runtime_observation"]["exit_code"] = 1
    error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
    assert_match(/requires zero exit codes/, error.message)

    mutated = deep_copy(attached)
    mutated["real_runtime_observation"]["executed_command"] = []
    error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
    assert_match(/non-empty executed_command command/, error.message)

    mutated = deep_copy(attached)
    mutated["real_runtime_observation"]["versions"].delete("rails")
    error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
    assert_match(/missing versions\.rails/, error.message)

    mutated = deep_copy(attached)
    mutated["real_runtime_observation"]["databases"]["sqlite3"]["executed"] = false
    error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
    assert_match(/sqlite3 database execution evidence/, error.message)

    mutated = deep_copy(attached)
    mutated["real_runtime_observation"]["native_extension"]["features"] = []
    error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
    assert_match(/native extension feature evidence/, error.message)

    mutated = deep_copy(attached)
    mutated["runtime_claim"]["quint_executed"] = true
    error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
    assert_match(/quint_executed requires successful G2 Apalache model-check evidence/, error.message)

    mutated = deep_copy(attached)
    mutated["real_runtime_observation"]["domains"][1]["used_database"] = false
    error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
    assert_match(/must record used_database=true/, error.message)

    mutated = deep_copy(attached)
    mutated["runtime_claim"]["evidence_level"] = V::EVIDENCE_LEVEL_MODEL_ONLY
    error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
    assert_match(/evidence_level/, error.message)

    mutated = deep_copy(attached)
    mutated["runtime_claim"]["real_rails_executed"] = false
    mutated["runtime_claim"]["real_db_executed"] = false
    mutated["runtime_claim"]["native_extension_executed"] = false
    mutated["runtime_claim"]["evidence_level"] = V::EVIDENCE_LEVEL_MODEL_ONLY
    mutated["execution_kind"] = V::EXECUTION_KIND
    error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
    assert_match(/cannot be attached while runtime_claim flags stay false/, error.message)

    mutated = deep_copy(attached)
    mutated["real_runtime_observation"]["domains"][0]["unsupported"]["counted_as_normal_pass"] = true
    error = assert_raises(V::ValidationError) { V.validate_matrix!(mutated) }
    assert_match(/never be counted as normal pass/, error.message)
  end

  def test_blocked_probe_and_writer_keep_claims_false_and_record_reason
    env = { "G2_REAL_RUNTIME_DISABLE" => "1" }
    stdout, stderr, status = Open3.capture3(env, RbConfig.ruby, PROBE, chdir: ROOT)
    assert_equal 2, status.exitstatus, "disabled probe must exit blocked: #{stderr}"
    observation = JSON.parse(stdout)
    assert_equal V::REAL_RUNTIME_OBSERVATION_KIND, observation["kind"]
    assert_equal "blocked", observation["status"]
    assert_includes observation["reason"], "G2_REAL_RUNTIME_DISABLE"
    assert_equal false, observation.dig("rails_application_booted")
    assert_equal false, observation.dig("native_extension", "loaded")

    attached = V.attach_real_runtime_observation(V.build_matrix, observation)
    %w[real_rails_executed real_db_executed native_extension_executed quint_executed].each do |flag|
      assert_equal false, attached.dig("runtime_claim", flag)
    end
    assert_equal V::EVIDENCE_LEVEL_BLOCKED, attached.dig("runtime_claim", "evidence_level")

    Dir.mktmpdir("g2-writer-blocked-") do |directory|
      output = File.join(directory, "g2_matrix.json")
      writer_stdout, writer_stderr, writer_status = Open3.capture3(
        env, RbConfig.ruby, WRITER, output, chdir: ROOT
      )
      assert writer_status.success?, "writer blocked path failed: #{writer_stdout}\n#{writer_stderr}"
      written = JSON.parse(File.read(output, encoding: "utf-8"))
      assert V.validate_matrix!(written)
      assert_equal V::EXECUTION_KIND, written["execution_kind"]
      %w[real_rails_executed real_db_executed native_extension_executed quint_executed].each do |flag|
        assert_equal false, written.dig("runtime_claim", flag)
      end
      assert_equal V::EVIDENCE_LEVEL_BLOCKED, written.dig("runtime_claim", "evidence_level")
      assert_equal "blocked", written.dig("real_runtime_observation", "status")
      assert_equal false, written.dig("real_runtime_observation", "all_domain_checks_passed")
      assert_includes writer_stdout, "REAL_RUNTIME=blocked"
    end
  end

  def test_quint_probe_checks_the_ordered_g2_domains_with_the_model_checker
    observation = G2RealRuntimeProbe.observe_quint

    assert_equal true, observation.fetch("executed"), JSON.pretty_generate(observation)
    assert_equal "executed", observation.fetch("status")
    assert_equal 0, observation.fetch("exit_code")
    assert_equal "apalache", observation.fetch("backend")
    assert_equal V::QUINT_MODEL_PATH, observation.fetch("model")
    assert_match(/\A[0-9a-f]{64}\z/, observation.fetch("model_sha256"))
    assert_equal V::DOMAIN_ORDER, observation.fetch("domains")
    assert_equal V::QUINT_INVARIANTS, observation.fetch("invariants")
    assert_equal V::QUINT_MAX_STEPS, observation.fetch("max_steps")
    assert_equal V::QUINT_COMMAND, observation.fetch("command").first
    assert_includes observation.fetch("command"), "verify"
    assert_includes observation.fetch("command"), V::QUINT_MODEL_PATH
    assert_match(/No violation found/, observation.fetch("summary"))
  end

  def test_quint_model_checker_rejects_a_mutated_discount_expectation
    source = File.read(File.join(ROOT, V::QUINT_MODEL_PATH), encoding: "utf-8")
    mutated = source.sub("totalRoundedNet(101, 10) == 90", "totalRoundedNet(101, 10) == 91")
    refute_equal source, mutated, "mutation must change the checked contract"

    Dir.mktmpdir("g2-quint-mutant-") do |directory|
      path = File.join(directory, "g2_ordered_domains_mutant.qnt")
      File.write(path, mutated)
      command = [
        V::QUINT_COMMAND, "verify", path,
        "--backend=#{V::QUINT_BACKEND}", "--invariants", *V::QUINT_INVARIANTS,
        "--max-steps=#{V::QUINT_MAX_STEPS}"
      ]
      stdout, stderr, status = Open3.capture3(*command, chdir: ROOT)
      output = [stdout, stderr].join("\n")
      refute status.success?, "mutated model unexpectedly passed:\n#{output}"
      assert_match(/violation|counterexample/i, output)
    end
  end

  def test_real_runtime_probe_is_honest_and_matches_evidence_when_executed
    stdout, stderr, status = Open3.capture3(RbConfig.ruby, PROBE, chdir: ROOT)
    observation = JSON.parse(stdout)
    assert_equal V::REAL_RUNTIME_OBSERVATION_KIND, observation["kind"]

    if observation["status"] == "executed"
      assert_equal 0, status.exitstatus, "executed probe must exit 0: #{stderr}"
      assert_equal 0, observation["exit_code"]
      assert_equal 0, observation["executed_command_exit_code"]
      assert_equal true, observation["all_domain_checks_passed"]
      assert_equal true, observation["rails_application_booted"]
      assert_equal true, observation.dig("native_extension", "loaded")
      refute_empty observation.dig("native_extension", "features")
      assert_equal true, observation.dig("databases", "sqlite3", "executed")
      refute_empty observation.dig("databases", "sqlite3", "version").to_s
      assert_equal V::DOMAIN_ORDER, observation["domains"].map { |domain| domain["domain"] }
      observation["domains"].each do |domain|
        assert_equal "observed", domain["status"]
        assert_equal true, domain["checks_passed"]
        assert_equal "passed", domain.dig("normal", "status")
        assert_equal "detected", domain.dig("counterexample", "status")
        assert_equal "unsupported", domain.dig("unsupported", "status")
        assert_equal false, domain.dig("unsupported", "counted_as_normal_pass")
        assert_equal false, domain.dig("unsupported", "counted_as_counterexample")
      end
      %w[ruby rails activerecord activejob sqlite3_gem sqlite3_lib].each do |key|
        refute_empty observation.dig("versions", key).to_s, "missing version #{key}"
      end
      assert_equal true, observation.dig("quint", "executed"),
                   "the G2 runtime probe must execute its declared Quint invariants"
      lean_trace = observation.dig("formal_checks", "update_rollback_runtime_trace")
      assert_equal "proved", lean_trace["status"]
      assert_equal 0, lean_trace["exit_code"]
      assert_includes lean_trace["theorem_names"], "G2UpdateRuntimeTrace.g2_runtime_all_rollback_traces"
      assert_equal 4, lean_trace["trace_count"]
      assert_equal Digest::SHA256.hexdigest(JSON.generate(observation.dig("domains", 3, "runtime_traces"))),
                   lean_trace["trace_sha256"]

      attached = V.attach_real_runtime_observation(V.build_matrix, observation)
      assert_equal true, attached.dig("runtime_claim", "real_rails_executed")
      assert_equal true, attached.dig("runtime_claim", "real_db_executed")
      assert_equal true, attached.dig("runtime_claim", "native_extension_executed")
      assert_equal true, attached.dig("runtime_claim", "quint_executed")
      assert V.validate_matrix!(attached)

      tampered_trace = deep_copy(attached)
      tampered_trace.dig("real_runtime_observation", "domains", 3, "runtime_traces", 3, "trace", "after_row")["used"] += 1
      error = assert_raises(V::ValidationError) { V.validate_matrix!(tampered_trace) }
      assert_match(/trace digest does not match/, error.message)
    else
      refute_equal 0, status.exitstatus, "blocked/failed probe must return nonzero"
      assert_includes %w[blocked failed], observation["status"]
      refute_empty observation["reason"].to_s
      attached = V.attach_real_runtime_observation(V.build_matrix, observation)
      %w[real_rails_executed real_db_executed native_extension_executed quint_executed].each do |flag|
        assert_equal false, attached.dig("runtime_claim", flag)
      end
      assert V.validate_matrix!(attached)
    end
  end

  def test_lean_runtime_trace_checker_proves_a_realizable_rollback_and_rejects_mutated_saved_row
    trace = {
      "before_row" => { "id" => 1, "used" => 1 },
      "changes" => { "used" => 3 },
      "after_row" => { "id" => 1, "used" => 1 },
      "restored_row" => { "id" => 1, "used" => 1 },
      "initial_row_count" => 1,
      "final_row_count" => 1,
      "transaction_error_observed" => true
    }
    domain = { "runtime_trace" => trace }

    proved = G2RealRuntimeProbe.verify_update_trace_with_lean(domain)
    assert_equal "proved", proved["status"], proved.inspect
    assert_equal 0, proved["exit_code"]
    assert_equal Digest::SHA256.hexdigest(JSON.generate([{ "case_id" => "single_trace", "trace" => trace }])),
                 proved["trace_sha256"]
    assert_includes proved["theorem_names"], "G2UpdateRuntimeTrace.g2_runtime_all_rollback_traces"

    mutated = Marshal.load(Marshal.dump(domain))
    mutated.dig("runtime_trace", "after_row")["used"] = 99
    refuted = G2RealRuntimeProbe.verify_update_trace_with_lean(mutated)
    assert_equal "failed", refuted["status"]
    refute_equal 0, refuted["exit_code"]
  end

  def test_artifact_runtime_observation_is_consistent_with_locked_bundle_and_claims
    artifact = load_artifact
    assert V.validate_matrix!(artifact)
    observation = artifact["real_runtime_observation"]
    refute_nil observation, "artifact must include an explicit real_runtime_observation (executed or blocked)"
    assert_equal V::REAL_RUNTIME_OBSERVATION_KIND, observation["kind"]
    claim = artifact["runtime_claim"]

    assert_equal true, claim["quint_executed"],
                 "the G2 evidence must include successful execution of its Quint model"
    assert_equal Digest::SHA256.file(File.join(ROOT, V::QUINT_MODEL_PATH)).hexdigest,
                 observation.dig("quint", "model_sha256")

    if observation["status"] == "executed"
      assert_equal 0, observation["exit_code"]
      assert_equal 0, observation["executed_command_exit_code"]
      assert_equal 0, observation["probe_exit_code"] if observation.key?("probe_exit_code")
      assert_equal V::EXECUTION_KIND_WITH_REAL_RUNTIME, artifact["execution_kind"]
      assert_equal V::EVIDENCE_LEVEL_REAL, claim["evidence_level"]
      assert_equal true, claim["real_rails_executed"]
      assert_equal true, claim["real_db_executed"]
      assert_equal true, claim["native_extension_executed"]
      assert_equal true, observation["rails_application_booted"]
      refute_empty observation["probe_command"]
      refute_empty observation["executed_command"]

      lock = File.read(File.join(ROOT, "rails_example", "Gemfile.lock"), encoding: "utf-8")
      expected_rails = lock[/^    rails \(([^)]+)\)$/, 1]
      expected_active_record = lock[/^    activerecord \(([^)]+)\)$/, 1]
      expected_active_job = lock[/^    activejob \(([^)]+)\)$/, 1]
      expected_sqlite3 = lock[/^    sqlite3 \(([^)]+)\)$/, 1]
      refute_nil expected_rails
      refute_nil expected_active_record
      refute_nil expected_active_job
      refute_nil expected_sqlite3
      assert_equal expected_rails, observation.dig("versions", "rails")
      assert_equal expected_active_record, observation.dig("versions", "activerecord")
      assert_equal expected_active_job, observation.dig("versions", "activejob")
      assert_equal expected_sqlite3, observation.dig("versions", "sqlite3_gem")
      assert_includes lock, "ruby #{observation.dig('versions', 'ruby')}"

      assert_equal true, observation.dig("databases", "sqlite3", "executed")
      assert_equal false, observation.dig("databases", "postgresql", "executed"),
                   "SQLite evidence must not be promoted to PostgreSQL execution"
      assert_equal true, observation.dig("native_extension", "loaded")
      refute_empty observation.dig("native_extension", "features")
      assert_equal V::DOMAIN_ORDER, observation["domains"].map { |domain| domain["domain"] }
      lean_trace = observation.dig("formal_checks", "update_rollback_runtime_trace")
      assert_equal "proved", lean_trace["status"]
      assert_equal Digest::SHA256.file(File.join(ROOT, "Rails/PersistedUpdate.lean")).hexdigest,
                   lean_trace["model_sha256"]
      observation["domains"].each do |domain|
        assert_equal "observed", domain["status"]
        assert_equal true, domain["checks_passed"]
      end
    else
      assert_includes %w[blocked failed], observation["status"]
      assert_equal V::EXECUTION_KIND, artifact["execution_kind"]
      %w[real_rails_executed real_db_executed native_extension_executed quint_executed].each do |flag|
        assert_equal false, claim[flag]
      end
      refute_empty observation["reason"].to_s
    end
  end
end
