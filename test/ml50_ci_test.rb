# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require "fileutils"
require_relative "../lib/rails_formal/ml50_ci"
require_relative "support/ml50_ci_fixture"

class ML50CITest < Minitest::Test
  C = RailsFormal::ML50CI
  ROOT = File.expand_path("..", __dir__)

  def setup
    @root = Dir.mktmpdir("ml50-ci")
    @plan = ML50CIFixture.plan
  end

  def teardown
    FileUtils.remove_entry(@root) if @root && Dir.exist?(@root)
  end

  def copy(document)
    JSON.parse(JSON.generate(document))
  end

  def release_pair
    cold = ML50CIFixture.run(@root, @plan, mode: "miss")
    warm = ML50CIFixture.run(@root, @plan, mode: "hit")
    yield cold, warm if block_given?
    C.release_gate(plan: @plan, root: @root, run: warm, cold: cold, warm: warm, sbom: ML50CIFixture.sbom)
  end

  def test_reproduction_binds_step_results_and_cache_outputs
    report = release_pair { |cold, _| cold["jobs"].first["steps"].first["conclusion"] = "skipped" }
    assert_equal "failed", report["status"]
    assert_includes report["blockers"].map { |b| b["kind"] }, "reproduction_unbound"
    report = release_pair { |cold, _| cold["cache"]["outputs"] = cold["jobs"].last["artifacts"] }
    assert_equal "failed", report["status"]
    assert_includes report["blockers"].map { |b| b["kind"] }, "reproduction_unbound"
  end

  def test_plan_row_and_toolchain_source_changes_invalidate_cached_evidence
    %w[profile platform toolchain_ids source].each do |key|
      current = copy(@plan)
      case key
      when "source" then current["toolchains"].first["source"] = "another distribution"
      when "toolchain_ids" then current["matrix"].first[key] = ["ruby"]
      else current["matrix"].first[key] = "new-#{key}"
      end
      change = C.cache_invalidation_report(
        plan: current, previous_plan: @plan, row: current["matrix"].first,
        previous_source_digest: "a" * 64, current_source_digest: "a" * 64,
        previous_contract_digest: "b" * 64, current_contract_digest: "b" * 64
      )
      assert_equal "invalidated", change["status"], key
      refute_empty change["reasons"]
    end
  end

  def test_identical_but_incomplete_runs_cannot_release
    mutations = [
      ->(r) { r["jobs"].first["steps"].clear },
      ->(r) { r["cache"]["outputs"].clear },
      ->(r) { r["cache"]["outputs"] *= 2 },
      ->(r) { r["matrix"] = r["matrix"].merge("toolchain_ids" => []) },
      ->(r) { r["profile"] = "unplanned" },
      ->(r) { r["artifacts"] << { "path" => "missing", "sha256" => "f" * 64 } },
      lambda do |r|
        first, second = r["jobs"]
        first["artifacts"], second["artifacts"] = second["artifacts"], first["artifacts"]
      end
    ]
    mutations.each_with_index do |mutation, index|
      report = release_pair { |cold, warm| [cold, warm].each(&mutation) }
      assert_equal "failed", report["status"], "mutation #{index}"
      refute_empty report["blockers"]
    end
    assert_raises(C::InvalidPlan) { C.reproducibility_report(cold: {}, warm: {}) }
  end

  def test_rehashed_release_artifacts_are_scanned_and_bound
    ML50CIFixture.write_artifacts(@root, @plan)
    path = File.join(@root, "ml50/evidence/ruby.json")
    marker = "ghp_" + "A" * 36
    File.binwrite(path, JSON.generate("output" => marker))
    report = release_pair
    assert_equal "failed", report["status"]
    assert_equal "failed", report.dig("secret_scan", "status")
    refute_includes JSON.generate(report), marker
    File.binwrite(path, "{}")
    File.binwrite(File.join(@root, "ml50/evidence/sbom.json"), JSON.generate(ML50CIFixture.sbom(version: "9.0.0")))
    assert_includes release_pair["blockers"].map { |b| b["kind"] }, "sbom_unbound"
    assert_equal "failed", C.scan_secrets["status"]
    assert_equal "failed", C.scan_secrets(texts: [" "])["status"]
  end

  def test_artifact_paths_reject_aliases
    ML50CIFixture.write_artifacts(@root, @plan)
    assert C.artifact_path(@root, "ml50/evidence/ruby.json")
    %w[ml50/./evidence/ruby.json ml50//evidence/ruby.json ml50/evidence/../evidence/ruby.json].each do |path|
      assert_nil C.artifact_path(@root, path)
    end
  end

  def test_checked_in_sbom_passes_the_declared_license_policy
    plan = C.plan_file(File.join(ROOT, "ml50/ci_plan.json"))
    sbom = C.run_file(File.join(ROOT, "ml50/sbom.spdx.json"))
    policy = plan.fetch("sbom_policy").merge(
      "allow" => plan.fetch("license_policy").fetch("allow"),
      "deny" => plan.fetch("license_policy").fetch("deny")
    )
    report = C.scan_sbom(sbom: sbom, policy: policy)

    assert_equal "passed", report.fetch("status"), report.fetch("blockers").inspect
    assert_equal 6, report.fetch("component_count")
  end

  def test_checked_in_plan_is_valid_and_pins_toolchains_matrix_cache_and_scans
    plan = C.plan_file(File.join(ROOT, "ml50/ci_plan.json"))
    report = C.check_plan(plan)

    assert report.fetch("ok"), report.inspect
    assert_equal "valid", report.fetch("status")
    assert_equal 8, report.fetch("matrix_count")
    assert_equal 6, report.fetch("toolchain_count")
    assert_equal %w[license sbom secret], report.fetch("scans")
    assert_equal "ml50-evidence-v1", report.dig("cache", "namespace")
    assert report.fetch("required_jobs").include?("assurance-release")
  end

  def test_plan_without_a_required_scan_is_rejected
    plan = copy(@plan)
    plan["release_gate"]["scans"].delete_if { |scan| scan["id"] == "secret" }
    report = C.validate_plan!(plan)

    refute report.fetch("ok")
    assert(report.fetch("blockers").any? { |blocker| blocker.include?("missing secret") })
  end

  def test_cache_key_is_deterministic_and_invalidates_on_dependency_changes
    row = @plan.fetch("matrix").first
    base = C.cache_key(
      plan: @plan, row: row, source_digest: "b" * 64, contract_digest: "c" * 64
    )
    assert_equal base, C.cache_key(
      plan: @plan, row: row, source_digest: "b" * 64, contract_digest: "c" * 64
    )

    source_changed = C.cache_invalidation_report(
      plan: @plan, previous_plan: @plan, row: row,
      previous_source_digest: "b" * 64, previous_contract_digest: "c" * 64,
      current_source_digest: "d" * 64, current_contract_digest: "c" * 64
    )
    assert_equal "invalidated", source_changed.fetch("status")
    assert_includes source_changed.fetch("reasons"), "source digest changed"

    contract_changed = C.cache_invalidation_report(
      plan: @plan, previous_plan: @plan, row: row,
      previous_source_digest: "b" * 64, previous_contract_digest: "c" * 64,
      current_source_digest: "b" * 64, current_contract_digest: "a" * 64
    )
    assert_equal "invalidated", contract_changed.fetch("status")
    assert_includes contract_changed.fetch("reasons"), "contract digest changed"

    forked = copy(@plan)
    forked["toolchains"].first["pin_sha256"] = "9" * 64
    toolchain_changed = C.cache_invalidation_report(
      plan: forked, previous_plan: @plan, row: row,
      previous_source_digest: "b" * 64, previous_contract_digest: "c" * 64,
      current_source_digest: "b" * 64, current_contract_digest: "c" * 64
    )
    assert_equal "invalidated", toolchain_changed.fetch("status")
    assert_includes toolchain_changed.fetch("reasons"), "toolchain pins changed"

    profile_changed = C.cache_invalidation_report(
      plan: @plan, previous_plan: @plan, row: row,
      previous_source_digest: "b" * 64, previous_contract_digest: "c" * 64,
      previous_profile: "ml50-p0", current_profile: "ml50-p1",
      current_source_digest: "b" * 64, current_contract_digest: "c" * 64
    )
    assert_equal "invalidated", profile_changed.fetch("status")

    unrelated = copy(@plan)
    unrelated["jobs"].first["timeout_minutes"] = 999
    reusable = C.cache_invalidation_report(
      plan: unrelated, previous_plan: @plan, row: row,
      previous_source_digest: "b" * 64, previous_contract_digest: "c" * 64,
      current_source_digest: "b" * 64, current_contract_digest: "c" * 64
    )
    assert_equal "reusable", reusable.fetch("status")
  end

  def test_cold_miss_and_warm_hit_reproduce_the_same_evidence
    cold = ML50CIFixture.run(@root, @plan, mode: "miss")
    warm = ML50CIFixture.run(@root, @plan, mode: "hit")
    report = C.reproducibility_report(cold: cold, warm: warm)

    assert_equal "reproduced", report.fetch("status"), report.fetch("blockers").inspect
    assert_equal report.fetch("cold_digest"), report.fetch("warm_digest")

    tampered = copy(warm)
    tampered["jobs"].first["artifacts"].first["sha256"] = "0" * 64
    failure = C.reproducibility_report(cold: cold, warm: tampered)
    assert_equal "failed", failure.fetch("status")
    assert(failure.fetch("blockers").any? { |blocker| blocker["kind"] == "reproducibility_mismatch" })
  end

  def test_cold_and_warm_runs_with_different_source_digests_are_not_reproducible
    cold = ML50CIFixture.run(@root, @plan, mode: "miss", source_digest: "b" * 64)
    warm = ML50CIFixture.run(@root, @plan, mode: "hit", source_digest: "d" * 64)
    report = C.reproducibility_report(cold: cold, warm: warm)

    assert_equal "failed", report.fetch("status")
    assert(report.fetch("blockers").any? do |blocker|
      blocker["kind"] == "reproducibility_mismatch" && blocker["reason"].include?("cache keys differ")
    end)

    gate = C.release_gate(
      plan: @plan, run: warm, root: @root, cold: cold, warm: warm,
      sbom: ML50CIFixture.sbom
    )
    assert_equal "failed", gate.fetch("status")
    assert(gate.fetch("blockers").any? { |blocker| blocker["kind"] == "reproducibility_mismatch" })
  end

  def test_matching_cache_runs_cannot_certify_an_unrelated_release
    cold = ML50CIFixture.run(@root, @plan, mode: "miss")
    warm = ML50CIFixture.run(@root, @plan, mode: "hit")
    release = ML50CIFixture.run(@root, @plan, mode: "hit", source_digest: "d" * 64)
    gate = C.release_gate(plan: @plan, run: release, root: @root, cold: cold, warm: warm,
                          sbom: ML50CIFixture.sbom)
    assert_equal "failed", gate.fetch("status")
    assert gate.fetch("blockers").any? { |b| b["kind"] == "reproduction_unbound" }
  end

  def matrix_record(mode)
    record = ML50CIFixture.run(@root, @plan, mode: mode)
    record["toolchain"] = @plan["toolchains"].to_h { |tool| [tool["id"], tool["version"]] }
    producers = {}
    @plan["jobs"].zip(record["jobs"]).each do |job, observed|
      next unless job["matrix"]&.any?
      observed["steps"] = job["matrix"].map do |id|
        producers[id] = observed["artifacts"]
        { "name" => "verify #{id}", "matrix_id" => id, "conclusion" => "success" }
      end
    end
    record["additional_rows"] = @plan["matrix"].drop(1).map do |row|
      key = C.cache_key(plan: @plan, row: row, source_digest: record["source_digest"],
                        contract_digest: record["contract_digest"])
      { "matrix" => copy(row), "cache" => copy(record["cache"]).merge("key" => key, "outputs" => copy(producers.fetch(row["id"]))) }
    end
    record
  end

  def test_secret_scan_includes_additional_cache_outputs
    cold = matrix_record("miss")
    warm = matrix_record("hit")
    path = "ml50/evidence/other.json"
    file = File.join(@root, path)
    FileUtils.mkdir_p(File.dirname(file))
    marker = "ghp_" + "A" * 36
    File.binwrite(file, marker)
    [cold, warm].each do |record|
      record["additional_rows"].first["cache"]["outputs"] << { "path" => path, "sha256" => C.digest_file(file) }
    end
    report = C.release_gate(plan: @plan, root: @root, run: warm, cold: cold, warm: warm, sbom: ML50CIFixture.sbom)
    assert_equal "failed", report.dig("secret_scan", "status")
    refute_includes JSON.generate(report), marker
  end

  def test_repository_plan_needs_eight_distinct_reproduced_rows
    @plan = C.plan_file(File.join(ROOT, "ml50/ci_plan.json"))
    cold = matrix_record("miss")
    warm = matrix_record("hit")
    args = { plan: @plan, run: warm, cold: cold, warm: warm, root: @root }
    digests = C.release_matrix!(**args)
    assert_equal 8, digests.values.uniq.size
    assert_equal @plan["matrix"].map { |row| row["id"] }.sort, digests.keys.sort
    assert_equal "reproduced", C.reproducibility_report(cold: cold, warm: warm)["status"]
    warm["additional_rows"].last["cache"]["mode"] = "miss"
    assert_equal "failed", C.reproducibility_report(cold: cold, warm: warm)["status"]
    warm["additional_rows"].pop
    assert_equal "failed", C.reproducibility_report(cold: cold, warm: warm)["status"]
    cold["additional_rows"].pop
    assert_match(/missing required release rows/, assert_raises(C::InvalidPlan) { C.release_matrix!(**args) }.message)
  end

  def test_release_requires_reproduction_for_every_direction
    [
      ->(r) { r.delete("additional_rows") },
      ->(r) { r["additional_rows"] *= 2 },
      ->(r) { r["additional_rows"].first["cache"]["mode"] = "miss" },
      ->(r) { r["additional_rows"].first["cache"]["key"] = r["cache"]["key"] },
      ->(r) { r["additional_rows"].first["cache"]["outputs"] = r["jobs"].last["artifacts"] },
      ->(r) { r["jobs"].first["steps"].last.delete("matrix_id") },
      ->(r) { r["jobs"].first["steps"].last["name"] = r["jobs"].first["steps"].first["name"] }
    ].each do |mutate|
      cold = matrix_record("miss")
      warm = matrix_record("hit")
      mutate.call(warm)
      report = C.release_gate(plan: @plan, root: @root, run: warm, cold: cold, warm: warm, sbom: ML50CIFixture.sbom)
      refute report["ok"]
      refute_includes report["blockers"].map { |b| b["kind"] }, "ci_attestation"
    end
  end

  def test_clean_cold_warm_release_gate_passes
    key = OpenSSL::PKey.generate_key("ED25519")
    policy = { "runners" => [{ "id" => "fixture", "public_key" => key.public_to_pem,
                               "allowed_evidence_kinds" => ["run"] }],
               "hosted_ci" => { "provider" => "github_actions", "repository" => "stockedge/lean-ruby-transpiler",
                                "allowed_run_ids" => [] } }
    { "rails_formal/assurance/trusted_runners.json" => policy, "ml50/ci_plan.json" => @plan,
      "ml50/evidence_contracts.json" => {} }.each do |path, doc|
      FileUtils.mkdir_p(File.dirname(File.join(@root, path)))
      File.write(File.join(@root, path), JSON.generate(doc))
    end
    git = lambda do |*args|
      out, err, status = Open3.capture3("git", "-c", "user.name=Fixture", "-c",
        "user.email=fixture@example.invalid", *args, chdir: @root)
      raise err unless status.success?
      out.strip
    end
    git.call("init", "-q")
    git.call("add", ".")
    git.call("commit", "-qm", "test policy")
    head = git.call("rev-parse", "HEAD")
    policy["hosted_ci"]["allowed_run_ids"] = %w[123 124]
    File.write(File.join(@root, "rails_formal/assurance/trusted_runners.json"), JSON.generate(policy))
    git.call("commit", "-qam", "approve only the two run IDs")
    approval = git.call("rev-parse", "HEAD")
    assert RailsFormal::ML50HostedCI.approval_only?(@root, approval, head, policy, %w[123 124])
    altered = copy(policy)
    altered["runners"].first["allowed_evidence_kinds"] << "proof"
    refute RailsFormal::ML50HostedCI.approval_only?(@root, approval, head, altered, %w[123 124])
    cold = matrix_record("miss")
    warm = matrix_record("hit")
    cold.merge!("commit" => head, "run_id" => "123", "run_attempt" => 1)
    warm.merge!("commit" => head, "run_id" => "124", "run_attempt" => 1)
    inputs = C.committed_inputs(@root, head)
    assert_equal Digest::SHA256.hexdigest("{}"), inputs["contract_digest"]
    refute_equal inputs["source_digest"], C.committed_inputs(@root, approval)["source_digest"]
    [cold, warm].each do |record|
      record.merge!(inputs)
      [record, *record["additional_rows"]].each do |row|
        row["cache"]["key"] = C.cache_key(plan: @plan, row: row["matrix"], **inputs.transform_keys(&:to_sym))
      end
    end
    records = { plan: @plan, run: warm, cold: cold, warm: warm, sbom: ML50CIFixture.sbom }
    unsigned = C.release_gate(**records, root: @root)
    refute unsigned.fetch("ok")
    assert_equal ["ci_attestation"], unsigned.fetch("blockers").map { |b| b.fetch("kind") }
    payload = C.release_payload(**records, runner_id: "fixture")
    signature = key.sign(nil, JSON.generate(RailsFormal::Assurance.deep_sort(payload)))
    signed = { "runner_id" => "fixture", "payload" => payload, "signature" => Base64.strict_encode64(signature) }
    gate = ->(proof) { C.release_gate(**records, root: @root, attestation: proof) }
    inputs.each_key do |field|
      stale = records.transform_values { |value| copy(value) }
      stale[:warm][field] = "a" * 64
      changed = C.release_payload(**stale, runner_id: "fixture")
      proof = signed.merge("payload" => changed, "signature" => Base64.strict_encode64(
        key.sign(nil, JSON.generate(RailsFormal::Assurance.deep_sort(changed)))))
      assert_match(/#{field} differs/, assert_raises(C::InvalidPlan) do
        C.verify_ci_attestation!(root: @root, attestation: proof, **stale)
      end.message)
    end
    responses = {}
    [cold, warm].each do |record|
      id = record.fetch("run_id").to_i
      path = "repos/stockedge/lean-ruby-transpiler/actions/runs/#{id}"
      success = { "status" => "completed", "conclusion" => "success" }
      identity = success.merge("head_sha" => head, "run_attempt" => 1)
      responses[path] = identity.merge("id" => id, "repository" => { "full_name" => "stockedge/lean-ruby-transpiler" })
      jobs = record["jobs"].each_with_index.map do |job, index|
        identity.merge("id" => index + 1, "run_id" => id, "name" => job["id"],
                       "steps" => job.fetch("steps").map { |s| success.merge("name" => s.fetch("name")) })
      end
      responses["#{path}/attempts/1/jobs?per_page=100&page=1"] = { "total_count" => jobs.length, "jobs" => jobs }
    end
    fixture = File.join(@root, "github.rb")
    File.write(fixture, <<~RUBY)
      require_relative "#{ROOT}/lib/rails_formal/ml50_hosted_ci"
      module RailsFormal::ML50HostedCI
        def self.fetch(path)
          JSON.parse(File.read(File.join(__dir__, "responses.json"))).fetch(path)
        end
      end
    RUBY
    File.write(File.join(@root, "responses.json"), JSON.generate(responses))
    args = [RbConfig.ruby, "-r#{fixture}", "scripts/check_ml50_ci_plan.rb", "--root", @root]
    records.merge(attestation: signed).each do |name, doc|
      path = File.join(@root, "#{name}.json")
      File.write(path, JSON.generate(doc))
      args.concat(["--#{name}", path])
    end
    out, err, status = Open3.capture3(*args, chdir: ROOT)
    assert status.success?, err
    report = JSON.parse(out)
    assert report.fetch("authenticated")
    assert_equal %w[ruby-m2s ruby-s2m], report.fetch("matrix_evidence").keys.sort
    assert_equal 2, report.fetch("matrix_evidence").values.uniq.length
    path = "repos/stockedge/lean-ruby-transpiler/actions/runs/123"
    page = "#{path}/attempts/1/jobs?per_page=100&page=1"
    reads = 0
    rerun = lambda do |url|
      reads += 1 if url == path
      reads > 1 ? responses.fetch(url).merge("run_attempt" => 2) : responses.fetch(url)
    end
    assert_match(/changed during verification/, assert_raises(ArgumentError) do
      RailsFormal::ML50HostedCI.verify!([cold], policy["hosted_ci"]["repository"], fetcher: rerun)
    end.message)
    [
      ->(data) { data[path]["head_sha"] = "b" * 40 },
      ->(data) { data[path]["run_attempt"] = 2 },
      ->(data) { data[path]["conclusion"] = "failure" },
      ->(data) { data[page]["total_count"] += 1 },
      ->(data) { data[page]["jobs"].first["name"] = "other" },
      ->(data) { data[page]["jobs"].first["steps"].first["conclusion"] = "skipped" }
    ].each do |mutate|
      data = copy(responses)
      mutate.call(data)
      assert_raises(ArgumentError) do
        RailsFormal::ML50HostedCI.verify!([cold, warm], policy["hosted_ci"]["repository"], fetcher: data.method(:fetch))
      end
    end
    out, _, status = Open3.capture3(*args[0...-2], chdir: ROOT)
    refute status.success?
    refute JSON.parse(out).fetch("authenticated")
    refute gate.call(signed.merge("signature" => Base64.strict_encode64("wrong"))).fetch("ok")
    cold["run_id"] = "124"
    refute gate.call(signed).fetch("ok")
    cold["run_id"] = "125"
    assert_match(/unapproved hosted/, gate.call(signed)["blockers"].last["reason"])
    cold["run_id"] = "123"
    git.call("commit", "--allow-empty", "-qm", "advance HEAD")
    assert_match(/full Git HEAD/, gate.call(signed)["blockers"].last["reason"])

    assert_equal "passed", report.fetch("status"), report.fetch("blockers").inspect
    assert_equal "hit", report.dig("cache", "status")
    assert_equal "reproduced", report.dig("reproducibility", "status")
    assert_equal "passed", report.dig("sbom", "status")
    assert_equal "passed", report.dig("secret_scan", "status")

    missing = C.release_gate(plan: @plan, run: warm, root: @root, sbom: ML50CIFixture.sbom)
    assert_equal "failed", missing.fetch("status")
    assert(missing.fetch("blockers").any? { |blocker| blocker["kind"] == "reproducibility_missing" })
  end

  def test_skipped_required_job_and_step_fail_the_release_gate
    cold = ML50CIFixture.run(@root, @plan, mode: "miss", skip_job: "license-scan")
    skipped = ML50CIFixture.run(@root, @plan, mode: "hit", skip_job: "license-scan")
    report = C.release_gate(
      plan: @plan, run: skipped, root: @root, cold: cold, warm: skipped,
      sbom: ML50CIFixture.sbom
    )

    assert_equal "failed", report.fetch("status")
    assert(report.fetch("blockers").any? { |blocker| blocker["kind"] == "required_job_failed" })
    assert(report.fetch("blockers").any? { |blocker| blocker["kind"] == "scan_job_failed" })

    missing = copy(skipped)
    missing["jobs"].delete_if { |job| job["id"] == "reproducibility" }
    report = C.release_gate(
      plan: @plan, run: missing, root: @root, cold: cold, warm: missing,
      sbom: ML50CIFixture.sbom
    )
    assert_equal "failed", report.fetch("status")
    assert(report.fetch("blockers").any? { |blocker| blocker["kind"] == "required_job_missing" })
  end

  def test_tampered_required_artifact_fails_the_release_gate
    cold = ML50CIFixture.run(@root, @plan, mode: "miss")
    run = ML50CIFixture.run(@root, @plan, mode: "hit")
    File.write(File.join(@root, "ml50/evidence/license.json"), "tampered\n", encoding: "utf-8")
    report = C.release_gate(
      plan: @plan, run: run, root: @root, cold: cold, warm: run,
      sbom: ML50CIFixture.sbom
    )

    assert_equal "failed", report.fetch("status")
    assert(report.fetch("blockers").any? do |blocker|
      blocker["kind"] == "run_schema" && blocker["reason"].include?("tampered")
    end)
  end

  def test_cache_poisoning_and_a_wrong_cache_key_fail
    run = ML50CIFixture.run(@root, @plan, mode: "hit")
    entry = run.fetch("cache").merge("kind" => C::CACHE_ENTRY_KIND, "schema_version" => 1)
    expected = C.cache_key(
      plan: @plan, row: @plan.fetch("matrix").first,
      source_digest: ML50CIFixture::SOURCE_DIGEST, contract_digest: ML50CIFixture::CONTRACT_DIGEST
    )
    good = C.cache_entry_check(
      plan: @plan, entry: entry, row: @plan.fetch("matrix").first,
      source_digest: ML50CIFixture::SOURCE_DIGEST, contract_digest: ML50CIFixture::CONTRACT_DIGEST,
      root: @root
    )
    assert_equal "hit", good.fetch("status")
    assert_equal expected, good.fetch("expected_key")

    File.write(File.join(@root, "ml50/evidence/ruby.json"), "poisoned\n", encoding: "utf-8")
    poisoned = C.cache_entry_check(
      plan: @plan, entry: entry, row: @plan.fetch("matrix").first,
      source_digest: ML50CIFixture::SOURCE_DIGEST, contract_digest: ML50CIFixture::CONTRACT_DIGEST,
      root: @root
    )
    assert_equal "failed", poisoned.fetch("status")
    assert(poisoned.fetch("blockers").any? { |blocker| blocker["kind"] == "cache_poisoned" })

    wrong_key = copy(run)
    wrong_key["cache"]["key"] = "0" * 64
    # The previous check deliberately poisoned a file. Restore a clean
    # checkout so this assertion isolates the cache-key failure.
    FileUtils.remove_entry(@root)
    FileUtils.mkdir_p(@root)
    cold = ML50CIFixture.run(@root, @plan, mode: "miss")
    wrong_key = ML50CIFixture.run(@root, @plan, mode: "hit")
    wrong_key["cache"]["key"] = "0" * 64
    report = C.release_gate(
      plan: @plan, run: wrong_key, root: @root, cold: cold, warm: wrong_key,
      sbom: ML50CIFixture.sbom
    )
    assert_equal "failed", report.fetch("status")
    assert(report.fetch("blockers").any? do |blocker|
      blocker["kind"] == "run_schema" && blocker["reason"].include?("cache key")
    end)
  end

  def test_secret_leak_and_disallowed_license_fail_closed
    cold = ML50CIFixture.run(@root, @plan, mode: "miss")
    run = ML50CIFixture.run(@root, @plan, mode: "hit")
    leaked = C.release_gate(
      plan: @plan, run: run, root: @root, cold: cold, warm: run,
      sbom: ML50CIFixture.sbom,
      secret_texts: ["deploy token ghp_ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"]
    )
    assert_equal "failed", leaked.fetch("status")
    assert(leaked.fetch("blockers").any? { |blocker| blocker["kind"] == "secret_leak" })

    denied = C.release_gate(
      plan: @plan, run: run, root: @root, cold: cold, warm: run,
      sbom: ML50CIFixture.sbom(license: "GPL-3.0-only")
    )
    assert_equal "failed", denied.fetch("status")
    assert(denied.fetch("blockers").any? { |blocker| blocker["kind"] == "license_denied" })

    unknown = C.scan_sbom(
      sbom: ML50CIFixture.sbom(license: "Proprietary"),
      policy: @plan.fetch("sbom_policy").merge(@plan.fetch("license_policy"))
    )
    assert_equal "failed", unknown.fetch("status")
    assert(unknown.fetch("blockers").any? { |blocker| blocker["kind"] == "license_unapproved" })
  end

  def test_cli_validates_the_plan_and_fails_a_skipped_required_job
    plan_path = File.join(@root, "ci_plan.json")
    File.write(plan_path, JSON.pretty_generate(@plan) + "\n")
    output = File.join(@root, "plan-report.json")
    stdout, stderr, status = Open3.capture3(
      RbConfig.ruby, "scripts/check_ml50_ci_plan.rb", "--plan", plan_path,
      "--output", output, chdir: ROOT
    )
    assert status.success?, "#{stdout}\n#{stderr}"
    assert_equal "valid", JSON.parse(File.read(output)).fetch("status")

    run = ML50CIFixture.run(@root, @plan, mode: "hit", skip_job: "license-scan")
    run_path = File.join(@root, "run.json")
    sbom_path = File.join(@root, "sbom.json")
    File.write(run_path, JSON.pretty_generate(run) + "\n")
    File.write(sbom_path, JSON.pretty_generate(ML50CIFixture.sbom) + "\n")
    stdout, stderr, status = Open3.capture3(
      RbConfig.ruby, "scripts/check_ml50_ci_plan.rb", "--plan", plan_path,
      "--root", @root, "--run", run_path, "--sbom", sbom_path,
      "--output", output, chdir: ROOT
    )
    refute status.success?, "#{stdout}\n#{stderr}"
    assert_equal "failed", JSON.parse(File.read(output)).fetch("status")
  end
end
