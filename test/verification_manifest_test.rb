# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "../lib/rails_formal/verification_manifest"

class VerificationManifestTest < Minitest::Test
  V = RailsFormal::VerificationManifest

  def job(id, result: "success", required: true, areas: ["proof"], targets: [{ "id" => "#{id}-step", "status" => "auto" }],
          timeout: 90, timed_out: false, skips: [], cache: nil, toolchain: { "ruby" => "3.4.13" }, artifacts: [], diagnostics: [])
    {
      "id" => id, "result" => result, "required" => required, "areas" => areas,
      "targets" => targets, "timeout_minutes" => timeout, "timed_out" => timed_out,
      "skips" => skips, "cache" => cache, "toolchain" => toolchain,
      "artifacts" => artifacts, "diagnostics" => diagnostics
    }
  end

  def required_jobs
    [
      job("publish-safety", areas: ["publish_safety"]),
      job("governance-invalidation", areas: %w[proof publish_safety], artifacts: ["governance-invalidation"],
          diagnostics: ["governance-invalidation"]),
      job("rails-formal-end-to-end", areas: %w[quint rails_replay]),
      job("veil-rails-proof", areas: %w[proof quint]),
      job("verify", areas: %w[proof rubycore pbt], artifacts: ["verify-diagnostics"], diagnostics: ["verify-diagnostics"])
    ]
  end

  def document(jobs: required_jobs, skips: [], required_areas: V::EVIDENCE_AREAS, limitations: ["bounded evidence"])
    {
      "schema_version" => 2,
      "workflow" => { "name" => "Lean & Ruby Transpiler CI", "commit" => "a" * 40, "event" => "push" },
      "toolchain" => { "ruby" => "3.4.13", "lean" => "4.36.0", "quint" => "0.35.0" },
      "required_areas" => required_areas,
      "jobs" => jobs,
      "skips" => skips,
      "limitations" => limitations
    }
  end

  def test_all_required_jobs_and_areas_pass_only_when_every_target_is_verified
    manifest = V.build(document)

    assert_equal "passed", manifest.fetch("status")
    assert_equal 5, manifest.dig("summary", "passed_required_count")
    assert_equal 6, manifest.dig("summary", "verified_area_count")
    assert_empty manifest.fetch("blockers")
    assert_empty manifest.fetch("unverified")
    assert_equal "verified", manifest.dig("areas", "publish_safety", "status")
  end

  def test_skipped_timeout_unknown_and_failure_are_not_success
    %w[skipped timed_out unknown failure cancelled].each do |result|
      manifest = V.build(document(jobs: [job("verify", result: result, areas: V::EVIDENCE_AREAS)]))
      assert_equal "failed", manifest.fetch("status"), "#{result} must not be green"
      refute_empty manifest.fetch("blockers")
    end
  end

  def test_a_successful_result_with_timed_out_true_is_not_success
    manifest = V.build(document(jobs: [job("verify", timed_out: true, areas: V::EVIDENCE_AREAS)]))

    assert_equal "failed", manifest.fetch("status")
    assert(manifest.fetch("blockers").any? { |blocker| blocker["kind"] == "timeout" })
    assert_equal "timed_out", manifest.fetch("unverified").find { |entry| entry["kind"] == "timeout" }.fetch("status")
  end

  def test_required_skip_is_a_blocker_even_if_jobs_pass
    manifest = V.build(document(skips: [{ "check" => "RubyCore bridge", "reason" => "toolchain missing", "required" => true }]))

    assert_equal "failed", manifest.fetch("status")
    assert_equal "skipped", manifest.fetch("unverified").find { |entry| entry["kind"] == "skip" }.fetch("status")
  end

  def test_job_level_required_skip_is_a_blocker
    jobs = required_jobs
    jobs[4]["skips"] = [{ "check" => "Rails DB tests", "reason" => "VERIFY_RAILS_DB=0", "required" => true }]
    manifest = V.build(document(jobs: jobs))

    assert_equal "failed", manifest.fetch("status")
    assert(manifest.fetch("blockers").any? { |blocker| blocker["kind"] == "skip" && blocker["id"].include?("Rails DB tests") })
  end

  def test_optional_skip_is_recorded_but_does_not_fake_success
    manifest = V.build(document(skips: [{ "check" => "hosted-only probe", "reason" => "requires secret", "required" => false }]))

    assert_equal "passed", manifest.fetch("status")
    assert(manifest.fetch("unverified").any? { |entry| entry["kind"] == "skip" && entry["required"] == false })
  end

  def test_clean_checkout_cache_miss_is_accepted
    cache = { "mode" => "miss", "key" => "lake-Linux-abc", "components" => %w[toolchain inputs schema],
              "inputs_sha256" => "b" * 64, "observed_toolchain" => "lean-4.36.0", "expected_toolchain" => "lean-4.36.0" }
    manifest = V.build(document(jobs: [job("verify", areas: V::EVIDENCE_AREAS, cache: cache)]))

    assert_equal "passed", manifest.fetch("status")
    assert_empty manifest.fetch("cache_issues")
    assert_equal "miss", manifest.dig("jobs", 0, "cache", "mode")
  end

  def test_cache_hit_must_be_tied_to_toolchain_inputs_and_schema
    cache = { "mode" => "hit", "key" => "lake-Linux-abc", "inputs_sha256" => "b" * 64,
              "components" => %w[inputs] }
    manifest = V.build(document(jobs: [job("verify", areas: V::EVIDENCE_AREAS, cache: cache)]))

    assert_equal "failed", manifest.fetch("status")
    assert_match(/toolchain/, manifest.fetch("cache_issues").join(" "))
    assert_equal "unsafe_cache_reuse", manifest.fetch("unverified").find { |entry| entry["kind"] == "cache" }.fetch("status")
  end

  def test_cache_hit_with_content_addressing_components_is_accepted
    cache = { "mode" => "hit", "key" => "rubylean-Linux-abc", "inputs_sha256" => "b" * 64,
              "components" => %w[toolchain inputs schema] }
    manifest = V.build(document(jobs: [job("verify", areas: V::EVIDENCE_AREAS, cache: cache)]))

    assert_equal "passed", manifest.fetch("status")
    assert_empty manifest.fetch("cache_issues")
  end

  def test_cache_hit_with_commit_component_requires_the_observed_commit
    cache = { "mode" => "hit", "key" => "lake-Linux-abc", "inputs_sha256" => "b" * 64,
              "components" => %w[commit toolchain inputs schema] }
    manifest = V.build(document(jobs: [job("verify", areas: V::EVIDENCE_AREAS, cache: cache)]))

    assert_equal "failed", manifest.fetch("status")
    assert_match(/observed commit/, manifest.fetch("cache_issues").join(" "))
  end

  def test_incorrect_cache_reuse_is_rejected
    mismatched_commit = { "mode" => "hit", "key" => "lake-Linux-abc", "inputs_sha256" => "b" * 64,
                          "components" => %w[commit toolchain inputs schema],
                          "observed_commit" => "c" * 40, "expected_commit" => "d" * 40 }
    manifest = V.build(document(jobs: [job("verify", areas: V::EVIDENCE_AREAS, cache: mismatched_commit)]))
    assert_equal "failed", manifest.fetch("status")
    assert_match(/produced for commit/, manifest.fetch("cache_issues").join(" "))

    mismatched_inputs = { "mode" => "hit", "key" => "lake-Linux-abc", "inputs_sha256" => "b" * 64,
                          "components" => %w[toolchain inputs schema],
                          "expected_inputs_sha256" => "e" * 64 }
    manifest = V.build(document(jobs: [job("verify", areas: V::EVIDENCE_AREAS, cache: mismatched_inputs)]))
    assert_equal "failed", manifest.fetch("status")
    assert_match(/do not match the expected/, manifest.fetch("cache_issues").join(" "))
  end

  def test_failed_or_unknown_targets_block_an_otherwise_successful_job
    %w[failed unknown skipped timed_out].each do |status|
      jobs = required_jobs
      jobs[4]["targets"] = [{ "id" => "audit_proofs", "status" => status }]
      manifest = V.build(document(jobs: jobs))
      assert_equal "failed", manifest.fetch("status"), "target status #{status} must not be green"
      assert(manifest.fetch("blockers").any? { |blocker| blocker["kind"] == "target" && blocker["result"] == status })
    end
  end

  def test_auto_targets_never_become_passed_when_the_job_failed
    manifest = V.build(document(jobs: [job("verify", result: "failure", areas: V::EVIDENCE_AREAS)]))

    target = manifest.fetch("jobs").first.fetch("targets").first
    refute_equal "passed", target.fetch("status")
    assert_equal "unknown", target.fetch("status")
  end

  def test_required_job_without_targets_areas_toolchain_or_diagnostics_is_not_success
    no_targets = V.build(document(jobs: [job("verify", areas: V::EVIDENCE_AREAS, targets: [])]))
    assert_equal "failed", no_targets.fetch("status")
    assert(no_targets.fetch("blockers").any? { |blocker| blocker["reason"].include?("executed target") })

    no_areas = V.build(document(jobs: [job("verify", areas: [])]))
    assert_equal "failed", no_areas.fetch("status")
    assert(no_areas.fetch("blockers").any? { |blocker| blocker["reason"].include?("evidence area") })

    no_toolchain = V.build(document(jobs: [job("verify", areas: V::EVIDENCE_AREAS, toolchain: {})]))
    assert_equal "failed", no_toolchain.fetch("status")
    assert(no_toolchain.fetch("blockers").any? { |blocker| blocker["reason"].include?("toolchain") })

    no_diagnostics = V.build(document(jobs: [job("verify", result: "failure", areas: V::EVIDENCE_AREAS)]))
    assert_equal "failed", no_diagnostics.fetch("status")
    assert(no_diagnostics.fetch("blockers").any? { |blocker| blocker["kind"] == "diagnostic" })

    with_diagnostics = V.build(document(jobs: [job("verify", result: "failure", areas: V::EVIDENCE_AREAS,
                                                          diagnostics: ["verify-diagnostics"])]))
    refute(with_diagnostics.fetch("blockers").any? { |blocker| blocker["kind"] == "diagnostic" })
  end

  def test_optional_unknown_target_is_recorded_but_does_not_fake_success
    jobs = required_jobs
    jobs[4]["targets"] << { "id" => "fresh-kernel-replay", "status" => "unknown", "required" => false }
    manifest = V.build(document(jobs: jobs))

    assert_equal "passed", manifest.fetch("status")
    entry = manifest.fetch("unverified").find { |item| item["id"] == "verify:fresh-kernel-replay" }
    refute_nil entry
    assert_equal "unknown", entry.fetch("status")
    assert_equal 1, manifest.dig("summary", "unknown_target_count")
  end

  def test_missing_required_evidence_area_fails_even_when_jobs_pass
    manifest = V.build(document(required_areas: V::EVIDENCE_AREAS, jobs: [job("verify", areas: %w[proof])]))

    assert_equal "failed", manifest.fetch("status")
    assert(manifest.fetch("blockers").any? { |blocker| blocker["kind"] == "area" })
    assert_equal "unverified", manifest.dig("areas", "quint", "status")
  end

  def test_unknown_area_and_target_status_fail_closed
    assert_raises(V::InvalidManifest) do
      V.build(document(jobs: [job("verify", areas: ["proof", "made-up"])]))
    end
    assert_raises(V::InvalidManifest) do
      V.build(document(jobs: [job("verify", targets: [{ "id" => "step", "status" => "maybe" }])]))
    end
  end

  def test_invalid_job_result_and_duplicate_ids_fail_closed
    assert_raises(V::InvalidManifest) { V.build(document(jobs: [job("verify", result: "green")])) }
    assert_raises(V::InvalidManifest) { V.build(document(jobs: [job("verify"), job("verify")])) }
    assert_raises(V::InvalidManifest) { V.build(document(jobs: [])) }
  end

  def test_markdown_lists_areas_blockers_targets_and_limitations
    manifest = V.build(document(jobs: [job("verify", result: "failure", areas: %w[proof],
                                           targets: [{ "id" => "audit_proofs", "status" => "failed" }],
                                           diagnostics: ["audit.log"])]))
    markdown = V.render_markdown(manifest)

    assert_includes markdown, "`failed`"
    assert_includes markdown, "bounded evidence"
    assert_includes markdown, "Required evidence areas"
    assert_includes markdown, "audit_proofs"
    assert_includes markdown, "audit.log"
  end

  def test_hosted_workflow_records_timeouts_targets_areas_cache_and_diagnostics
    root = File.expand_path("..", __dir__)
    workflow = File.read(File.join(root, ".github/workflows/lean_action_ci.yml"), encoding: "utf-8")

    %w[proof rubycore rails_replay pbt].each do |area|
      assert_includes workflow, "--job-area verify=#{area}", "workflow must record the #{area} evidence area"
    end
    assert_includes workflow, "--job-area publish-safety=publish_safety"
    assert_includes workflow, "--job-area rails-formal-end-to-end=quint"
    assert_includes workflow, "--job-area veil-rails-proof=proof"
    %w[publish-safety governance-invalidation rails-formal-end-to-end veil-rails-proof verify].each do |job|
      assert_includes workflow, "--job-timeout #{job}=", "workflow must record #{job}'s timeout"
      assert_includes workflow, "--job-artifact \"#{job}=", "workflow must record #{job}'s artifact"
      assert_includes workflow, "--job-diagnostic \"#{job}=", "workflow must record #{job}'s diagnostic"
    end
    assert_includes workflow, "--target verify=proof-and-axiom-audit"
    assert_includes workflow, "--target governance-invalidation=invalidation-gate"
    assert_includes workflow, "--target governance-invalidation=incremental-measurement"
    assert_includes workflow, "--target governance-invalidation=agent-red-team-permissions"
    assert_includes workflow, "--cache \"rails-formal-end-to-end="
    assert_includes workflow, "--cache \"veil-rails-proof="
    assert_includes workflow, "--cache \"governance-invalidation=disabled"
    assert_includes workflow, "publish-safety-diagnostics-"
    assert_includes workflow, "veil-diagnostics-"
    assert_includes workflow, "governance-invalidation-${{ github.run_id }}"
    assert_includes workflow, "Hosted availability and branch protection are external"
  end

  def test_local_verify_all_emits_a_manifest_with_clean_checkout_and_cache_modes
    root = File.expand_path("..", __dir__)
    script = File.read(File.join(root, "scripts/verify_all.sh"), encoding: "utf-8")

    assert_includes script, "tools/write_verification_manifest.rb"
    assert_includes script, "--clean-checkout"
    assert_includes script, "--cache-mode"
    assert_includes script, "--diagnostics-dir"
    assert_includes script, "VERIFY_RAILS_DB=0"
    assert_includes script, "publish_safety"
    assert_includes script, "record_target"
    assert_includes script, "test/ci_invalidation_test.rb"
    assert_includes script, "test/agent_red_team_test.rb"
    assert_includes script, "scripts/measure_incremental.rb"
  end

  def writer_args(cache)
    root = File.expand_path("..", __dir__)
    args = ["ruby", "tools/write_verification_manifest.rb",
            "--workflow", "local-gate", "--commit", "a" * 40,
            "--toolchain", "ruby=3.4.13", "--toolchain", "lean=4.36.0",
            "--job", "verify_all=success", "--job-timeout", "verify_all=240",
            "--job-toolchain", "verify_all=lean=4.36.0",
            "--target", "verify_all=lake-build",
            "--cache", "verify_all=#{cache}"]
    V::EVIDENCE_AREAS.each { |area| args += ["--job-area", "verify_all=#{area}"] }
    args += ["--output", File.join(@dir, "manifest.json"), "--markdown", File.join(@dir, "manifest.md")]
    [root, args]
  end

  def run_writer(cache)
    root, args = writer_args(cache)
    output, status = Open3.capture2e(*args, chdir: root)
    manifest = JSON.parse(File.read(File.join(@dir, "manifest.json"), encoding: "utf-8"))
    [status, output, manifest]
  end

  def test_writer_cli_accepts_cache_miss_and_cache_hit
    Dir.mktmpdir("manifest-cli") do |dir|
      @dir = dir
      miss = "miss,key=lake-Linux-abc,components=toolchain+inputs+schema,inputs_sha256=#{'b' * 64},observed_toolchain=lean-4.36.0,expected_toolchain=lean-4.36.0"
      status, output, manifest = run_writer(miss)
      assert status.success?, "#{output}\n#{manifest.inspect}"
      assert_equal "passed", manifest.fetch("status")
      assert_equal "miss", manifest.dig("jobs", 0, "cache", "mode")

      hit = "hit,key=lake-Linux-abc,components=toolchain+inputs+schema+commit,inputs_sha256=#{'b' * 64},expected_inputs_sha256=#{'b' * 64},observed_commit=#{'a' * 40},expected_commit=#{'a' * 40},observed_toolchain=lean-4.36.0,expected_toolchain=lean-4.36.0"
      status, output, manifest = run_writer(hit)
      assert status.success?, "#{output}\n#{manifest.inspect}"
      assert_equal "passed", manifest.fetch("status")
      assert_equal "hit", manifest.dig("jobs", 0, "cache", "mode")
    end
  end

  def test_writer_cli_rejects_incorrect_cache_reuse
    Dir.mktmpdir("manifest-cli-bad") do |dir|
      @dir = dir
      unsafe = "hit,key=lake-Linux-abc,components=toolchain+inputs+schema+commit,inputs_sha256=#{'b' * 64},observed_commit=#{'c' * 40},expected_commit=#{'d' * 40},observed_toolchain=lean-4.36.0,expected_toolchain=lean-4.36.0"
      status, output, manifest = run_writer(unsafe)
      refute status.success?, output
      assert_equal "failed", manifest.fetch("status")
      assert_match(/produced for commit/, manifest.fetch("cache_issues").join(" "))
    end
  end
end
