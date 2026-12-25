# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "openssl"
require "rbconfig"
require "time"
require "tmpdir"
require_relative "../lib/rails_formal/proof_carrying"

# Regression tests for issue #65: change authorization must derive normative
# changes from the protected baseline and target Git trees, not from the
# change payload, and must require an authenticated approval bound to the
# actual diff, context, verification artifact, and expiry.
class ChangeAuthorizationTest < Minitest::Test
  P = RailsFormal::ProofCarrying
  C = P::ChangeAuthorization
  ROOT = File.expand_path("..", __dir__)
  KEY = "neutral-review-key-0123456789"
  SPEC = "1" * 64
  CONTRACT = "2" * 64
  TOOLCHAIN = "3" * 64
  PROPERTY = "leave_balance_preservation"

  def git(root, *args)
    stdout, stderr, status = Open3.capture3("git", "-C", root, *args)
    raise "git #{args.join(' ')} failed: #{stderr}" unless status.success?

    stdout
  end

  def rev(root)
    git(root, "rev-parse", "HEAD").strip
  end

  def commit(root, message)
    git(root, "add", "-A")
    git(root, "commit", "-q", "-m", message)
    rev(root)
  end

  def commit_as(root, message, author_name:, author_email:, committer_name: nil, committer_email: nil)
    git(root, "add", "-A")
    env = {
      "GIT_AUTHOR_NAME" => author_name, "GIT_AUTHOR_EMAIL" => author_email,
      "GIT_COMMITTER_NAME" => committer_name || author_name,
      "GIT_COMMITTER_EMAIL" => committer_email || author_email
    }
    _stdout, stderr, status = Open3.capture3(env, "git", "-C", root, "commit", "-q", "-m", message)
    raise "git commit failed: #{stderr}" unless status.success?

    rev(root)
  end

  def write(root, path, content)
    full = File.join(root, path)
    FileUtils.mkdir_p(File.dirname(full))
    File.write(full, content)
  end

  def with_repo
    Dir.mktmpdir("change-authorization") do |root|
      git(root, "init", "-q")
      git(root, "config", "user.email", "fixture@example.invalid")
      git(root, "config", "user.name", "fixture")
      write(root, ".gitignore", "verification/\n")
      write(root, "rails_formal/assurance/policy.json", "{\"rule\":\"old\"}\n")
      write(root, "app/impl.rb", "def value = 1\n")
      write(root, "spec/contract.json", "{\"contract\":\"old\"}\n")
      write(root, "FORMAL_BOUNDARIES.json", "{\"boundary\":\"old\"}\n")
      write(root, "fixtures/input.json", "{\"input\":1}\n")
      write(root, "fixtures/dependency.json", "{\"dependency\":1}\n")
      write(root, "fixtures/output.json", "{\"output\":1}\n")
      write(root, "README.md", "# neutral fixture\n")
      baseline = commit(root, "baseline")
      yield root, baseline
    end
  end

  def context
    { "spec_sha256" => SPEC, "contract_sha256" => CONTRACT, "toolchain_sha256" => TOOLCHAIN }
  end

  def make_verification(root, property:, baseline:, target:, checks: nil, status: "passed",
                         schema_version: P::CHANGE_VERIFICATION_SCHEMA, commit_override: nil,
                         property_override: nil, diff_override: nil, runner: nil,
                         inputs: nil, outputs: nil)
    diff_sha = C.diff_digest(root, baseline, target)
    inputs ||= {
      "fixtures/input.json" => P.digest_file(File.join(root, "fixtures/input.json")),
      "fixtures/dependency.json" => P.digest_file(File.join(root, "fixtures/dependency.json"))
    }
    outputs ||= { "fixtures/output.json" => P.digest_file(File.join(root, "fixtures/output.json")) }
    record = {
      "schema_version" => schema_version,
      "kind" => P::CHANGE_VERIFICATION_KIND,
      "status" => {
        "result" => status, "exit_code" => status == "passed" ? 0 : 1, "skipped" => false
      },
      "runner" => runner || { "id" => "ci-verifier", "provenance" => "trusted_runner" },
      "commit" => commit_override || target,
      "property" => property_override || property,
      "baseline_commit" => baseline,
      "diff_sha256" => diff_override || diff_sha,
      "checks" => checks || [
        { "name" => "focused", "status" => status, "exit_code" => status == "passed" ? 0 : 1, "skipped" => false }
      ],
      "inputs" => inputs,
      "dependencies" => {
        "fixtures/dependency.json" => inputs["fixtures/dependency.json"]
      },
      "outputs" => outputs
    }
    write(root, "verification/artifact.json", JSON.pretty_generate(record) + "\n")
    digest = P.digest_file(File.join(root, "verification/artifact.json"))
    { "artifact" => "verification/artifact.json", "sha256" => digest }
  end

  def make_change(root, property:, baseline:, target:, files: [], before_hashes: {},
                  normative_spec_changed: false, weakening: false, verification: nil)
    {
      "property" => property,
      "commit" => target,
      "baseline_commit" => baseline,
      "files" => files,
      "before_hashes" => before_hashes,
      "normative_spec_changed" => normative_spec_changed,
      "weakening" => weakening,
      "context" => context,
      "verification" => verification
    }
  end

  def trusted_reviewers
    ["human-reviewer"]
  end

  def reviewer_keys
    { "human-reviewer" => KEY }
  end

  def authorize(root, change, approvals: [])
    P.authorize_change(
      change, approvals: approvals, root: root,
      trusted_reviewers: trusted_reviewers, reviewer_keys: reviewer_keys,
      trusted_runners: ["ci-verifier"],
      baseline: change["baseline_commit"], target: change["commit"]
    )
  end

  def authorize_with(root, change, approvals:, reviewers:, runners: ["ci-verifier"])
    keys = reviewers.to_h { |name| [name, KEY] }
    P.authorize_change(
      change, approvals: approvals, root: root, trusted_reviewers: reviewers,
      reviewer_keys: keys, trusted_runners: runners,
      baseline: change["baseline_commit"], target: change["commit"]
    )
  end

  def make_approval(root, change, property: nil, target: nil, baseline: nil,
                    reviewer: "human-reviewer", key: KEY, expires_at: Time.now.utc + 3600,
                    revoked: false, diff_override: nil, verification_override: nil)
    property ||= change["property"]
    baseline ||= change["baseline_commit"]
    target ||= change["commit"]
    verification = change["verification"]
    verification_sha = verification_override || verification["sha256"]
    changes = C.diff_changes(root, baseline, target)
    normative = changes.select { |item| item["normative"] || item["unclassified"] }
    diff_sha = diff_override || C.diff_digest(root, baseline, target)
    authorization = C.authorization_digest(
      property: property, baseline_commit: baseline, target_commit: target,
      diff_sha256: diff_sha, normative_changes: normative, context: context,
      verification_sha256: verification_sha
    )
    approval = {
      "property" => property,
      "kind" => "normative_spec",
      "reviewer" => reviewer,
      "reason" => "reviewed neutral fixture change",
      "baseline_commit" => baseline,
      "target_commit" => target,
      "diff_sha256" => diff_sha,
      "change_sha256" => authorization,
      "verification_sha256" => verification_sha,
      "spec_sha256" => SPEC,
      "contract_sha256" => CONTRACT,
      "toolchain_sha256" => TOOLCHAIN,
      "issued_at" => (Time.now.utc - 60).iso8601,
      "expires_at" => expires_at.iso8601,
      "revoked" => revoked
    }
    approval["signature"] = OpenSSL::HMAC.hexdigest("SHA256", key, C.approval_payload(approval))
    approval
  end

  def test_implementation_only_change_is_allowed_with_genuine_verification
    with_repo do |root, baseline|
      write(root, "app/impl.rb", "def value = 2\n")
      target = commit(root, "implementation only")
      verification = make_verification(root, property: PROPERTY, baseline: baseline, target: target)
      change = make_change(root, property: PROPERTY, baseline: baseline, target: target,
                            files: ["app/impl.rb"], verification: verification)

      result = authorize(root, change)
      assert_equal true, result.fetch("authorized")
      assert_equal "implementation", result.fetch("review_route")
      assert_equal false, result.fetch("human_approval")
      assert_equal [], result.fetch("normative_changes")
      assert_equal ["app/impl.rb"], result.fetch("implementation_changes").map { |item| item["path"] }
    end
  end

  def test_normative_change_is_rejected_before_authenticated_approval
    with_repo do |root, baseline|
      write(root, "rails_formal/assurance/policy.json", "{\"rule\":\"new\"}\n")
      target = commit(root, "normative change")
      verification = make_verification(root, property: PROPERTY, baseline: baseline, target: target)
      change = make_change(root, property: PROPERTY, baseline: baseline, target: target,
                            files: ["rails_formal/assurance/policy.json"], verification: verification)

      error = assert_raises(P::UnsafeChange) { authorize(root, change) }
      assert_match(/authenticated/, error.message)
    end
  end

  def test_normative_change_with_authenticated_diff_specific_approval_is_allowed
    with_repo do |root, baseline|
      write(root, "rails_formal/assurance/policy.json", "{\"rule\":\"new\"}\n")
      target = commit(root, "normative change")
      verification = make_verification(root, property: PROPERTY, baseline: baseline, target: target)
      change = make_change(root, property: PROPERTY, baseline: baseline, target: target,
                            files: ["rails_formal/assurance/policy.json"], verification: verification)
      approval = make_approval(root, change)

      result = authorize(root, change, approvals: [approval])
      assert_equal true, result.fetch("authorized")
      assert_equal "normative_spec", result.fetch("review_route")
      assert_equal true, result.fetch("human_approval")
      assert_equal true, result.dig("approval", "reviewer_authenticated")
      assert_equal true, result.fetch("reverification_required")
    end
  end

  def test_copied_after_hash_into_before_does_not_hide_the_normative_change
    with_repo do |root, baseline|
      write(root, "rails_formal/assurance/policy.json", "{\"rule\":\"new\"}\n")
      target = commit(root, "normative change")
      verification = make_verification(root, property: PROPERTY, baseline: baseline, target: target)
      after_digest = P.digest_file(File.join(root, "rails_formal/assurance/policy.json"))
      change = make_change(root, property: PROPERTY, baseline: baseline, target: target,
                            files: ["rails_formal/assurance/policy.json"],
                            before_hashes: { "rails_formal/assurance/policy.json" => after_digest },
                            normative_spec_changed: false, weakening: false, verification: verification)

      error = assert_raises(P::UnsafeChange) { authorize(root, change) }
      assert_match(/authenticated/, error.message)
    end
  end

  def test_omitted_renamed_and_deleted_normative_files_are_still_detected
    with_repo do |root, baseline|
      write(root, "rails_formal/assurance/policy.json", "{\"rule\":\"new\"}\n")
      target = commit(root, "normative change")
      verification = make_verification(root, property: PROPERTY, baseline: baseline, target: target)
      omitted = make_change(root, property: PROPERTY, baseline: baseline, target: target,
                            files: ["app/impl.rb"], verification: verification)
      assert_raises(P::UnsafeChange) { authorize(root, omitted) }
    end

    with_repo do |root, baseline|
      git(root, "mv", "rails_formal/assurance/policy.json", "rails_formal/assurance/renamed.json")
      target = commit(root, "rename normative")
      verification = make_verification(root, property: PROPERTY, baseline: baseline, target: target)
      change = make_change(root, property: PROPERTY, baseline: baseline, target: target,
                            files: ["rails_formal/assurance/renamed.json"], verification: verification)
      assert_raises(P::UnsafeChange) { authorize(root, change) }
    end

    with_repo do |root, baseline|
      git(root, "rm", "rails_formal/assurance/policy.json")
      target = commit(root, "delete normative")
      verification = make_verification(root, property: PROPERTY, baseline: baseline, target: target)
      change = make_change(root, property: PROPERTY, baseline: baseline, target: target,
                            files: [], verification: verification)
      assert_raises(P::UnsafeChange) { authorize(root, change) }
    end
  end

  def test_unclassified_paths_require_approval
    with_repo do |root, baseline|
      write(root, "docs/design.md", "# design\n")
      target = commit(root, "unclassified documentation change")
      verification = make_verification(root, property: PROPERTY, baseline: baseline, target: target)
      change = make_change(root, property: PROPERTY, baseline: baseline, target: target,
                            files: ["docs/design.md"], verification: verification)
      error = assert_raises(P::UnsafeChange) { authorize(root, change) }
      assert_match(/authenticated/, error.message)

      approval = make_approval(root, change)
      result = authorize(root, change, approvals: [approval])
      assert_equal true, result.fetch("authorized")
      assert_equal ["docs/design.md"], result.fetch("unclassified_changes").map { |item| item["path"] }
    end
  end

  def test_reused_cross_property_other_commit_and_other_diff_approvals_are_rejected
    with_repo do |root, baseline|
      write(root, "rails_formal/assurance/policy.json", "{\"rule\":\"new\"}\n")
      target = commit(root, "normative change")
      verification = make_verification(root, property: PROPERTY, baseline: baseline, target: target)
      change = make_change(root, property: PROPERTY, baseline: baseline, target: target,
                            files: ["rails_formal/assurance/policy.json"], verification: verification)
      approval = make_approval(root, change)

      cross_property = change.merge("property" => "another_property")
      assert_raises(P::UnsafeChange) { authorize(root, cross_property, approvals: [approval]) }

      other_target = "b" * 40
      assert_raises(P::UnsafeChange) do
        authorize(root, change.merge("commit" => other_target), approvals: [approval])
      end

      wrong_diff = make_approval(root, change, diff_override: "c" * 64)
      assert_raises(P::UnsafeChange) { authorize(root, change, approvals: [wrong_diff]) }

      wrong_verification = make_approval(root, change, verification_override: "d" * 64)
      assert_raises(P::UnsafeChange) { authorize(root, change, approvals: [wrong_verification]) }
    end
  end

  def test_spoofed_expired_and_revoked_approvals_are_rejected
    with_repo do |root, baseline|
      write(root, "rails_formal/assurance/policy.json", "{\"rule\":\"new\"}\n")
      target = commit(root, "normative change")
      verification = make_verification(root, property: PROPERTY, baseline: baseline, target: target)
      change = make_change(root, property: PROPERTY, baseline: baseline, target: target,
                            files: ["rails_formal/assurance/policy.json"], verification: verification)
      approval = make_approval(root, change)

      spoofed = approval.merge("reviewer" => "stranger")
      error = assert_raises(P::UnsafeChange) { authorize(root, change, approvals: [spoofed]) }
      assert_match(/no trusted key/, error.message)

      error = assert_raises(P::UnsafeChange) do
        authorize_with(root, change, approvals: [approval], reviewers: %w[human-reviewer other-reviewer])
      end
      assert_match(/key is shared/, error.message)

      tampered = approval.merge("reason" => "changed after signing")
      assert_raises(P::UnsafeChange) { authorize(root, change, approvals: [tampered]) }

      expired = make_approval(root, change, expires_at: Time.now.utc - 60)
      assert_raises(P::UnsafeChange) { authorize(root, change, approvals: [expired]) }

      future = approval.merge("issued_at" => (Time.now.utc + 240).iso8601)
      future["signature"] = OpenSSL::HMAC.hexdigest("SHA256", KEY, C.approval_payload(future))
      error = assert_raises(P::UnsafeChange) { authorize(root, change, approvals: [future]) }
      assert_match(/not yet valid/, error.message)

      malformed = make_approval(root, change, revoked: "true")
      error = assert_raises(P::UnsafeChange) { authorize(root, change, approvals: [malformed]) }
      assert_match(/revoked/, error.message)

      revoked = make_approval(root, change, revoked: true)
      assert_raises(P::UnsafeChange) { authorize(root, change, approvals: [revoked]) }
    end
  end

  def test_fake_skipped_stale_and_unrelated_verification_artifacts_are_rejected
    with_repo do |root, baseline|
      write(root, "app/impl.rb", "def value = 2\n")
      target = commit(root, "implementation only")
      good = make_verification(root, property: PROPERTY, baseline: baseline, target: target)

      write(root, "verification/fake.json", "{\"status\":\"passed\"}\n")
      fake = { "artifact" => "verification/fake.json",
               "sha256" => P.digest_file(File.join(root, "verification/fake.json")) }
      change = make_change(root, property: PROPERTY, baseline: baseline, target: target,
                            files: ["app/impl.rb"], verification: fake)
      error = assert_raises(P::UnsafeChange) { authorize(root, change) }
      assert_match(/not a change verification record/, error.message)

      write(root, "verification/README.md", "passed\n")
      unrelated = { "artifact" => "verification/README.md",
                    "sha256" => P.digest_file(File.join(root, "verification/README.md")) }
      change = make_change(root, property: PROPERTY, baseline: baseline, target: target,
                            files: ["app/impl.rb"], verification: unrelated)
      error = assert_raises(P::UnsafeChange) { authorize(root, change) }
      assert_match(/not JSON/, error.message)

      skipped = make_verification(root, property: PROPERTY, baseline: baseline, target: target,
                                   checks: [{ "name" => "focused", "status" => "passed",
                                              "exit_code" => 0, "skipped" => true }])
      change = make_change(root, property: PROPERTY, baseline: baseline, target: target,
                            files: ["app/impl.rb"], verification: skipped)
      error = assert_raises(P::UnsafeChange) { authorize(root, change) }
      assert_match(/failed, skipped, or incomplete/, error.message)

      stale = make_verification(root, property: PROPERTY, baseline: baseline, target: target,
                                 status: "failed")
      change = make_change(root, property: PROPERTY, baseline: baseline, target: target,
                            files: ["app/impl.rb"], verification: stale)
      error = assert_raises(P::UnsafeChange) { authorize(root, change) }
      assert_match(/unskipped passing result/, error.message)

      good = make_verification(root, property: PROPERTY, baseline: baseline, target: target)
      change = make_change(root, property: PROPERTY, baseline: baseline, target: target,
                            files: ["app/impl.rb"], verification: good)
      assert_equal true, authorize(root, change).fetch("authorized")
    end
  end

  def test_dirty_tree_target_mismatch_and_missing_baseline_are_rejected
    with_repo do |root, baseline|
      write(root, "app/impl.rb", "def value = 2\n")
      target = commit(root, "implementation only")
      verification = make_verification(root, property: PROPERTY, baseline: baseline, target: target)
      change = make_change(root, property: PROPERTY, baseline: baseline, target: target,
                            files: ["app/impl.rb"], verification: verification)

      write(root, "untracked.txt", "dirty\n")
      error = assert_raises(P::UnsafeChange) { authorize(root, change) }
      assert_match(/dirty or has untracked files/, error.message)
      File.delete(File.join(root, "untracked.txt"))

      error = assert_raises(P::UnsafeChange) do
        P.authorize_change(change, approvals: [], root: root, trusted_reviewers: trusted_reviewers,
                           reviewer_keys: reviewer_keys, trusted_runners: ["ci-verifier"],
                           baseline: baseline, target: baseline)
      end
      assert_match(/not the checked-out HEAD/, error.message)

      error = assert_raises(P::UnsafeChange) do
        P.authorize_change(change.reject { |key, _value| key == "baseline_commit" },
                           approvals: [], root: root, trusted_reviewers: trusted_reviewers,
                           reviewer_keys: reviewer_keys, trusted_runners: ["ci-verifier"])
      end
      assert_match(/protected baseline/, error.message)
    end
  end

  def test_approval_after_a_new_commit_cannot_be_reused
    with_repo do |root, baseline|
      write(root, "rails_formal/assurance/policy.json", "{\"rule\":\"new\"}\n")
      target = commit(root, "normative change")
      verification = make_verification(root, property: PROPERTY, baseline: baseline, target: target)
      change = make_change(root, property: PROPERTY, baseline: baseline, target: target,
                            files: ["rails_formal/assurance/policy.json"], verification: verification)
      approval = make_approval(root, change)
      assert_equal true, authorize(root, change, approvals: [approval]).fetch("authorized")

      write(root, "app/impl.rb", "def value = 3\n")
      new_target = commit(root, "change after approval")
      new_verification = make_verification(root, property: PROPERTY, baseline: baseline, target: new_target)
      new_change = make_change(root, property: PROPERTY, baseline: baseline, target: new_target,
                                files: ["rails_formal/assurance/policy.json"], verification: new_verification)
      error = assert_raises(P::UnsafeChange) { authorize(root, new_change, approvals: [approval]) }
      assert_match(/different baseline\/target|different diff|no authenticated approval/, error.message)
    end
  end

  def test_reviewer_matching_target_commit_author_or_committer_is_rejected
    with_repo do |root, baseline|
      write(root, "rails_formal/assurance/policy.json", "{\"rule\":\"new\"}\n")
      target = commit_as(root, "normative change", author_name: "Alice Author",
                                                     author_email: "alice@example.invalid",
                                                     committer_name: "Carol Committer",
                                                     committer_email: "carol@example.invalid")
      verification = make_verification(root, property: PROPERTY, baseline: baseline, target: target)
      change = make_change(root, property: PROPERTY, baseline: baseline, target: target,
                            files: ["rails_formal/assurance/policy.json"], verification: verification)

      ["Alice Author", "alice@example.invalid", "Carol Committer", "carol@example.invalid"].each do |reviewer|
        approval = make_approval(root, change, reviewer: reviewer, key: KEY)
        error = assert_raises(P::UnsafeChange) do
          authorize_with(root, change, approvals: [approval], reviewers: [reviewer])
        end
        assert_match(/matches the proposer/, error.message)
      end

      # A genuinely independent human reviewer is still accepted.
      reviewer = "Dana Independent <dana@example.invalid>"
      approval = make_approval(root, change, reviewer: reviewer, key: KEY)
      result = authorize_with(root, change, approvals: [approval], reviewers: [reviewer])
      assert_equal true, result.fetch("authorized")
      assert_equal true, result.fetch("human_approval")
    end
  end

  def test_reviewer_matching_the_declared_proposer_is_rejected
    with_repo do |root, baseline|
      write(root, "rails_formal/assurance/policy.json", "{\"rule\":\"new\"}\n")
      target = commit(root, "normative change")
      verification = make_verification(root, property: PROPERTY, baseline: baseline, target: target)
      change = make_change(root, property: PROPERTY, baseline: baseline, target: target,
                            files: ["rails_formal/assurance/policy.json"], verification: verification)
      change["proposer"] = { "name" => "Pat Proposer", "email" => "pat@example.invalid" }

      approval = make_approval(root, change, reviewer: "Pat Proposer", key: KEY)
      error = assert_raises(P::UnsafeChange) do
        authorize_with(root, change, approvals: [approval], reviewers: ["Pat Proposer"])
      end
      assert_match(/matches the proposer/, error.message)
    end
  end

  def test_automated_and_verification_runner_identities_are_rejected
    with_repo do |root, baseline|
      write(root, "rails_formal/assurance/policy.json", "{\"rule\":\"new\"}\n")
      target = commit(root, "normative change")
      verification = make_verification(
        root, property: PROPERTY, baseline: baseline, target: target,
        runner: { "id" => "artifact-checker", "provenance" => "trusted_runner" }
      )
      change = make_change(root, property: PROPERTY, baseline: baseline, target: target,
                            files: ["rails_formal/assurance/policy.json"], verification: verification)

      ["dependabot[bot]", "github-actions", "ci", "system", "agent"].each do |reviewer|
        approval = make_approval(root, change, reviewer: reviewer, key: KEY)
        error = assert_raises(P::UnsafeChange) do
          authorize_with(root, change, approvals: [approval], reviewers: [reviewer],
                                      runners: ["artifact-checker"])
        end
        assert_match(/automated identity/, error.message)
      end

      approval = make_approval(root, change, reviewer: "artifact-checker", key: KEY)
      error = assert_raises(P::UnsafeChange) do
        authorize_with(root, change, approvals: [approval], reviewers: ["artifact-checker"],
                                    runners: ["artifact-checker"])
      end
      assert_match(/verification runner identity/, error.message)
    end
  end

  def test_cli_authorize_runs_the_same_git_bound_check
    with_repo do |root, baseline|
      write(root, "rails_formal/assurance/policy.json", "{\"rule\":\"new\"}\n")
      target = commit(root, "normative change")
      verification = make_verification(root, property: PROPERTY, baseline: baseline, target: target)
      change = make_change(root, property: PROPERTY, baseline: baseline, target: target,
                            files: ["rails_formal/assurance/policy.json"], verification: verification)
      approval = make_approval(root, change)

      Dir.mktmpdir("authorize-cli") do |cli_dir|
        changes = File.join(cli_dir, "changes.json")
        approvals = File.join(cli_dir, "approvals.json")
        keys = File.join(cli_dir, "reviewer_keys.json")
        output = File.join(cli_dir, "authorization.json")
        File.write(changes, JSON.generate(change))
        File.write(approvals, JSON.generate([approval]))
        File.write(keys, JSON.generate(reviewer_keys))

        _stdout, stderr, status = Open3.capture3(
          RbConfig.ruby, File.join(ROOT, "tools/proof_carrying.rb"), "authorize",
          "--root", root, "--changes", changes, "--approvals", approvals,
          "--reviewer-keys", keys, "--reviewer", "human-reviewer",
          "--trusted-runner", "ci-verifier",
          "--baseline", baseline, "--target", target, "--output", output
        )
        detail = File.file?(output) ? File.read(output, encoding: "utf-8") : ""
        assert status.success?, "#{stderr}\n#{detail}"
        result = JSON.parse(File.read(output, encoding: "utf-8"))
        assert_equal true, result.fetch("authorized")
        assert_equal true, result.fetch("human_approval")
        assert_equal true, result.dig("approval", "reviewer_authenticated")
      end
    end
  end
end


