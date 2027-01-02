# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "set"
require_relative "../../tools/assurance_migration_draft"

module RailsFormal
  # Read-only validation for an unsigned migration draft. The candidate is
  # rederived from the current checkout and checked with the same sync oracle
  # used by assurance_sync; this does not approve, install, or write a ledger.
  module AssuranceMigrationCandidateValidation
    module_function

    D = AssuranceMigrationDraft
    R = D::R
    S = D::S
    PROJECT_ROOT = File.expand_path("../..", R::ROOT)

    def validate!(draft, snapshot, now: Time.now.utc)
      raise ArgumentError, "expected an unapproved migration draft" unless
        draft.is_a?(Hash) && draft["kind"] == "unapproved_migration_draft" && draft["close_allowed"] == false

      source_head = draft.fetch("checkout_head")
      current_head = R.checkout_head
      raise ArgumentError, "draft checkout head is malformed" unless source_head.is_a?(String) && source_head.match?(/\A[0-9a-f]{40}\z/)
      ancestor = Open3.capture3(CheckoutGit::ENVIRONMENT, "git", "merge-base", "--is-ancestor",
                                source_head, current_head, chdir: PROJECT_ROOT).last
      raise ArgumentError, "draft checkout is not an ancestor of the current checkout" unless ancestor.success?

      active = D::LEDGER_FILES.to_h do |name|
        [name, S.catalog_file(File.join(R::ROOT, name))]
      end
      current_digests = R.ledger_digests
      raise ArgumentError, "draft source ledger differs from current ledger" unless
        draft.fetch("ledger_sha256") == current_digests && draft.fetch("previous") == active

      restored = D.restore_previous(draft, expected_checkout_head: source_head, root: R::ROOT)
      restored_docs = restored.to_h { |name, bytes| [name, JSON.parse(bytes)] }
      raise ArgumentError, "draft history does not match the active ledger" unless restored_docs == active

      S.validate_snapshot!(snapshot, now: now, expected_repository: S::DEFAULT_REPOSITORY,
                           expected_repository_id: active.fetch("issues.json").dig("github_snapshot", "repository_id"))
      snapshot_sha256 = S.snapshot_digest(snapshot)
      raise ArgumentError, "draft is bound to a different GitHub snapshot" unless
        draft.fetch("snapshot_sha256") == snapshot_sha256

      fresh_review = JSON.parse(JSON.generate(R.build(snapshot, :migration, now: now)))
      recomputed = D.build(snapshot, fresh_review, now: now)
      raise ArgumentError, "draft previous ledger differs from fresh recomputation" unless
        canonical_json(draft.fetch("previous")) == canonical_json(recomputed.fetch("previous"))
      unless canonical_json(draft.fetch("candidate")) == canonical_json(recomputed.fetch("candidate"))
        raise ArgumentError, "draft candidate differs from fresh recomputation"
      end
      raise ArgumentError, "draft reconciliation diagnostics differ from fresh recomputation" unless
        canonical_json(draft.fetch("closed_issue_reconciliation_diagnostics")) ==
          canonical_json(recomputed.fetch("closed_issue_reconciliation_diagnostics"))

      before = sync_blockers(snapshot, active_for_sync(active), now: now)
      after = sync_blockers(snapshot, recomputed.fetch("candidate"), now: now)
      before_set = before.to_set
      after_set = after.to_set
      {
        "schema_version" => 1,
        "kind" => "offline_migration_candidate_validation",
        "status" => after.empty? ? "revalidated_unapproved" : "blockers_remain",
        "authority" => "diagnostic_only_unapproved_candidate",
        "close_allowed" => false,
        "approval" => false,
        "ledger_write" => false,
        "draft_recomputed" => true,
        "history_verified" => true,
        "snapshot_sha256" => snapshot_sha256,
        "draft_checkout_head" => source_head,
        "current_checkout_head" => current_head,
        "source_checkout_binding" => "ancestor_of_current_head_with_equal_active_ledger_and_fresh_recomputation",
        "draft_candidate_sha256" => Digest::SHA256.hexdigest(canonical_json(draft.fetch("candidate"))),
        "before" => { "blocker_count" => before.length, "blockers" => before },
        "after" => { "blocker_count" => after.length, "blockers" => after },
        "blocker_delta" => {
          "resolved_count" => (before_set - after_set).size,
          "introduced_count" => (after_set - before_set).size
        }
      }
    rescue KeyError, TypeError => error
      raise ArgumentError, "invalid migration candidate: #{error.message}"
    end

    def sync_blockers(snapshot, documents, now:)
      S.sync_blockers(snapshot: snapshot, catalog: documents.fetch("issues"),
                      resolution: documents.fetch("resolution"), contracts: documents.fetch("criterion_contracts"),
                      audit: documents.fetch("audit_findings"), now: now,
                      expected_repository: S::DEFAULT_REPOSITORY)
    end
    private_class_method :sync_blockers

    def active_for_sync(active)
      {
        "issues" => active.fetch("issues.json"),
        "resolution" => active.fetch("resolution.json"),
        "criterion_contracts" => active.fetch("criterion_contracts.json"),
        "audit_findings" => active.fetch("audit_findings.json")
      }
    end
    private_class_method :active_for_sync

    def canonical_json(value)
      canonical = lambda do |item|
        case item
        when Hash then item.keys.sort.to_h { |key| [key, canonical.call(item.fetch(key))] }
        when Array then item.map { |entry| canonical.call(entry) }
        else item
        end
      end
      JSON.generate(canonical.call(value))
    end
    private_class_method :canonical_json
  end
end
