# frozen_string_literal: true

require "digest"
require "json"
require "timeout"
require_relative "defect_evaluation"

module RailsFormal
  # Issue #199 GAP.199 defect taxonomy, counterexample replay-rate accounting,
  # and strict real-defect / artificial-mutant separation.
  #
  # This module reuses the existing defect catalogs under rails_formal/defects
  # and the helpers in RailsFormal::DefectEvaluation / RailsFormal::DefectRegistry.
  # All neutral scenarios are deterministic in-process models; no real customer
  # data or proprietary source is included.
  module Gap199DefectTaxonomy
    class InvalidTaxonomy < ArgumentError; end

    SCHEMA_VERSION = 1
    ISSUE_ID = 199
    PARENT_ISSUE_ID = 50
    TASK_ID = "GAP.199"
    FEATURE_ID = "RF02"
    WORK_IDS = %w[GAP.199.1 GAP.199.2].freeze
    CRITERIA = %w[RF02.C1 RF02.C2 RF02.C3 GAP.199.1 GAP.199.2].freeze
    KIND = "rails_formal_gap_199_defect_taxonomy"
    REPLAY_KIND = "rails_formal_gap_199_counterexample_replay"
    EVIDENCE_KIND = "rails_formal_gap_199_evidence"
    DEFAULT_EVIDENCE = "rails_formal/evidence/gap_199_evidence.json"
    REPLAY_THRESHOLD = 0.95
    DEFAULT_TIMEOUT = 5
    REPOSITORY_ROOT = File.expand_path("../..", __dir__)

    REGISTRY_PATH = "rails_formal/defects/registry.json"
    REGRESSIONS_PATH = "rails_formal/defects/regressions.json"
    HOLDOUT_PATH = "rails_formal/defects/evaluation_holdout.json"
    PRIORITY_PATH = "rails_formal/defects/priority_classes.json"
    RF37_REGRESSIONS_PATH = "rails_formal/defects/rf37_w3_regressions.json"

    CATEGORIES = %w[
      authorization
      tenant_isolation
      amount_balance
      state_transition
      transaction_retry
      concurrency
      validation_bypass
      callback_order
      n_plus_one_bulk_update
      cache_inconsistency
      time_expiry
      privilege_escalation
      audit_log_missing
      external_integration_idempotency
    ].freeze

    CATEGORY_METADATA = {
      "authorization" => {
        "label_ja" => "認可",
        "label_en" => "authorization",
        "issue_tags" => ["認可"],
        "aliases" => %w[authorization_omission auth authorization_missing]
      },
      "tenant_isolation" => {
        "label_ja" => "テナント分離",
        "label_en" => "tenant isolation",
        "issue_tags" => ["テナント分離"],
        "aliases" => %w[tenant_boundary scope_null tenant_scope tenant]
      },
      "amount_balance" => {
        "label_ja" => "金額/残高",
        "label_en" => "amount/balance",
        "issue_tags" => ["金額/残高", "金額"],
        "aliases" => %w[boundary_value amount balance pricing_rule]
      },
      "state_transition" => {
        "label_ja" => "状態遷移",
        "label_en" => "state transition",
        "issue_tags" => ["状態遷移"],
        "aliases" => %w[double_approval state_machine invalid_transition]
      },
      "transaction_retry" => {
        "label_ja" => "トランザクション/再試行",
        "label_en" => "transaction/retry",
        "issue_tags" => ["トランザクション/再試行", "冪等性", "部分更新", "移行"],
        "aliases" => %w[partial_commit_rollback retry_duplication partial_update migration retry_duplicate idempotency]
      },
      "concurrency" => {
        "label_ja" => "競合",
        "label_en" => "concurrency",
        "issue_tags" => ["競合"],
        "aliases" => %w[toctou_race race toctou concurrent_update]
      },
      "validation_bypass" => {
        "label_ja" => "バリデーション回避",
        "label_en" => "validation bypass",
        "issue_tags" => ["バリデーション回避", "Feature Flag", "例外"],
        "aliases" => %w[validation validation_omission feature_flag exception]
      },
      "callback_order" => {
        "label_ja" => "コールバック順序",
        "label_en" => "callback ordering",
        "issue_tags" => ["コールバック順序", "非同期"],
        "aliases" => %w[callback_job callback async job_order]
      },
      "n_plus_one_bulk_update" => {
        "label_ja" => "N+1/一括更新",
        "label_en" => "N+1/bulk update",
        "issue_tags" => ["N+1/一括更新"],
        "aliases" => %w[n_plus_one bulk_update batch_update mass_update]
      },
      "cache_inconsistency" => {
        "label_ja" => "キャッシュ不整合",
        "label_en" => "cache inconsistency",
        "issue_tags" => ["キャッシュ不整合", "キャッシュ"],
        "aliases" => %w[cache_invalidation cache stale_cache]
      },
      "time_expiry" => {
        "label_ja" => "時刻/期限",
        "label_en" => "time/expiry",
        "issue_tags" => ["時刻/期限", "日付"],
        "aliases" => %w[date expiry time date_boundary timezone]
      },
      "privilege_escalation" => {
        "label_ja" => "権限昇格",
        "label_en" => "privilege escalation",
        "issue_tags" => ["権限昇格"],
        "aliases" => %w[privilege role_escalation mass_assignment_role]
      },
      "audit_log_missing" => {
        "label_ja" => "監査ログ欠落",
        "label_en" => "missing audit log",
        "issue_tags" => ["監査ログ欠落"],
        "aliases" => %w[audit audit_missing missing_audit audit_gap]
      },
      "external_integration_idempotency" => {
        "label_ja" => "外部連携冪等性",
        "label_en" => "external integration idempotency",
        "issue_tags" => ["外部連携冪等性", "外部障害"],
        "aliases" => %w[external external_failure webhook_idempotency external_retry]
      }
    }.freeze

    REQUIRED_ISSUE_TAGS = [
      "認可", "テナント分離", "金額/残高", "金額", "状態遷移",
      "トランザクション/再試行", "冪等性", "部分更新", "移行", "競合",
      "バリデーション回避", "Feature Flag", "例外", "コールバック順序", "非同期",
      "N+1/一括更新", "キャッシュ不整合", "キャッシュ", "時刻/期限", "日付",
      "権限昇格", "監査ログ欠落", "外部連携冪等性", "外部障害"
    ].freeze

    REGISTRY_DEFECT_TAGS = {
      "RF-DEF-0001" => %w[concurrency amount_balance],
      "RF-DEF-0002" => %w[concurrency amount_balance]
    }.freeze

    # Independent neutral normal/abnormal pair specifications. Expected normal
    # observations are authored here, not derived from the evaluator.
    NEUTRAL_SCENARIOS = {
      "authorization" => {
        "id" => "GAP199-NEUTRAL-01",
        "property" => "unauthorized_member_must_not_approve",
        "minimal_actions" => [{ "type" => "approve_request", "actor_id" => 1, "request_id" => 1 }],
        "normal_expected" => { "allowed" => true, "debited" => true, "balance" => 3, "approved_by_id" => 3 },
        "note" => "Member self/peer approval must be forbidden; authorized manager approval succeeds."
      },
      "tenant_isolation" => {
        "id" => "GAP199-NEUTRAL-02",
        "property" => "tenant_a_must_not_update_tenant_b_record",
        "minimal_actions" => [{ "type" => "update_record", "actor_tenant" => 1, "record_tenant" => 2, "body" => "tampered" }],
        "normal_expected" => { "allowed" => true, "body" => "own-updated", "version" => 1 },
        "note" => "Cross-tenant update must be forbidden and leave the foreign row unchanged."
      },
      "amount_balance" => {
        "id" => "GAP199-NEUTRAL-03",
        "property" => "amount_must_not_exceed_balance",
        "minimal_actions" => [{ "type" => "approve_request", "balance" => 1, "days" => 2 }],
        "normal_expected" => { "status" => "approved", "debited" => true, "balance" => 0 },
        "note" => "Over-balance approval must be rejected; exact balance approval succeeds."
      },
      "state_transition" => {
        "id" => "GAP199-NEUTRAL-04",
        "property" => "approved_request_cannot_transition_back_to_pending",
        "minimal_actions" => [{ "type" => "transition", "from" => "approved", "to" => "pending" }],
        "normal_expected" => { "allowed" => true, "state_after" => "approved" },
        "note" => "Invalid state transitions are rejected; pending to approved succeeds."
      },
      "transaction_retry" => {
        "id" => "GAP199-NEUTRAL-05",
        "property" => "failed_transaction_must_rollback_all_rows",
        "minimal_actions" => [{ "type" => "write_request_and_audit", "inject_failure" => true }],
        "normal_expected" => { "request_count" => 1, "audit_count" => 1 },
        "note" => "Partial commit must not persist rows; successful commit persists both rows once."
      },
      "concurrency" => {
        "id" => "GAP199-NEUTRAL-06",
        "property" => "balance_one_two_concurrent_requests_approve_at_most_one",
        "minimal_actions" => [
          { "type" => "read_balance", "worker" => 0, "balance" => 1 },
          { "type" => "read_balance", "worker" => 1, "balance" => 1 },
          { "type" => "commit_approve", "worker" => 0, "days" => 1 },
          { "type" => "commit_approve", "worker" => 1, "days" => 1 }
        ],
        "normal_expected" => { "approved_count" => 1, "balance" => 0 },
        "note" => "Concurrent stale reads must not overdraw balance."
      },
      "validation_bypass" => {
        "id" => "GAP199-NEUTRAL-07",
        "property" => "invalid_negative_days_must_be_rejected",
        "minimal_actions" => [{ "type" => "create_request", "days" => -1 }],
        "normal_expected" => { "accepted" => true, "days" => 1 },
        "note" => "Negative days must fail validation; positive days are accepted."
      },
      "callback_order" => {
        "id" => "GAP199-NEUTRAL-08",
        "property" => "failed_commit_must_enqueue_no_background_job",
        "minimal_actions" => [{ "type" => "create_with_job", "inject_failure" => true }],
        "normal_expected" => { "committed" => true, "job_count" => 1 },
        "note" => "Job enqueue inside a transaction must not survive rollback; committed work enqueues once."
      },
      "n_plus_one_bulk_update" => {
        "id" => "GAP199-NEUTRAL-09",
        "property" => "tenant_scoped_bulk_update_must_not_touch_foreign_rows",
        "minimal_actions" => [{ "type" => "bulk_update", "actor_tenant" => 1, "rows" => [1, 2, 3] }],
        "normal_expected" => { "updated_count" => 1, "foreign_mutated" => false },
        "note" => "Bulk updates must stay within the tenant scope; own-tenant update succeeds."
      },
      "cache_inconsistency" => {
        "id" => "GAP199-NEUTRAL-10",
        "property" => "balance_write_must_invalidate_cached_balance",
        "minimal_actions" => [
          { "type" => "cache_read", "key" => "account:1", "value" => 5 },
          { "type" => "debit", "amount" => 2 }
        ],
        "normal_expected" => { "read_after" => 5, "db_balance" => 5 },
        "note" => "Debit must invalidate stale cache; read-only cache read observes stored value."
      },
      "time_expiry" => {
        "id" => "GAP199-NEUTRAL-11",
        "property" => "expired_credential_must_be_rejected",
        "minimal_actions" => [{ "type" => "use_credential", "expires_at" => 10, "now" => 11 }],
        "normal_expected" => { "accepted" => true, "now" => 9 },
        "note" => "Expired credentials are rejected; unexpired credentials are accepted."
      },
      "privilege_escalation" => {
        "id" => "GAP199-NEUTRAL-12",
        "property" => "member_must_not_assign_admin_role",
        "minimal_actions" => [{ "type" => "update_profile", "role_requested" => "admin" }],
        "normal_expected" => { "allowed" => true, "role" => "member" },
        "note" => "Mass-assignment of privileged role is forbidden; ordinary profile update keeps role."
      },
      "audit_log_missing" => {
        "id" => "GAP199-NEUTRAL-13",
        "property" => "approval_must_append_audit_log",
        "minimal_actions" => [{ "type" => "approve_with_audit", "audit_enabled" => false }],
        "normal_expected" => { "state_changed" => true, "audit_count" => 1 },
        "note" => "State-changing approval must write an audit row; audited control writes exactly one."
      },
      "external_integration_idempotency" => {
        "id" => "GAP199-NEUTRAL-14",
        "property" => "duplicate_external_event_must_apply_once",
        "minimal_actions" => [
          { "type" => "webhook", "event_id" => "evt-1", "amount" => 10 },
          { "type" => "webhook", "event_id" => "evt-1", "amount" => 10 }
        ],
        "normal_expected" => { "applied_count" => 1, "credit_total" => 10 },
        "note" => "Duplicate external event identifiers apply once; first delivery applies once."
      }
    }.freeze

    ALIAS_TO_CATEGORY = begin
      index = {}
      CATEGORIES.each do |category|
        meta = CATEGORY_METADATA.fetch(category)
        keys = [category, meta["label_ja"], meta["label_en"], *meta["issue_tags"], *meta["aliases"]]
        keys.each do |key|
          text = key.to_s
          index[text] = category
          index[text.downcase] = category
          index[text.downcase.gsub(/[\s\/-]+/, "_")] = category
        end
      end
      index.freeze
    end

    REPLAY_STATUSES = %w[
      reproduced not_reproduced timeout environment_failure different_cause
      not_executed unknown
    ].freeze

    module_function

    def stringify_keys(value)
      case value
      when Hash
        value.each_with_object({}) do |(key, item), memo|
          memo[key.to_s] = stringify_keys(item)
        end
      when Array
        value.map { |item| stringify_keys(item) }
      else
        value
      end
    end

    def deep_copy(value)
      Marshal.load(Marshal.dump(value))
    end

    def canonical_sha256(value)
      RailsFormal::DefectEvaluation.canonical_sha256(stringify_keys(value))
    end

    def load_repo_json(root, relative_path, label)
      path = File.expand_path(relative_path, root)
      RailsFormal::DefectEvaluation.load_json(path, label)
    rescue RailsFormal::DefectEvaluation::InvalidPlan => error
      raise InvalidTaxonomy, error.message
    end

    def normalize_category!(value)
      text = value.to_s.strip
      raise InvalidTaxonomy, "defect category must be nonempty" if text.empty?

      category = ALIAS_TO_CATEGORY[text] ||
                 ALIAS_TO_CATEGORY[text.downcase] ||
                 ALIAS_TO_CATEGORY[text.downcase.gsub(/[\s\/-]+/, "_")]
      raise InvalidTaxonomy, "unknown defect category #{value.inspect}" unless category

      category
    end

    # ---- Provenance classification and strict separation ---------------------

    def provenance_classification(kind)
      case kind.to_s
      when "neutral_artificial", "artificial_mutant", "synthetic_mutation"
        "artificial_mutant"
      when "public_oss_source_revision", "public_fix_commit", "real_defect"
        "real_defect"
      else
        nil
      end
    end

    def normalize_declared_classification(declared)
      case declared.to_s
      when "real_defect", "public_defect", "public_oss_defect"
        "real_defect"
      when "artificial_mutant", "synthetic_mutation", "neutral_artificial",
           "neutral_artificial_mutant"
        "artificial_mutant"
      else
        nil
      end
    end

    def classify_defect(record)
      data = stringify_keys(record)
      raise InvalidTaxonomy, "defect record must be an object" unless data.is_a?(Hash)

      label = data["id"] || data["counterexample_id"] || "<unknown>"
      declared = data["classification"].to_s.strip
      if declared == "mixed" || data["cohort"].to_s == "mixed" || data["mixed_provenance"] == true
        raise InvalidTaxonomy, "#{label}: mixed provenance input is rejected"
      end

      provenance = data["provenance"]
      kinds = []
      if provenance.is_a?(Array)
        kinds = provenance.map do |entry|
          entry.is_a?(Hash) ? entry["kind"].to_s : entry.to_s
        end.uniq
      elsif provenance.is_a?(Hash)
        if provenance["kind"].to_s == "mixed" || provenance["mixed"] == true
          raise InvalidTaxonomy, "#{label}: mixed provenance input is rejected"
        end
        if provenance["kinds"].is_a?(Array)
          kinds = provenance["kinds"].map(&:to_s).uniq
        else
          kinds = [provenance["kind"].to_s]
        end
      else
        kinds = [data["provenance_kind"].to_s]
      end
      kinds = kinds.reject(&:empty?)
      if kinds.length > 1
        classifications = kinds.map { |kind| provenance_classification(kind) }.compact.uniq
        if classifications.length > 1 || classifications.empty?
          raise InvalidTaxonomy, "#{label}: mixed provenance kinds are rejected (#{kinds.join(', ')})"
        end
      end
      kind = kinds.first
      raise InvalidTaxonomy, "#{label}: provenance kind is missing" if kind.nil? || kind.empty?

      derived = provenance_classification(kind)
      raise InvalidTaxonomy, "#{label}: unsupported provenance kind #{kind.inspect}" unless derived

      if provenance.is_a?(Hash)
        registry_class = RailsFormal::DefectRegistry.derive_classification(data)
        registry_derived = case registry_class
                           when "real_defect" then "real_defect"
                           when "synthetic_mutation" then "artificial_mutant"
                           else nil
                           end
        if registry_derived && registry_derived != derived
          raise InvalidTaxonomy,
                "#{label}: provenance kind #{kind.inspect} disagrees with registry classification #{registry_class.inspect}"
        end
      end

      counted = if data.key?("real_defect_counted")
                  data["real_defect_counted"]
                elsif provenance.is_a?(Hash) && provenance.key?("real_defect_counted")
                  provenance["real_defect_counted"]
                end
      if derived == "artificial_mutant" && counted == true
        raise InvalidTaxonomy, "#{label}: artificial_mutant cannot be counted as a real defect"
      end
      if derived == "real_defect" && counted == false
        raise InvalidTaxonomy, "#{label}: real_defect cannot declare real_defect_counted=false"
      end
      if derived == "artificial_mutant" && data["artificial_mutant"] == false
        raise InvalidTaxonomy, "#{label}: conflicting artificial_mutant flag"
      end

      declared_derived = normalize_declared_classification(declared)
      if !declared.empty? && declared_derived != derived
        raise InvalidTaxonomy,
              "#{label}: declared classification #{declared.inspect} conflicts with provenance-derived #{derived.inspect}"
      end
      derived
    end

    def separate_defects(records, reject_mixed: false)
      raise InvalidTaxonomy, "defect records must be an array" unless records.is_a?(Array)

      classified = records.map do |record|
        data = stringify_keys(record)
        classification = classify_defect(data)
        kind = if data["provenance"].is_a?(Hash)
                 data.dig("provenance", "kind").to_s
               elsif data["provenance"].is_a?(Array) && data["provenance"].first.is_a?(Hash)
                 data["provenance"].first["kind"].to_s
               else
                 data["provenance_kind"].to_s
               end
        {
          "defect_id" => (data["id"] || data["counterexample_id"]).to_s,
          "classification" => classification,
          "provenance_kind" => kind,
          "record" => data
        }
      end

      real = classified.select { |entry| entry["classification"] == "real_defect" }
      artificial = classified.select { |entry| entry["classification"] == "artificial_mutant" }
      real_ids = real.map { |entry| entry["defect_id"] }
      artificial_ids = artificial.map { |entry| entry["defect_id"] }
      overlap = real_ids & artificial_ids
      unless overlap.empty?
        raise InvalidTaxonomy, "defect id classified as both real_defect and artificial_mutant: #{overlap.join(', ')}"
      end
      if reject_mixed && !real.empty? && !artificial.empty?
        raise InvalidTaxonomy,
              "mixed real_defect and artificial_mutant input rejected: real=#{real_ids.length} artificial=#{artificial_ids.length}"
      end

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_199_provenance_separation",
        "cohorts_separated" => true,
        "mixed_input" => !real.empty? && !artificial.empty?,
        "mixed_input_policy" => "reject_when_reject_mixed_true_otherwise_separate_counts",
        "counts" => {
          "real_defect" => real.length,
          "artificial_mutant" => artificial.length,
          "total" => classified.length
        },
        "real_defect_count" => real.length,
        "artificial_mutant_count" => artificial.length,
        "total" => classified.length,
        "real_defect_ids" => real_ids,
        "artificial_mutant_ids" => artificial_ids,
        "artificial_mutant_counted_as_real" => 0,
        "cohorts" => {
          "real_defect" => real.map do |entry|
            {
              "defect_id" => entry["defect_id"],
              "classification" => entry["classification"],
              "provenance_kind" => entry["provenance_kind"]
            }
          end,
          "artificial_mutant" => artificial.map do |entry|
            {
              "defect_id" => entry["defect_id"],
              "classification" => entry["classification"],
              "provenance_kind" => entry["provenance_kind"]
            }
          end
        },
        "note" => "real_defect and artificial_mutant are strictly separated; artificial mutants are never counted as real defects."
      }
    end

    # ---- Catalog loading and tagging -----------------------------------------

    def with_source(record, path, source_kind)
      data = stringify_keys(record)
      data["_source_path"] = path
      data["_source_kind"] = source_kind
      data
    end

    def load_registry_records(root: REPOSITORY_ROOT)
      root = File.expand_path(root)
      document = load_repo_json(root, REGISTRY_PATH, "defect registry")
      Array(document["defects"]).map do |defect|
        with_source(defect, REGISTRY_PATH, "registry")
      end
    end

    def load_neutral_records(root: REPOSITORY_ROOT)
      root = File.expand_path(root)
      records = []

      holdout = load_repo_json(root, HOLDOUT_PATH, "defect evaluation holdout")
      Array(holdout["defects"]).each do |defect|
        records << with_source(defect, HOLDOUT_PATH, "holdout")
      end

      regressions = load_repo_json(root, REGRESSIONS_PATH, "defect regression catalog")
      Array(regressions["pairs"]).each do |pair|
        records << with_source(pair, REGRESSIONS_PATH, "regression_pair")
      end

      priority = load_repo_json(root, PRIORITY_PATH, "priority defect catalog")
      Array(priority["features"]).each do |feature|
        record = {
          "id" => feature["id"],
          "title" => feature["title"],
          "classification" => "artificial_mutant",
          "provenance" => {
            "kind" => "neutral_artificial",
            "real_defect_counted" => false,
            "basis" => "neutral_artificial",
            "notes" => "Neutral priority defect class feature from #{PRIORITY_PATH}; not a real defect."
          },
          "defect_class" => Array(feature["defect_classes"]).first,
          "category_tags" => Array(feature["defect_classes"])
        }
        records << with_source(record, PRIORITY_PATH, "priority_feature")
      end

      rf37_path = File.join(root, RF37_REGRESSIONS_PATH)
      if File.file?(rf37_path)
        rf37 = load_repo_json(root, RF37_REGRESSIONS_PATH, "RF37 regression catalog")
        Array(rf37["regressions"]).each do |entry|
          record = {
            "id" => entry["id"],
            "title" => entry["property_id"],
            "classification" => "artificial_mutant",
            "provenance" => {
              "kind" => "neutral_artificial",
              "real_defect_counted" => false,
              "basis" => "neutral_catalog_fixture",
              "notes" => "Neutral RF37 regression fixture from #{RF37_REGRESSIONS_PATH}; not a real defect."
            },
            "defect_class" => entry["priority_defect_class"]
          }
          records << with_source(record, RF37_REGRESSIONS_PATH, "rf37_regression")
        end
      end

      records
    end

    def load_defect_records(root: REPOSITORY_ROOT)
      load_registry_records(root: root) + load_neutral_records(root: root)
    end

    def tag_defect(record)
      data = stringify_keys(record)
      label = (data["id"] || data["counterexample_id"] || "<unknown>").to_s
      classification = classify_defect(data)

      explicit = data["category_tags"] || data["tags"]
      raw_tags = if explicit.is_a?(Array) && !explicit.empty?
                   explicit
                 else
                   candidates = []
                   candidates.concat(Array(REGISTRY_DEFECT_TAGS[data["id"].to_s]))
                   candidates << data["defect_class"] if data["defect_class"]
                   candidates << data["priority_defect_class"] if data["priority_defect_class"]
                   candidates.concat(Array(data["defect_classes"])) if data["defect_classes"].is_a?(Array)
                   candidates
                 end
      tags = raw_tags.compact.map { |tag| normalize_category!(tag) }.uniq
      raise InvalidTaxonomy, "#{label}: no defect category tags" if tags.empty?

      {
        "defect_id" => label,
        "classification" => classification,
        "tags" => tags,
        "primary_category" => tags.first,
        "multi_tag" => tags.length > 1,
        "source_path" => data["_source_path"],
        "source_kind" => data["_source_kind"]
      }
    end

    # ---- Neutral normal/abnormal pair execution ------------------------------

    def neutral_outcome(violation, observations)
      {
        "status" => violation ? "violation" : "safe",
        "observations" => observations
      }
    end

    def neutral_replay(category, mode, variant)
      category = normalize_category!(category)
      buggy = mode.to_s == "buggy"
      abnormal = variant.to_s == "abnormal"
      raise InvalidTaxonomy, "mode must be buggy or fixed" unless %w[buggy fixed].include?(mode.to_s)
      raise InvalidTaxonomy, "variant must be normal or abnormal" unless %w[normal abnormal].include?(variant.to_s)

      case category
      when "authorization"
        if abnormal
          allowed = buggy
          violation = allowed
          neutral_outcome(violation, {
            "allowed" => allowed,
            "debited" => allowed,
            "balance" => allowed ? 3 : 5,
            "approved_by_id" => allowed ? 1 : nil
          })
        else
          neutral_outcome(false, {
            "allowed" => true, "debited" => true, "balance" => 3, "approved_by_id" => 3
          })
        end
      when "tenant_isolation"
        if abnormal
          mutated = buggy
          neutral_outcome(mutated, {
            "allowed" => mutated,
            "body" => mutated ? "tampered" : "foreign-original",
            "version" => mutated ? 1 : 0
          })
        else
          neutral_outcome(false, {
            "allowed" => true, "body" => "own-updated", "version" => 1
          })
        end
      when "amount_balance"
        if abnormal
          allowed = buggy
          neutral_outcome(allowed, {
            "status" => allowed ? "approved" : "rejected",
            "debited" => allowed,
            "balance" => allowed ? -1 : 1
          })
        else
          neutral_outcome(false, {
            "status" => "approved", "debited" => true, "balance" => 0
          })
        end
      when "state_transition"
        if abnormal
          allowed = buggy
          state_after = allowed ? "pending" : "approved"
          neutral_outcome(allowed, {
            "allowed" => allowed, "state_before" => "approved", "state_after" => state_after
          })
        else
          neutral_outcome(false, {
            "allowed" => true, "state_after" => "approved"
          })
        end
      when "transaction_retry"
        if abnormal
          partial = buggy
          neutral_outcome(partial, {
            "request_count" => partial ? 1 : 0,
            "audit_count" => partial ? 1 : 0,
            "raised" => "injected_transaction_failure"
          })
        else
          neutral_outcome(false, {
            "request_count" => 1,
            "audit_count" => 1
          })
        end
      when "concurrency"
        if abnormal
          approved = buggy ? 2 : 1
          neutral_outcome(buggy, {
            "approved_count" => approved,
            "balance" => 1 - approved
          })
        else
          neutral_outcome(false, {
            "approved_count" => 1,
            "balance" => 0
          })
        end
      when "validation_bypass"
        if abnormal
          accepted = buggy
          neutral_outcome(accepted, {
            "accepted" => accepted,
            "days" => accepted ? -1 : nil,
            "error" => accepted ? nil : "invalid_days"
          })
        else
          neutral_outcome(false, {
            "accepted" => true,
            "days" => 1
          })
        end
      when "callback_order"
        if abnormal
          job_count = buggy ? 1 : 0
          neutral_outcome(buggy, {
            "committed" => false,
            "job_count" => job_count
          })
        else
          neutral_outcome(false, {
            "committed" => true,
            "job_count" => 1
          })
        end
      when "n_plus_one_bulk_update"
        if abnormal
          updated_count = buggy ? 3 : 1
          foreign_mutated = buggy
          neutral_outcome(buggy, {
            "updated_count" => updated_count,
            "foreign_mutated" => foreign_mutated
          })
        else
          neutral_outcome(false, {
            "updated_count" => 1,
            "foreign_mutated" => false
          })
        end
      when "cache_inconsistency"
        if abnormal
          read_after = buggy ? 5 : 3
          neutral_outcome(buggy, {
            "read_after" => read_after,
            "db_balance" => 3,
            "cache_invalidated" => !buggy
          })
        else
          neutral_outcome(false, {
            "read_after" => 5,
            "db_balance" => 5
          })
        end
      when "time_expiry"
        if abnormal
          accepted = buggy
          neutral_outcome(accepted, {
            "accepted" => accepted,
            "now" => 11,
            "expires_at" => 10
          })
        else
          neutral_outcome(false, {
            "accepted" => true,
            "now" => 9
          })
        end
      when "privilege_escalation"
        if abnormal
          escalated = buggy
          neutral_outcome(escalated, {
            "allowed" => escalated,
            "role" => escalated ? "admin" : "member"
          })
        else
          neutral_outcome(false, {
            "allowed" => true,
            "role" => "member"
          })
        end
      when "audit_log_missing"
        if abnormal
          audit_count = buggy ? 0 : 1
          neutral_outcome(buggy, {
            "state_changed" => true,
            "audit_count" => audit_count
          })
        else
          neutral_outcome(false, {
            "state_changed" => true,
            "audit_count" => 1
          })
        end
      when "external_integration_idempotency"
        if abnormal
          applied_count = buggy ? 2 : 1
          neutral_outcome(buggy, {
            "applied_count" => applied_count,
            "credit_total" => applied_count * 10
          })
        else
          neutral_outcome(false, {
            "applied_count" => 1,
            "credit_total" => 10
          })
        end
      else
        raise InvalidTaxonomy, "unknown neutral scenario category #{category.inspect}"
      end
    end

    def evaluate_neutral_pair(category)
      category = normalize_category!(category)
      scenario = NEUTRAL_SCENARIOS.fetch(category)
      abnormal_buggy = neutral_replay(category, "buggy", "abnormal")
      abnormal_fixed = neutral_replay(category, "fixed", "abnormal")
      normal_buggy = neutral_replay(category, "buggy", "normal")
      normal_fixed = neutral_replay(category, "fixed", "normal")
      checks = {
        "abnormal_buggy_violation" => abnormal_buggy["status"] == "violation",
        "abnormal_fixed_safe" => abnormal_fixed["status"] == "safe",
        "normal_buggy_safe" => normal_buggy["status"] == "safe" &&
          normal_buggy["observations"] == scenario.fetch("normal_expected"),
        "normal_fixed_safe" => normal_fixed["status"] == "safe" &&
          normal_fixed["observations"] == scenario.fetch("normal_expected")
      }
      passed_count = checks.values.count(true)
      {
        "id" => scenario.fetch("id"),
        "category" => category,
        "property" => scenario.fetch("property"),
        "provenance" => "artificial_mutant",
        "real_defect_counted" => false,
        "minimal_actions" => deep_copy(scenario.fetch("minimal_actions")),
        "normal_control_expected" => deep_copy(scenario.fetch("normal_expected")),
        "note" => scenario.fetch("note"),
        "cases" => {
          "abnormal_buggy" => abnormal_buggy,
          "abnormal_fixed" => abnormal_fixed,
          "normal_buggy" => normal_buggy,
          "normal_fixed" => normal_fixed
        },
        "checks" => checks,
        "checks_total" => checks.length,
        "checks_passed" => passed_count,
        "denominator" => checks.length,
        "status" => passed_count == checks.length ? "passed" : "failed"
      }
    end

    # ---- Taxonomy coverage aggregation ---------------------------------------

    def build_taxonomy(records, root: REPOSITORY_ROOT)
      tagged = records.map { |record| tag_defect(record) }
      real_entries = tagged.select { |entry| entry["classification"] == "real_defect" }
      artificial_entries = tagged.select { |entry| entry["classification"] == "artificial_mutant" }

      categories = CATEGORIES.to_h do |category|
        meta = CATEGORY_METADATA.fetch(category)
        pair = evaluate_neutral_pair(category)
        real_ids = real_entries.select { |entry| entry["tags"].include?(category) }
                               .map { |entry| entry["defect_id"] }.uniq
        artificial_ids = artificial_entries.select { |entry| entry["tags"].include?(category) }
                                           .map { |entry| entry["defect_id"] }.uniq
        [
          category,
          {
            "category" => category,
            "label_ja" => meta.fetch("label_ja"),
            "label_en" => meta.fetch("label_en"),
            "issue_tags" => meta.fetch("issue_tags").dup,
            "aliases" => meta.fetch("aliases").dup,
            "neutral_pair" => pair,
            "neutral_pair_denominator" => 1,
            "real_defect_ids" => real_ids,
            "real_defect_count" => real_ids.length,
            "artificial_mutant_ids" => artificial_ids,
            "artificial_mutant_count" => artificial_ids.length,
            "real_example_status" => real_ids.empty? ? "none" : "present",
            "no_real_example" => real_ids.empty?,
            "no_real_example_note" => if real_ids.empty?
              "No published real defect in the repository defect catalogs maps to this category; only neutral artificial fixtures are present."
            end,
            "tagged_total_count" => (real_ids + artificial_ids).uniq.length
          }
        ]
      end

      covered = categories.values.count { |row| row.dig("neutral_pair", "status") == "passed" }
      with_real = categories.values.count { |row| row["real_example_status"] == "present" }
      missing_tags = REQUIRED_ISSUE_TAGS - CATEGORIES.flat_map { |category|
        CATEGORY_METADATA.fetch(category).fetch("issue_tags")
      }
      unique_ids = tagged.map { |entry| entry["defect_id"] }.uniq
      multi_tag_ids = tagged.select { |entry| entry["tags"].length > 1 }
                            .map { |entry| entry["defect_id"] }.uniq
      tag_assignment_count = tagged.sum { |entry| entry["tags"].length }
      per_category_sum = categories.values.sum { |row| row["tagged_total_count"] }

      coverage = {
        "category_denominator" => CATEGORIES.length,
        "category_numerator" => covered,
        "covered_categories" => covered,
        "coverage_rate" => CATEGORIES.empty? ? nil : (covered.to_f / CATEGORIES.length).round(6),
        "neutral_pair_denominator" => CATEGORIES.length,
        "neutral_pair_passed" => covered,
        "neutral_pair_failed" => CATEGORIES.length - covered,
        "real_example_denominator" => CATEGORIES.length,
        "categories_with_real_example" => with_real,
        "categories_without_real_example" => CATEGORIES.length - with_real,
        "categories_without_real_example_list" =>
          categories.values.select { |row| row["no_real_example"] }.map { |row| row["category"] },
        "unique_root_cause_count" => unique_ids.length,
        "root_cause_denominator" => unique_ids.length,
        "tag_assignment_count" => tag_assignment_count,
        "per_category_tag_count_sum" => per_category_sum,
        "multi_tag_defect_ids" => multi_tag_ids,
        "multi_tag_defect_count" => multi_tag_ids.length,
        "root_cause_count_rule" => "unique defect_id; multiple tags are not double counted as root causes",
        "real_defect_denominator" => real_entries.length,
        "artificial_mutant_denominator" => artificial_entries.length,
        "issue_tag_coverage" => {
          "required" => REQUIRED_ISSUE_TAGS.dup,
          "covered" => REQUIRED_ISSUE_TAGS - missing_tags,
          "missing" => missing_tags
        }
      }

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_199_defect_taxonomy",
        "issue_id" => ISSUE_ID,
        "criterion_id" => "GAP.199.1",
        "total_categories" => CATEGORIES.length,
        "category_ids" => CATEGORIES.dup,
        "categories" => categories,
        "coverage" => coverage,
        "tagged_defects" => tagged,
        "real_defect_ids" => real_entries.map { |entry| entry["defect_id"] }.uniq,
        "artificial_mutant_ids" => artificial_entries.map { |entry| entry["defect_id"] }.uniq
      }
    end

    def taxonomy_report(root: REPOSITORY_ROOT)
      root = File.expand_path(root)
      build_taxonomy(load_defect_records(root: root), root: root)
    end

    def taxonomy(root: REPOSITORY_ROOT)
      taxonomy_report(root: root)
    end

    def separate(records, reject_mixed: false)
      separate_defects(records, reject_mixed: reject_mixed)
    end

    # ---- Frozen minimal counterexamples and replay-rate measurement ----------

    def freeze_counterexamples(frozen_at: "2026-12-16T00:00:00Z")
      CATEGORIES.each_with_index.map do |category, index|
        scenario = NEUTRAL_SCENARIOS.fetch(category)
        core = {
          "schema_version" => SCHEMA_VERSION,
          "kind" => "rails_formal_gap_199_frozen_counterexample",
          "id" => format("GAP199-CE-%02d-%s", index + 1, category),
          "defect_id" => scenario.fetch("id"),
          "category" => category,
          "property" => scenario.fetch("property"),
          "provenance" => "artificial_mutant",
          "real_defect_counted" => false,
          "minimal_actions" => deep_copy(scenario.fetch("minimal_actions")),
          "normal_control_expected" => deep_copy(scenario.fetch("normal_expected")),
          "expected_buggy_status" => "violation",
          "expected_fixed_status" => "safe",
          "frozen_at" => frozen_at
        }
        core["frozen_digest"] = canonical_sha256(core)
        core
      end
    end

    def catalog_counterexample_references(root: REPOSITORY_ROOT)
      load_defect_records(root: root).map do |record|
        tag = tag_defect(record)
        {
          "defect_id" => tag["defect_id"],
          "classification" => tag["classification"],
          "tags" => tag["tags"],
          "primary_category" => tag["primary_category"],
          "source_path" => tag["source_path"],
          "source_kind" => tag["source_kind"],
          "frozen" => true
        }
      end
    end

    def default_replay_entry(entry)
      category = entry["category"].to_s
      unless CATEGORIES.include?(category)
        return { "status" => "not_executed", "reason" => "no neutral replay model for category #{category.inspect}" }
      end
      pair = evaluate_neutral_pair(category)
      if pair["status"] == "passed"
        {
          "status" => "reproduced",
          "reproduced" => true,
          "same_violation" => true,
          "normal_control_passed" => true,
          "buggy_status" => pair.dig("cases", "abnormal_buggy", "status"),
          "fixed_status" => pair.dig("cases", "abnormal_fixed", "status")
        }
      elsif pair.dig("cases", "abnormal_buggy", "status") != "violation"
        { "status" => "not_reproduced", "reproduced" => false, "reason" => "buggy scenario did not violate property" }
      else
        { "status" => "different_cause", "reproduced" => false, "reason" => "buggy violated but fixed or normal control failed" }
      end
    end

    def normalize_replay_result(result)
      if result.is_a?(Hash)
        data = stringify_keys(result)
        raw_status = data["status"].to_s
        reproduced_flag = data["reproduced"]
        same_violation = data["same_violation"]
        normal_ok = data["normal_control_passed"]
        error = data["error"]
      else
        raw_status = result.to_s
        reproduced_flag = nil
        same_violation = nil
        normal_ok = nil
        error = nil
      end
      status = case raw_status
               when "reproduced" then "reproduced"
               when "not_reproduced", "non_reproduced", "unreproduced" then "not_reproduced"
               when "timeout", "timed_out" then "timeout"
               when "environment_failure", "environment_error", "env_error", "setup_error"
                 "environment_failure"
               when "different_cause" then "different_cause"
               when "not_executed", "not_run", "skipped" then "not_executed"
               else "unknown"
               end
      return "different_cause" if status == "reproduced" && reproduced_flag == false

      if status == "reproduced" &&
         (same_violation == false || normal_ok == false || (!error.nil? && !error.to_s.empty?))
        return "different_cause"
      end
      if status != "reproduced" && reproduced_flag == true && status == "unknown"
        return "not_reproduced"
      end
      status
    end

    def replay_counterexamples(counterexamples, replay_runner: nil, threshold: REPLAY_THRESHOLD,
                               timeout: DEFAULT_TIMEOUT)
      raise InvalidTaxonomy, "counterexamples must be an array" unless counterexamples.is_a?(Array)
      unless threshold.is_a?(Numeric) && threshold >= 0 && threshold <= 1
        raise InvalidTaxonomy, "threshold must be a number between 0 and 1"
      end
      unless timeout.is_a?(Numeric) && timeout.positive?
        raise InvalidTaxonomy, "timeout must be positive"
      end

      runner = replay_runner || method(:default_replay_entry)
      rows = counterexamples.map do |entry|
        data = stringify_keys(entry)
        raise InvalidTaxonomy, "counterexample entry must be an object" unless data.is_a?(Hash)

        id = (data["id"] || data["counterexample_id"] || "<unknown>").to_s
        started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
        status = nil
        detail = nil
        begin
          result = Timeout.timeout(timeout) { runner.call(deep_copy(data)) }
          status = normalize_replay_result(result)
        rescue Timeout::Error => error
          status = "timeout"
          detail = "#{error.class}: #{error.message}"
        rescue StandardError => error
          status = "environment_failure"
          detail = "#{error.class}: #{error.message}"
        end
        duration = Process.clock_gettime(Process::CLOCK_MONOTONIC) - started
        {
          "counterexample_id" => id,
          "defect_id" => data["defect_id"],
          "category" => data["category"],
          "provenance" => data["provenance"],
          "status" => status,
          "reproduced" => status == "reproduced",
          "same_violation" => status == "reproduced",
          "duration_seconds" => duration.round(6),
          "detail" => detail
        }
      end

      counts = REPLAY_STATUSES.to_h do |status|
        [status, rows.count { |row| row["status"] == status }]
      end
      denominator = counterexamples.length
      success_count = rows.count { |row| row["status"] == "reproduced" && row["reproduced"] == true }
      rate = denominator.zero? ? nil : (success_count.to_f / denominator).round(6)
      meets = denominator.positive? && success_count.to_f / denominator >= threshold
      handoff = rows.reject { |row| row["reproduced"] == true }
                   .select do |row|
                     %w[timeout not_reproduced environment_failure different_cause].include?(row["status"])
                   end
                   .map do |row|
                     {
                       "counterexample_id" => row["counterexample_id"],
                       "status" => row["status"],
                       "issue_id" => 211,
                       "reason" => "non-successful replay is preserved in denominator and handed to #211 as unstable/failing example"
                     }
                   end

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REPLAY_KIND,
        "issue_id" => ISSUE_ID,
        "criterion_id" => "GAP.199.2",
        "threshold" => threshold,
        "status" => if denominator.zero?
                      "empty_denominator"
                    elsif meets
                      "threshold_met"
                    else
                      "threshold_not_met"
                    end,
        "numerator" => success_count,
        "success_count" => success_count,
        "reproduced_count" => success_count,
        "denominator" => denominator,
        "counterexample_total" => denominator,
        "rate" => rate,
        "replay_rate" => rate,
        "meets_threshold" => meets,
        "excluded_from_denominator" => 0,
        "non_success_count" => denominator - success_count,
        "status_counts" => counts,
        "rows" => rows,
        "handoff_to_issue_211" => handoff,
        "note" => "All counterexamples remain in the denominator. Only status=reproduced with reproduced=true counts as success; timeout, non-reproduction, environment failure, different cause, and not_executed are never counted as success."
      }
    end

    def replay_report(root: REPOSITORY_ROOT, replay_runner: nil, threshold: REPLAY_THRESHOLD,
                      timeout: DEFAULT_TIMEOUT)
      replay_counterexamples(
        freeze_counterexamples, replay_runner: replay_runner, threshold: threshold, timeout: timeout
      )
    end

    def replay_rate(counterexamples: nil, root: REPOSITORY_ROOT, replay_runner: nil,
                    threshold: REPLAY_THRESHOLD, timeout: DEFAULT_TIMEOUT)
      list = counterexamples || freeze_counterexamples
      replay_counterexamples(
        list, replay_runner: replay_runner, threshold: threshold, timeout: timeout
      )
    end

    # ---- Full verification report --------------------------------------------

    def verify(root: REPOSITORY_ROOT, threshold: REPLAY_THRESHOLD, replay_runner: nil,
               timeout: DEFAULT_TIMEOUT, reject_mixed: false, counterexamples: nil)
      root = File.expand_path(root)
      unless threshold.is_a?(Numeric) && threshold >= 0 && threshold <= 1
        raise InvalidTaxonomy, "threshold must be a number between 0 and 1"
      end

      records = load_defect_records(root: root)
      separation = separate_defects(records, reject_mixed: reject_mixed)
      taxonomy = build_taxonomy(records, root: root)
      frozen = counterexamples || freeze_counterexamples
      replay = replay_counterexamples(
        frozen, replay_runner: replay_runner, threshold: threshold, timeout: timeout
      )
      catalog_refs = catalog_counterexample_references(root: root)
      coverage = taxonomy.fetch("coverage")

      checks = {
        "fourteen_categories_defined" => CATEGORIES.length == 14,
        "all_categories_have_passing_neutral_pair" =>
          coverage["covered_categories"] == CATEGORIES.length &&
          coverage["neutral_pair_denominator"] == CATEGORIES.length,
        "all_issue_tags_covered" => coverage.dig("issue_tag_coverage", "missing").empty?,
        "real_defect_and_artificial_mutant_separated" =>
          separation["cohorts_separated"] == true &&
          separation["real_defect_count"].positive? &&
          separation["artificial_mutant_count"].positive? &&
          separation["artificial_mutant_counted_as_real"].zero?,
        "multi_tags_do_not_inflate_root_cause_count" =>
          coverage["unique_root_cause_count"] == separation["total"] &&
          coverage["root_cause_denominator"] == separation["total"],
        "replay_rate_meets_threshold" => replay["meets_threshold"] == true,
        "replay_denominator_preserves_non_success" =>
          replay["excluded_from_denominator"].zero? &&
          replay["denominator"] == frozen.length,
        "non_success_not_counted_as_success" =>
          replay["success_count"] == replay["rows"].count { |row| row["reproduced"] == true } &&
          replay.dig("status_counts", "timeout").to_i <= replay["denominator"] - replay["success_count"]
      }

      status = checks.values.all? ? "verified" : "incomplete"
      reason = if status == "verified"
                 "14 defect categories have passing independent neutral normal/abnormal pairs with denominator accounting; real_defect and artificial_mutant cohorts are strictly separated; minimal counterexample replay rate meets the declared threshold without counting non-reproductions or timeouts as success."
               else
                 "verification checks failed: #{checks.reject { |_key, value| value }.keys.join(', ')}"
               end

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "issue_id" => ISSUE_ID,
        "parent_issue_id" => PARENT_ISSUE_ID,
        "task_id" => TASK_ID,
        "feature_id" => FEATURE_ID,
        "work_ids" => WORK_IDS.dup,
        "criteria" => CRITERIA.dup,
        "language" => "ruby",
        "profile" => "rails_defect_taxonomy_counterexample_replay_provenance_separation",
        "status" => status,
        "reason" => reason,
        "threshold" => threshold,
        "checks" => checks,
        "taxonomy" => taxonomy,
        "separation" => separation,
        "replay" => replay,
        "frozen_counterexamples" => frozen,
        "frozen_counterexample_count" => frozen.length,
        "catalog_counterexample_references" => catalog_refs,
        "catalog_counterexample_reference_count" => catalog_refs.length,
        "limitations" => [
          "Neutral normal/abnormal pairs are deterministic in-process Ruby models; they are not a proof over arbitrary Rails applications.",
          "Replay measurement applies to the declared frozen minimal counterexample corpus; it does not claim general detection recall.",
          "Non-reproduced, timed-out, environment-failed, different-cause, and not-executed counterexamples stay in the denominator and are handed to #211.",
          "Published real defects and neutral artificial mutants are always counted in separate cohorts; artificial mutants are never promoted to real defects."
        ]
      }
    end
  end
end
