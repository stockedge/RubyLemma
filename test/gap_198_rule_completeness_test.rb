# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/gap_198_rule_completeness"
require_relative "../lib/rails_formal/validation"

class Gap198RuleCompletenessTest < Minitest::Test
  M = RailsFormal::Gap198RuleCompleteness
  ROOT = File.expand_path("..", __dir__)
  TOOL = File.join(ROOT, "tools", "gap_198_rule_completeness.rb")

  def setup
    @temp_dirs = []
  end

  def teardown
    @temp_dirs.reverse_each { |dir| FileUtils.rm_rf(dir) if File.exist?(dir) }
  end

  def write(root, relative, content)
    path = File.join(root, relative)
    FileUtils.mkdir_p(File.dirname(path))
    File.write(path, content, encoding: "utf-8")
    path
  end

  def populate_fixture(root)
    write(root, "app/models/concerns/approval_state.rb", <<~RUBY)
      # frozen_string_literal: true

      module ApprovalState
        extend ActiveSupport::Concern

        def approval_allowed?(actor)
          actor.role == "manager"
        end

        included do
          validates :requested_days, numericality: { greater_than_or_equal_to: 0 }
        end
      end
    RUBY
    write(root, "app/models/leave_request.rb", <<~RUBY)
      # frozen_string_literal: true

      class LeaveRequest < ApplicationRecord
        include ApprovalState
        has_many :approval_events
        before_create :ensure_pending_state
        validates :requester_id, presence: true
        scope :approved, -> { where.not(approved_at: nil) }
        default_scope { where(tenant_id: Current.tenant_id) }

        def approved?
          !approved_at.nil?
        end

        def ensure_pending_state
          self.status = "pending"
        end

        def balance_sufficient?(used, requested_days, total)
          used + requested_days <= total
        end
      end
    RUBY
    write(root, "app/models/approval_event.rb", <<~RUBY)
      # frozen_string_literal: true

      class ApprovalEvent < ApplicationRecord
        belongs_to :leave_request
      end
    RUBY
    write(root, "app/policies/leave_policy.rb", <<~RUBY)
      # frozen_string_literal: true

      class LeavePolicy
        def self.authorize_leave?(actor, owner)
          actor.role == "manager" && actor.department == owner.department
        end

        def self.fee_cap?(amount)
          amount <= 250
        end

        def self.legacy_fee_cap?(amount)
          amount <= 200
        end
      end
    RUBY
    write(root, "app/services/fee_service.rb", <<~RUBY)
      # frozen_string_literal: true

      class FeeService
        def self.fee(amount)
          amount / 10 + (amount < 375 ? 5 : 3)
        end

        def self.waive_fee?(amount)
          amount <= 250
        end

        def self.legacy_fee?(amount)
          amount <= 200
        end
      end
    RUBY
    write(root, "app/jobs/sync_leave_job.rb", <<~RUBY)
      # frozen_string_literal: true

      class SyncLeaveJob
        def perform(request_id)
          LeaveRequest.find(request_id).update!(status: "synced")
        end
      end
    RUBY
    write(root, "app/controllers/leave_requests_controller.rb", <<~RUBY)
      # frozen_string_literal: true

      class LeaveRequestsController < ApplicationController
        before_action :authenticate_actor!

        def create
          permitted = params.require(:leave_request).permit(:amount, :requested_days)
          return head :forbidden unless LeavePolicy.authorize_leave?(current_user, owner)
          return head :bad_request unless permitted[:amount] <= 250
          fee = FeeService.fee(permitted[:amount])
          if FeatureFlag.enabled?(:auto_approve)
            ExternalPayrollClient.submit(permitted)
          end
          render json: { fee: fee }, status: :ok
        end

        def dispatch_authorization(action)
          public_send(action, current_user)
        end

        private

        def authenticate_actor!
          head :unauthorized unless current_user
        end
      end
    RUBY
    write(root, "db/structure.sql", <<~SQL)
      CREATE TABLE leave_requests (
        id INTEGER PRIMARY KEY,
        requester_id INTEGER NOT NULL,
        requested_days INTEGER NOT NULL CHECK (requested_days >= 0),
        approved_at TIMESTAMP
      );

      CREATE UNIQUE INDEX idx_leave_requests_requester ON leave_requests (requester_id);
    SQL
    write(root, "db/migrate/20261215000001_create_leave_requests.rb", <<~RUBY)
      # frozen_string_literal: true

      class CreateLeaveRequests < ActiveRecord::Migration[8.0]
        def change
          create_table :leave_requests do |t|
            t.integer :requested_days, null: false
            t.integer :approver_id
            t.timestamps
          end
          add_index :leave_requests, [:requester_id, :requested_days], unique: true
        end
      end
    RUBY
    write(root, "spec/leave_request_spec.rb", <<~RUBY)
      # frozen_string_literal: true

      RSpec.describe LeaveRequest do
        it "rejects negative requested days" do
          expect(LeaveRequest.new(requested_days: -1)).not_to be_valid
        end
      end
    RUBY
    write(root, "config/routes.rb", <<~RUBY)
      Rails.application.routes.draw do
        get "/leave_requests", to: "leave_requests#index"
        post "/leave_requests", to: "leave_requests#create"
      end
    RUBY
    write(root, "Gemfile.lock", <<~LOCK)
      GEM
        remote: https://rubygems.org/
        specs:
          rails (8.0.5.2)

      PLATFORMS
        ruby

      DEPENDENCIES
        rails
    LOCK
  end

  def with_fixture
    dir = Dir.mktmpdir("gap198-fixture")
    @temp_dirs << dir
    populate_fixture(dir)
    yield dir
  end

  def copy_fixture(source)
    dir = Dir.mktmpdir("gap198-copy")
    @temp_dirs << dir
    FileUtils.cp_r(File.join(source, "."), dir)
    dir
  end

  def gt_rule(id, kind, path, line, symbol, statement)
    {
      "id" => id, "kind" => kind,
      "statement" => statement,
      "source" => { "path" => path, "line" => line, "symbol" => symbol }
    }
  end

  # Independent ground truth authored from the neutral fixture contract,
  # deliberately not generated from Extractor output.
  def ground_truth(app_id = "neutral_tenant_approval")
    concerns = "app/models/concerns/approval_state.rb"
    model = "app/models/leave_request.rb"
    policy = "app/policies/leave_policy.rb"
    service = "app/services/fee_service.rb"
    job = "app/jobs/sync_leave_job.rb"
    controller = "app/controllers/leave_requests_controller.rb"
    schema = "db/structure.sql"
    migration = "db/migrate/20261215000001_create_leave_requests.rb"
    rules = [
      gt_rule("GT-CONCERN-AUTH", "authorization", concerns, 6, "approval_allowed?", "Manager role gates approval in concern"),
      gt_rule("GT-CONCERN-VALIDATION", "validation", concerns, 11, "requested_days", "Requested days must be non-negative"),
      gt_rule("GT-CALLBACK-BEFORE-CREATE", "callback", model, 6, "ensure_pending_state", "New requests start pending"),
      gt_rule("GT-MODEL-VALIDATION", "validation", model, 7, "requester_id", "Requester is required"),
      gt_rule("GT-SCOPE-APPROVED", "scope", model, 8, "approved", "Approved scope excludes NULL approved_at"),
      gt_rule("GT-SCOPE-DEFAULT", "scope", model, 9, "default_scope", "Default scope is tenant bounded"),
      gt_rule("GT-MODEL-APPROVED", "approval", model, 11, "approved?", "A request is approved iff approved_at is present"),
      gt_rule("GT-MODEL-BALANCE", "calculation", model, 19, "balance_sufficient?", "Used plus requested must not exceed total"),
      gt_rule("GT-POLICY-AUTH", "authorization", policy, 4, "authorize_leave?", "Managers authorize same-department leave"),
      gt_rule("GT-POLICY-FEE-CAP", "calculation", policy, 8, "fee_cap?", "Policy fee cap is 250"),
      gt_rule("GT-POLICY-LEGACY-FEE", "calculation", policy, 12, "legacy_fee_cap?", "Legacy policy cap is 200"),
      gt_rule("GT-SERVICE-FEE", "calculation", service, 4, "fee", "Fee is amount/10 plus tier adjustment"),
      gt_rule("GT-SERVICE-WAIVE", "calculation", service, 8, "waive_fee?", "Fee is waived up to 250"),
      gt_rule("GT-SERVICE-LEGACY", "calculation", service, 12, "legacy_fee?", "Legacy fee rule is 200"),
      gt_rule("GT-JOB-PERFORM", "job", job, 4, "perform", "Sync job updates the request status"),
      gt_rule("GT-INPUT-STRONG", "input_contract", controller, 7, "permit", "Strong params permit amount and requested_days"),
      gt_rule("GT-CALLBACK-BEFORE-ACTION", "callback", controller, 4, "authenticate_actor!", "Controller authenticates actor"),
      gt_rule("GT-GUARD-CAP", "calculation", controller, 9, "<=", "Controller rejects amounts above 250"),
      gt_rule("GT-FEATURE-FLAG", "feature_flag", controller, 11, "enabled?", "Auto approve is flag gated"),
      gt_rule("GT-EXTERNAL-CONTRACT", "external_contract", controller, 12, "submit", "External payroll receives only gated submissions"),
      gt_rule("GT-DYNAMIC-DISPATCH", "dynamic_dispatch", controller, 18, "public_send", "Authorization action is dynamically dispatched and unresolved"),
      gt_rule("GT-DB-NOT-NULL", "db_constraint", schema, 3, "NOT NULL", "Requester id is NOT NULL"),
      gt_rule("GT-DB-CHECK", "db_constraint", schema, 4, "CHECK", "Requested days has DB CHECK >= 0"),
      gt_rule("GT-DB-UNIQUE", "db_constraint", schema, 8, "UNIQUE", "Requester id has a unique index"),
      gt_rule("GT-MIGRATION-UNIQUE", "db_constraint", migration, 10, "unique_index", "Migration adds unique composite index")
    ]
    {
      "schema_version" => 1,
      "kind" => M::GROUND_TRUTH_KIND,
      "application" => { "id" => app_id, "language" => "ruby", "framework" => "rails_subset" },
      "provenance" => {
        "method" => "independent_manual_source_review_before_extraction",
        "reviewer" => "independent_fixture_author",
        "derived_from_extractor" => false,
        "reviewed_at" => "2026-12-16"
      },
      "rules" => rules,
      "expected_leak_patterns" => M::LEAK_PATTERNS.dup
    }
  end

  def run_cli(*args)
    Open3.capture3(RbConfig.ruby, TOOL, *args, chdir: ROOT)
  end

  def test_extraction_reuses_inventory_and_reports_leak_patterns_coverage_and_dependencies
    with_fixture do |dir|
      extraction = M.extract(root: dir, repository: "neutral_tenant_approval", timeout: 60)
      assert_same extraction, M.validate_extraction!(extraction)
      assert_equal 198, extraction.fetch("issue_id")
      assert_equal M::EXTRACTION_KIND, extraction.fetch("kind")
      assert_equal "static_read_only", extraction.fetch("mode")
      assert_equal false, extraction.dig("tool", "llm_used")
      assert_equal false, extraction.dig("tool", "target_ruby_executed")

      assert_equal "RailsFormal::ReadOnlyInventory", extraction.dig("reuse", "read_only_inventory", "module")
      assert_equal true, extraction.dig("reuse", "read_only_inventory", "denominators", "files", "balanced")
      assert_equal "RailsFormal::BusinessRuleInventory", extraction.dig("reuse", "business_rule_inventory", "module")
      refute_equal "unavailable", extraction.dig("reuse", "business_rule_inventory", "status")

      M::LEAK_PATTERNS.each do |pattern|
        entry = extraction.fetch("leak_patterns").fetch(pattern)
        assert_equal true, entry.fetch("detected"), pattern
        assert_equal true, entry.dig("denominator", "balanced"), pattern
        assert_operator entry.dig("denominator", "total"), :>, 0, pattern
      end
      callbacks = extraction.dig("leak_patterns", "callbacks", "items")
      assert_includes callbacks.map { |item| item["macro"] }, "before_create"
      assert_includes callbacks.map { |item| item["macro"] }, "before_action"
      assert callbacks.any? { |item| item["path"] == "app/controllers/leave_requests_controller.rb" }
      concerns = extraction.dig("leak_patterns", "concerns", "items")
      assert concerns.any? { |item| item["kind"] == "concern_definition" && item["path"] == "app/models/concerns/approval_state.rb" }
      assert concerns.any? { |item| item["kind"] == "concern_include" && item["name"] == "ApprovalState" && item["target_path"] == "app/models/concerns/approval_state.rb" }
      scopes = extraction.dig("leak_patterns", "scopes", "items")
      assert scopes.any? { |item| item["name"] == "default_scope" && item["default_scope"] == true && item["deferred_sql"] == true }
      assert scopes.any? { |item| item["name"] == "approved" && item["deferred_sql"] == true }
      services = extraction.dig("leak_patterns", "service_objects", "items")
      assert services.any? { |item| item["path"] == "app/services/fee_service.rb" && item["methods"].include?("fee") }
      delegation = extraction.dig("leak_patterns", "policy_delegation", "items")
      assert delegation.any? { |item| item["receiver"] == "LeavePolicy" && item["name"] == "authorize_leave?" && item["status"] == "resolved" }
      dynamic = extraction.dig("leak_patterns", "dynamic_dispatch", "items")
      assert_equal 1, dynamic.length
      assert_equal "public_send", dynamic.first.fetch("call")
      assert_equal "dynamic_unresolved", dynamic.first.fetch("status")
      assert_equal 18, dynamic.first.dig("source", "line")

      coverage = extraction.fetch("coverage").fetch("areas")
      M::COVERAGE_AREAS.each do |area|
        entry = coverage.fetch(area)
        assert_equal true, entry.dig("denominator", "balanced"), area
      end
      assert_operator coverage.dig("controller_strong_params", "denominator", "analyzed"), :>, 0
      assert_operator coverage.dig("validation_callback", "denominator", "analyzed"), :>, 0
      assert_operator coverage.dig("scope_lazy_sql_null_db_constraint", "denominator", "analyzed"), :>, 0
      assert_operator coverage.dig("authorization", "denominator", "analyzed"), :>, 0
      assert_operator coverage.dig("authorization", "denominator", "dynamic"), :>, 0
      assert_operator coverage.dig("job", "denominator", "analyzed"), :>, 0
      assert_operator coverage.dig("feature_flag", "denominator", "analyzed"), :>, 0
      assert_operator coverage.dig("dsl", "denominator", "analyzed"), :>, 0
      assert_operator coverage.dig("rspec", "denominator", "analyzed"), :>, 0
      assert_operator coverage.dig("external_contract", "denominator", "analyzed"), :>, 0
      assert_empty extraction.fetch("unparsed_regions")

      graph = extraction.fetch("dependency_graph")
      node_kinds = graph.fetch("nodes").map { |node| node["kind"] }.uniq
      %w[model policy service migration callback concern controller].each do |kind|
        assert_includes node_kinds, kind
      end
      edge_kinds = graph.fetch("edges").map { |edge| edge["kind"] }.uniq
      %w[callback_invokes policy_delegation service_call includes_concern migration_schema_dependency model_reference dynamic_dispatch].each do |kind|
        assert_includes edge_kinds, kind
      end
      assert_empty graph.fetch("cycles")
      assert_operator graph.dig("counts", "unresolved_edges"), :>=, 1
      assert graph.fetch("unresolved_edges").any? { |edge| edge["kind"] == "dynamic_dispatch" && edge["status"] == "dynamic_unresolved" }

      traceability = extraction.fetch("traceability")
      refute_empty traceability.fetch("predicate_duplicates")
      duplicate = traceability.fetch("predicate_duplicates").find { |row| row["normalized_expression"] == "amount <= 250" }
      refute_nil duplicate
      assert_operator duplicate.fetch("sites").length, :>=, 2
      duplicate.fetch("sites").each do |site|
        assert_includes %w[app/policies/leave_policy.rb app/services/fee_service.rb], site["path"]
        assert_match(/\A[0-9a-f]{64}\z/, site["sha256"])
      end
      contradiction = traceability.fetch("predicate_contradictions").find { |row| row["witness"].keys == ["amount"] }
      refute_nil contradiction
      assert_equal 201, contradiction.dig("witness", "amount")
      assert_operator contradiction.fetch("expressions").length, :>=, 2
      assert_equal "not_run", traceability.dig("execution_trace", "status")
      assert_equal "not_run", extraction.dig("execution_trace", "status")

      rules = extraction.fetch("extracted_rules")
      assert_equal rules.length, rules.map { |rule| rule["id"] }.uniq.length
      rules.each do |rule|
        assert_operator rule.dig("source", "line"), :>=, 1
        assert_operator rule.dig("source", "end_line"), :>=, rule.dig("source", "line")
        assert_match(/\A[0-9a-f]{64}\z/, rule.dig("source", "sha256"))
      end
      dynamic_rule = rules.find { |rule| rule["kind"] == "dynamic_dispatch" }
      refute_nil dynamic_rule
      assert_equal "dynamic_unresolved", dynamic_rule.fetch("status")
    end
  end

  def test_independent_ground_truth_adjudication_precision_recall_fp_fn_partial_undetermined
    with_fixture do |dir|
      extraction = M.extract(root: dir, repository: "neutral_tenant_approval", timeout: 60)
      truth = ground_truth
      evaluation = M.evaluate(extraction, truth)
      assert_equal M::EVALUATION_KIND, evaluation.fetch("kind")
      assert_equal 198, evaluation.fetch("issue_id")

      counts = evaluation.fetch("counts")
      expected_total = truth.fetch("rules").length
      assert_equal expected_total, counts.fetch("ground_truth_total")
      assert_equal extraction.fetch("extracted_rules").length, counts.fetch("extracted_total")
      assert_equal 0, counts.fetch("false_positive"), evaluation.fetch("divergence").inspect
      assert_equal 0, counts.fetch("false_negative"), evaluation.fetch("divergence").inspect
      assert_equal 0, counts.fetch("partial_match")
      assert_operator counts.fetch("true_positive"), :>, 20
      assert_equal 1, counts.fetch("undetermined")
      assert_equal counts["true_positive"], counts["tp"]
      assert_equal counts["false_positive"], counts["fp"]
      assert_equal counts["false_negative"], counts["fn"]

      rows = evaluation.fetch("adjudications")
      gt_ids = rows.filter_map { |row| row["ground_truth_id"] }
      ex_ids = rows.filter_map { |row| row["extracted_id"] }
      assert_equal gt_ids.length, gt_ids.uniq.length, "ground-truth adjudication must be one-to-one"
      assert_equal ex_ids.length, ex_ids.uniq.length, "extraction adjudication must be one-to-one"
      undetermined = rows.find { |row| row["verdict"] == "undetermined" }
      refute_nil undetermined
      assert_equal "GT-DYNAMIC-DISPATCH", undetermined["ground_truth_id"]
      assert_equal "dynamic_dispatch", undetermined["kind"]
      assert_equal "dynamic_unresolved", undetermined["extracted_status"]
      assert_equal "app/controllers/leave_requests_controller.rb", undetermined.dig("extracted_source", "path")

      metrics = evaluation.fetch("metrics")
      assert_equal counts["true_positive"], metrics.dig("precision", "numerator")
      assert_equal counts["extracted_total"], metrics.dig("precision", "denominator")
      assert_equal counts["true_positive"], metrics.dig("recall", "numerator")
      assert_equal counts["ground_truth_total"], metrics.dig("recall", "denominator")
      assert_in_delta counts["true_positive"].to_f / counts["extracted_total"], metrics.dig("precision", "value"), 0.0001
      assert_in_delta counts["true_positive"].to_f / counts["ground_truth_total"], metrics.dig("recall", "value"), 0.0001
      assert_equal counts["false_negative"], metrics["false_negatives"]
      assert_equal counts["false_positive"], metrics["false_positives"]

      assert_equal "incomplete", evaluation.fetch("status")
      assert_includes evaluation.fetch("gaps"), "undetermined_extractions_present"
      assert_equal false, evaluation.dig("divergence", "hidden")
      application = evaluation.fetch("applications").fetch("neutral_tenant_approval")
      assert_equal counts, application.fetch("counts")
      assert_equal metrics, application.fetch("metrics")

      M::LEAK_PATTERNS.each do |pattern|
        row = evaluation.fetch("leak_patterns").fetch(pattern)
        assert_equal true, row.fetch("detected"), pattern
        assert_equal true, row.dig("denominator", "balanced"), pattern
      end

      # Partial match is preserved separately and is not counted as a success.
      partial_truth = M.deep_copy(truth)
      partial_rule = partial_truth.fetch("rules").find { |rule| rule["id"] == "GT-POLICY-FEE-CAP" }
      partial_rule.fetch("source")["line"] = 99
      partial_eval = M.evaluate(extraction, partial_truth)
      assert_equal 1, partial_eval.dig("counts", "partial_match")
      assert_equal 1, partial_eval.fetch("adjudications").count { |row| row["verdict"] == "partial_match" }
      assert_equal "divergence_detected", partial_eval.fetch("status")
      partial_row = partial_eval.fetch("divergence").fetch("partial_matches").first
      assert_equal "GT-POLICY-FEE-CAP", partial_row["ground_truth_id"]
      assert_includes partial_row.fetch("mismatched_fields"), "source_line"
    end
  end

  def test_injected_false_positive_and_false_negative_lower_precision_and_recall_and_are_not_hidden
    with_fixture do |dir|
      extraction = M.extract(root: dir, repository: "neutral_tenant_approval", timeout: 60)
      truth = ground_truth
      baseline = M.evaluate(extraction, truth)

      extra_rule = {
        "kind" => "authorization", "status" => "extracted", "symbol" => "ghost_rule?",
        "source" => {
          "path" => "app/models/leave_request.rb", "line" => 2, "column" => 0,
          "end_line" => 2, "end_column" => 0, "sha256" => "0" * 64, "snippet" => "spurious extra rule"
        }
      }
      with_extra = M.inject_extraction(extraction, extra_rules: [extra_rule])
      extra_eval = M.evaluate(with_extra, truth)
      assert_operator baseline.dig("metrics", "precision", "value"), :>, extra_eval.dig("metrics", "precision", "value")
      assert_equal baseline.dig("counts", "false_positive") + 1, extra_eval.dig("counts", "false_positive")
      assert_equal "divergence_detected", extra_eval.fetch("status")
      assert_equal false, extra_eval.dig("divergence", "hidden")
      fp_row = extra_eval.dig("divergence", "false_positives").first
      assert_equal "EX-INJECT-0001", fp_row.fetch("extracted_id")
      assert_includes extra_eval.fetch("gaps"), "false_positives_present"

      matched_row = baseline.fetch("adjudications").find { |row| row["verdict"] == "true_positive" }
      with_missing = M.inject_extraction(extraction, remove_rule_ids: [matched_row.fetch("extracted_id")])
      missing_eval = M.evaluate(with_missing, truth)
      assert_operator baseline.dig("metrics", "recall", "value"), :>, missing_eval.dig("metrics", "recall", "value")
      assert_equal baseline.dig("counts", "false_negative") + 1, missing_eval.dig("counts", "false_negative")
      assert_equal "divergence_detected", missing_eval.fetch("status")
      fn_ids = missing_eval.dig("divergence", "false_negatives").map { |row| row["ground_truth_id"] }
      assert_includes fn_ids, matched_row.fetch("ground_truth_id")
      assert_includes missing_eval.fetch("gaps"), "false_negatives_present"

      absent_ground_truth = {
        "kind" => "job", "statement" => "unseen business rule not present in extraction",
        "source" => { "path" => "app/jobs/sync_leave_job.rb", "line" => 6, "symbol" => "unseen" }
      }
      with_absent = M.inject_ground_truth(truth, extra_rules: [absent_ground_truth])
      absent_eval = M.evaluate(extraction, with_absent)
      assert_operator baseline.dig("metrics", "recall", "value"), :>, absent_eval.dig("metrics", "recall", "value")
      assert_equal baseline.dig("counts", "false_negative") + 1, absent_eval.dig("counts", "false_negative")
      assert_equal "divergence_detected", absent_eval.fetch("status")
    end
  end

  def test_unparsed_and_dynamic_regions_are_explicit_and_never_pass
    with_fixture do |dir|
      marker = File.join(dir, "executed.marker")
      write(dir, "app/models/execution_trap.rb", <<~RUBY)
        File.write(#{marker.inspect}, "executed")
        raise "target Ruby must not be loaded"
      RUBY
      write(dir, "app/models/broken_business.rb", <<~RUBY)
        class BrokenBusiness
          def oops(
        end
      RUBY

      extraction = M.extract(root: dir, repository: "neutral_tenant_approval", timeout: 60)
      refute File.exist?(marker), "target Ruby code was executed"
      assert_equal "incomplete", extraction.fetch("status")
      assert_includes extraction.fetch("gaps"), "unparsed_regions_present"
      assert_includes extraction.fetch("gaps"), "dynamic_dispatch_unresolved_present"
      unparsed = extraction.fetch("unparsed_regions")
      assert unparsed.any? { |row| row["path"] == "app/models/broken_business.rb" && row["status"] == "unparsed" }
      areas = extraction.fetch("coverage").fetch("areas")
      %w[validation_callback scope_lazy_sql_null_db_constraint authorization].each do |area|
        assert_operator areas.dig(area, "denominator", "unparsed"), :>, 0, area
      end
      assert_operator areas.dig("authorization", "denominator", "dynamic"), :>, 0
      assert_equal "incomplete", areas.dig("authorization", "status")

      evaluation = M.evaluate(extraction, ground_truth)
      assert_includes evaluation.fetch("gaps"), "unparsed_regions_present"
      refute_equal "complete", evaluation.fetch("status")
      refute_equal "complete", M.run(root: dir, ground_truth: ground_truth, timeout: 60).fetch("status")
    end
  end

  def test_change_impact_tracks_callbacks_scopes_service_policy_migration_and_dynamic_unresolved
    with_fixture do |dir|
      baseline = M.extract(root: dir, repository: "neutral_tenant_approval", timeout: 60)
      modified = copy_fixture(dir)
      model_path = "app/models/leave_request.rb"
      controller_path = "app/controllers/leave_requests_controller.rb"
      model_file = File.join(modified, model_path)
      model_text = File.read(model_file, encoding: "utf-8")
      model_text = model_text.sub("default_scope { where(tenant_id: Current.tenant_id) }",
                                  "default_scope { where(tenant_id: Current.other_tenant_id) }")
      File.write(model_file, model_text, encoding: "utf-8")
      controller_file = File.join(modified, controller_path)
      controller_text = File.read(controller_file, encoding: "utf-8")
      controller_text = controller_text.sub("before_action :authenticate_actor!", "skip_before_action :authenticate_actor!")
      File.write(controller_file, controller_text, encoding: "utf-8")

      current = M.extract(root: modified, repository: "neutral_tenant_approval", timeout: 60)
      impact = M.impact_analysis(
        current, changed_paths: [model_path, controller_path], baseline_extraction: baseline
      )
      assert_equal M::IMPACT_KIND, impact.fetch("kind")
      assert_equal "complete_for_declared_graph", impact.fetch("status")
      assert_equal true, impact.dig("guarantee", "downgraded")
      assert_equal "degraded_requires_recheck", impact.dig("guarantee", "after")
      assert_equal true, impact.dig("guarantee", "recheck_required")
      reasons = impact.dig("guarantee", "reasons")
      assert_includes reasons, "changed_callback_or_scope_rule"
      assert_includes reasons, "changed_rule_source"
      assert_includes reasons, "dynamic_call_unresolved"
      assert_equal "unresolved", impact.dig("dynamic_unresolved", "status")
      assert_operator impact.dig("dynamic_unresolved", "dynamic_dispatch_count"), :>, 0

      affected_kinds = impact.fetch("affected_rules").map { |rule| rule["kind"] }
      assert_includes affected_kinds, "scope"
      assert_includes affected_kinds, "callback"
      changed_pairs = impact.fetch("changed_rules_from_baseline").map { |row| [row["kind"], row["symbol"]] }
      assert_includes changed_pairs, ["scope", "default_scope"]
      assert_includes changed_pairs, ["callback", "authenticate_actor!"]
      assert impact.fetch("checks_to_run").any? { |check| check["id"].start_with?("recheck:") }

      service_impact = M.impact_analysis(baseline, changed_paths: ["app/services/fee_service.rb"])
      assert_includes service_impact.fetch("affected_nodes").map { |node| node["path"] }, controller_path
      assert_includes service_impact.fetch("affected_rules").map { |rule| rule.dig("source", "path") }, controller_path

      policy_impact = M.impact_analysis(baseline, changed_paths: ["app/policies/leave_policy.rb"])
      assert_includes policy_impact.fetch("affected_nodes").map { |node| node["path"] }, controller_path

      migration_impact = M.impact_analysis(
        baseline, changed_paths: ["db/migrate/20261215000001_create_leave_requests.rb"]
      )
      assert_includes migration_impact.fetch("affected_nodes").map { |node| node["path"] }, model_path
      assert_includes migration_impact.fetch("affected_rules").map { |rule| rule.dig("source", "path") }, model_path

      concern_impact = M.impact_analysis(baseline, changed_paths: ["app/models/concerns/approval_state.rb"])
      assert_includes concern_impact.fetch("affected_rules").map { |rule| rule.dig("source", "path") }, model_path

      unmapped = M.impact_analysis(baseline, changed_paths: ["app/models/not_in_graph.rb"])
      assert_equal "partial_unmapped_changes", unmapped.fetch("status")
      assert_includes unmapped.fetch("unmapped_paths"), "app/models/not_in_graph.rb"
      assert_equal true, unmapped.dig("guarantee", "downgraded")
      assert_includes unmapped.dig("guarantee", "reasons"), "unmapped_changed_path"
    end
  end

  def test_ground_truth_independence_and_tampered_artifacts_are_rejected
    with_fixture do |dir|
      extracted = M.extract(root: dir, repository: "neutral_tenant_approval", timeout: 60)
      truth = ground_truth
      assert_equal "valid", M.validate_report!(truth).fetch("status")
      assert_equal "valid", M.validate_report!(extracted).fetch("status")

      derived = M.deep_copy(truth)
      derived.fetch("provenance")["derived_from_extractor"] = true
      error = assert_raises(M::InvalidInput) { M.evaluate(extracted, derived) }
      assert_includes error.message, "independently authored"

      escaped = M.deep_copy(truth)
      escaped.fetch("rules").first.fetch("source")["path"] = "../outside.rb"
      assert_raises(M::InvalidInput) { M.validate_ground_truth!(escaped) }

      unbalanced = M.deep_copy(extracted)
      unbalanced.dig("coverage", "areas", "authorization", "denominator")["total"] += 1
      assert_raises(M::InvalidInput) { M.validate_extraction!(unbalanced) }

      unknown_edge = M.deep_copy(extracted)
      unknown_edge.fetch("dependency_graph").fetch("edges").first["to"] = "node:missing"
      assert_raises(M::InvalidInput) { M.validate_extraction!(unknown_edge) }
    end
  end

  def test_cli_help_scan_evaluate_impact_validate_and_exit_codes
    stdout, stderr, status = run_cli("--help")
    assert_equal 0, status.exitstatus, stderr
    assert_includes stdout, "Usage:"
    assert_includes stdout, "Issue #198 GAP.198.1-GAP.198.3"
    assert_includes stdout, "independent ground truth"
    assert_includes stdout, "Exit codes: 0 success, 2 invalid input/options"

    with_fixture do |dir|
      truth_dir = Dir.mktmpdir("gap198-truth")
      @temp_dirs << truth_dir
      truth_path = File.join(truth_dir, "ground_truth.json")
      File.write(truth_path, JSON.pretty_generate(ground_truth), encoding: "utf-8")

      scan_out, scan_err, scan_status = run_cli("scan", "--root", dir, "--repository", "neutral_tenant_approval", "--format", "text")
      assert_equal 0, scan_status.exitstatus, scan_err
      assert_includes scan_out, "kind: rails_formal_gap_198_extraction"
      assert_includes scan_out, "leak_pattern callbacks:"
      assert_includes scan_out, "coverage controller_strong_params:"

      eval_out, eval_err, eval_status = run_cli(
        "evaluate", "--root", dir, "--ground-truth", truth_path, "--repository", "neutral_tenant_approval"
      )
      assert_equal 0, eval_status.exitstatus, eval_err
      report = JSON.parse(eval_out)
      assert_equal 198, report.fetch("issue_id")
      assert_equal M::REPORT_KIND, report.fetch("kind")
      assert_equal "incomplete", report.fetch("status")
      assert_equal 24, report.dig("metrics", "precision", "numerator")
      assert_equal 25, report.dig("metrics", "precision", "denominator")
      assert_equal 24, report.dig("metrics", "recall", "numerator")
      assert_equal 25, report.dig("metrics", "recall", "denominator")
      assert_includes report.fetch("gaps"), "undetermined_extractions_present"

      output_dir = Dir.mktmpdir("gap198-output")
      @temp_dirs << output_dir
      output_path = File.join(output_dir, "report.json")
      out_summary, out_err, out_status = run_cli(
        "evaluate", "--root", dir, "--ground-truth", truth_path, "--output", output_path
      )
      assert_equal 0, out_status.exitstatus, out_err
      summary = JSON.parse(out_summary)
      assert_equal Digest::SHA256.file(output_path).hexdigest, summary.fetch("output_sha256")
      written = JSON.parse(File.read(output_path, encoding: "utf-8"))
      assert_equal M::REPORT_KIND, written.fetch("kind")

      validate_out, validate_err, validate_status = run_cli("validate", "--input", output_path)
      assert_equal 0, validate_status.exitstatus, validate_err
      assert_equal "valid", JSON.parse(validate_out).fetch("status")

      extraction_dir = Dir.mktmpdir("gap198-extraction")
      @temp_dirs << extraction_dir
      extraction_path = File.join(extraction_dir, "extraction.json")
      File.write(extraction_path, JSON.pretty_generate(written.fetch("extraction")), encoding: "utf-8")
      impact_out, impact_err, impact_status = run_cli(
        "impact", "--extraction", extraction_path, "--changed-path", "app/services/fee_service.rb"
      )
      assert_equal 0, impact_status.exitstatus, impact_err
      impact = JSON.parse(impact_out)
      assert_equal M::IMPACT_KIND, impact.fetch("kind")
      assert_equal "complete_for_declared_graph", impact.fetch("status")
      assert_equal true, impact.dig("guarantee", "downgraded")
      assert_includes impact.dig("guarantee", "reasons"), "dynamic_call_unresolved"

      _out, err, forbidden_status = run_cli("scan", "--root", dir, "--llm")
      assert_equal 3, forbidden_status.exitstatus
      assert_includes err, "forbidden"

      _out, err, inside_status = run_cli("scan", "--root", dir, "--output", File.join(dir, "inside.json"))
      assert_equal 3, inside_status.exitstatus
      assert_includes err, "output_inside_target"
      refute File.exist?(File.join(dir, "inside.json"))

      _out, err, invalid_status = run_cli("evaluate", "--root", dir)
      assert_equal 2, invalid_status.exitstatus
      assert_includes err, "ground-truth"

      _out, err, missing_status = run_cli("validate", "--input", File.join(extraction_dir, "missing.json"))
      assert_equal 2, missing_status.exitstatus
      assert_includes err, "not found"
    end
  end

  def test_evidence_record_uses_honest_not_run_or_executed_status_consistently
    evidence_path = File.join(ROOT, "rails_formal", "evidence", "gap_198_evidence.json")
    evidence = JSON.parse(File.read(evidence_path, encoding: "utf-8"))
    assert_equal 1, evidence.fetch("schema_version")
    assert_equal 198, evidence.fetch("issue_id")
    assert_equal %w[GAP.198.1 GAP.198.2 GAP.198.3], evidence.fetch("work_ids")
    assert_includes %w[
      not_run implemented_not_run verified_locally_pending_clean_checkout_and_independent_review verified
    ], evidence.fetch("status")
    assert_equal false, evidence.dig("shared_files_modified", "value")
    assert_equal false, evidence.dig("shared_files_modified", "edited")
    %w[GAP.198.1 GAP.198.2 GAP.198.3].each do |work_id|
      criterion = evidence.fetch("criteria").fetch(work_id)
      assert_equal work_id, criterion.fetch("work_id")
      assert_includes %w[not_run implemented_not_run verified_locally_pending_independent_review verified], criterion.fetch("status")
    end
    commands = evidence.fetch("commands")
    refute_empty commands
    assert commands.any? { |command| command["command"].include?("test/gap_198_rule_completeness_test.rb") }
    commands.each do |command|
      assert command["command"].is_a?(String) && !command["command"].strip.empty?
      if command["status"] == "not_run"
        assert_nil command["exit_code"], command.inspect
      else
        assert_equal 0, command["exit_code"], command.inspect
      end
    end
    assert evidence.key?("input_artifact_hashes")
    assert evidence.key?("output_artifact_hashes")
    assert evidence.key?("proof_name_and_type")
    assert evidence.key?("axioms")
    assert evidence.key?("assumptions")
    assert evidence.key?("TCB")
    assert evidence.key?("test_counts")
    assert evidence.key?("native_observations")
    assert evidence.key?("counterexamples")
    assert_equal "not_run", evidence.dig("independent_review", "status")
  end
end
