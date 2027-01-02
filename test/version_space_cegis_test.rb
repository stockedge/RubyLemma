# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/version_space_cegis"

class VersionSpaceCEGISTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  FIXTURE = File.join(ROOT, "test/fixtures/version_space/admin_policy.rb")
  SPEC_FIXTURE = File.join(ROOT, "test/fixtures/version_space/admin_policy.json")
  INITIAL_ROWS = [
    { "values" => { "admin" => false, "active" => true }, "result" => false },
    { "values" => { "admin" => true, "active" => true }, "result" => true }
  ].freeze
  EXPRESSIONS = ["admin", "admin and active"].freeze

  def spec(rows: INITIAL_ROWS, constraints: [], expressions: EXPRESSIONS, allowed_domain: nil)
    JSON.parse(File.read(SPEC_FIXTURE)).merge("expressions" => expressions, "rows" => rows,
      "constraints" => constraints, "allowed_domain" => allowed_domain || { "integer_domain" => "full" })
  end

  def run_oracle(klass, rows: INITIAL_ROWS, constraints: [], expressions: EXPRESSIONS, allowed_domain: nil, max_rounds: 8, distinguisher: RailsFormal::PolicyExpressionDistinguisher)
    RailsFormal::VersionSpaceCEGIS.run(spec: spec(rows:, constraints:, expressions:, allowed_domain:), impl_file: FIXTURE,
      impl_class: klass, impl_method: "allowed?", max_rounds:, distinguisher:)
  end

  def test_discovers_executes_and_feeds_back_real_unobserved_admin_witness
    report = run_oracle("AdminPolicy")

    assert_equal "converged_for_supplied_candidates", report.fetch("status")
    assert_equal true, report.fetch("converged")
    assert_equal %w[matched matched], report.fetch("initial_observation_checks").map { |check| check.fetch("status") }
    assert_equal 1, report.fetch("rounds_executed")
    round = report.fetch("rounds").first
    assert_equal({ "admin" => true, "active" => false }, round.fetch("witness"))
    assert_equal [true, false], round.fetch("input")
    assert_equal "observed", round.dig("runtime_observation", "status")
    assert_equal true, round.dig("runtime_observation", "result")
    assert_equal "observation_added", round.fetch("status")
    assert_equal 3, report.fetch("rows_after")
    assert_includes report.dig("final_analysis", "inconsistent"), "admin and active"
    assert_equal ["admin"], report.fetch("remaining_candidates")
    assert_equal false, report.fetch("normative_approved")
    assert_match(/\A[0-9a-f]{64}\z/, report.fetch("source").fetch("sha256"))
    assert_match(/\A[0-9a-f]{64}\z/, round.dig("runtime_observation", "stdout_sha256"))
    assert_equal %w[call return], round.dig("runtime_observation", "trace").map { |event| event.fetch("event") }
    assert_equal "allowed?", round.dig("runtime_observation", "trace", 0, "method")
    assert_equal "admin_policy.rb", round.dig("runtime_observation", "trace", 0, "source_file")
    assert_match(/\A[0-9a-f]{64}\z/, round.dig("runtime_observation", "trace_sha256"))
  end

  def test_actual_alternate_implementation_observation_keeps_the_other_candidate
    report = run_oracle("AdminAndActivePolicy")

    assert_equal "converged_for_supplied_candidates", report.fetch("status")
    assert_equal false, report.dig("rounds", 0, "runtime_observation", "result")
    assert_includes report.dig("final_analysis", "inconsistent"), "admin"
    assert_equal ["admin and active"], report.fetch("remaining_candidates")
  end

  def test_opaque_database_constraints_do_not_get_ignored_when_concretizing_a_witness
    report = run_oracle("AdminPolicy", constraints: ["active is enforced true by the database"])

    assert_equal "unrealizable_witness", report.fetch("status")
    assert_equal 2, report.fetch("rows_after")
    assert_equal "unrealizable_witness", report.dig("rounds", 0, "status")
    assert_nil report.dig("rounds", 0, "runtime_observation")
    assert_equal false, report.fetch("converged")

    declared = run_oracle("AdminPolicy", allowed_domain: { "integer_domain" => "full",
      "database_constraints" => ["active is enforced true by the database"] })
    assert_equal "unrealizable_witness", declared.fetch("status")
    assert_equal 2, declared.fetch("rows_after")
  end

  def test_runtime_exception_is_not_added_as_an_observation
    valid_seed = [{ "values" => { "admin" => true, "active" => true }, "result" => true }]
    report = run_oracle("RaisingAdminPolicy", rows: valid_seed)

    assert_equal "runtime_error", report.fetch("status")
    assert_equal 1, report.fetch("rows_after")
    assert_equal "runtime_error", report.dig("rounds", 0, "runtime_observation", "status")
    assert_equal "RuntimeError", report.dig("rounds", 0, "runtime_observation", "class")
    assert_equal false, report.fetch("converged")
  end

  def test_fabricated_initial_observation_is_rejected_before_synthesis
    forged_rows = INITIAL_ROWS.map(&:dup)
    forged_rows[0] = forged_rows.first.merge("result" => true)
    report = run_oracle("AdminPolicy", rows: forged_rows)

    assert_equal "initial_observation_mismatch", report.fetch("status")
    assert_equal false, report.fetch("converged")
    assert_equal 2, report.fetch("rows_after")
    assert_empty report.fetch("rounds")
    check = report.fetch("initial_observation_checks").first
    assert_equal true, check.fetch("expected_result")
    assert_equal "observed", check.dig("runtime_observation", "status")
    assert_equal false, check.dig("runtime_observation", "result")
    assert_equal "initial_observation_mismatch", check.fetch("status")
  end

  def test_runtime_method_without_source_call_trace_is_not_added_as_an_observation
    Dir.mktmpdir("cegis-native-method") do |directory|
      implementation = File.join(directory, "native_policy.rb")
      File.write(implementation, <<~RUBY)
        class NativePolicy
          define_singleton_method(:allowed?, NativePolicy.method(:===))
        end
      RUBY
      native_rows = [{ "values" => { "x" => 2 }, "result" => false }]
      native_spec = spec(rows: native_rows, expressions: ["x == 0", "x == 1"])
      report = RailsFormal::VersionSpaceCEGIS.run(
        spec: native_spec, impl_file: implementation, impl_class: "NativePolicy", impl_method: "allowed?"
      )

      assert_equal "runtime_trace_incomplete", report.fetch("status"), report.inspect
      assert_equal 1, report.fetch("rows_after")
      assert_equal "trace_incomplete", report.dig("initial_observation_checks", 0, "runtime_observation", "status")
      assert_equal "runtime_trace_incomplete", report.dig("initial_observation_checks", 0, "status")
      assert_equal false, report.fetch("converged")
    end
  end

  def test_round_budget_and_missing_solver_remain_inconclusive
    one_round = run_oracle("AdminPolicy", max_rounds: 1)
    assert_equal "converged_for_supplied_candidates", one_round.fetch("status")
    assert_equal 1, one_round.fetch("rounds_executed")
    assert_equal true, one_round.fetch("converged")

    solver = Object.new
    def solver.distinguish(*) = { "status" => "solver_unavailable", "reason" => "missing" }
    unavailable = run_oracle("AdminPolicy", distinguisher: solver)
    assert_equal "solver_unavailable", unavailable.fetch("status")
    assert_equal [], unavailable.fetch("rounds")
    assert_equal false, unavailable.fetch("converged")
  end

  def test_round_budget_preserves_candidates_and_completes_irrelevant_runtime_inputs
    rows = [
      { "values" => { "admin" => false, "active" => true, "enabled" => true }, "result" => false },
      { "values" => { "admin" => true, "active" => true, "enabled" => true }, "result" => true }
    ]
    report = run_oracle("AdminAndActivePolicy", rows:, max_rounds: 1,
      expressions: ["admin", "admin and active", "admin and active and enabled"])

    assert_equal "inconclusive_budget", report.fetch("status")
    assert_equal false, report.fetch("converged")
    assert_equal [true, false, true], report.dig("rounds", 0, "input")
    assert_equal false, report.dig("rounds", 0, "runtime_observation", "result")
    assert_equal ["admin and active", "admin and active and enabled"], report.fetch("remaining_candidates")
  end

  def test_cli_requires_explicit_permission_to_execute_a_fixture
    out, err, status = Open3.capture3(RbConfig.ruby, File.join(ROOT, "tools/version_space_cegis.rb"),
      "--spec", SPEC_FIXTURE, "--impl-file", FIXTURE, "--class", "AdminPolicy", "--method", "allowed?")

    assert_equal 2, status.exitstatus
    assert_empty out
    assert_includes err, "--allow-execution"
  end

  def test_cli_runs_the_real_oracle_and_emits_machine_readable_cegis_evidence
    out, err, status = Open3.capture3(RbConfig.ruby, File.join(ROOT, "tools/version_space_cegis.rb"),
      "--allow-execution", "--spec", SPEC_FIXTURE, "--impl-file", FIXTURE, "--class", "AdminPolicy",
      "--method", "allowed?")
    report = JSON.parse(out)

    assert_equal 0, status.exitstatus, err
    assert_equal "rails_formal_version_space_cegis", report.fetch("kind")
    assert_equal "converged_for_supplied_candidates", report.fetch("status")
    assert_equal true, report.dig("rounds", 0, "runtime_observation", "result")
    assert_equal "z3", report.dig("rounds", 0, "pair", "solver")
    assert_match(/\A[0-9a-f]{64}\z/, report.fetch("input_spec_sha256"))
  end

  def test_rails_adapter_enforces_real_schema_constraints_before_oracle_execution
    Dir.mktmpdir("cegis-rails-") do |dir|
      root = File.join(dir, "app")
      FileUtils.cp_r(File.join(ROOT, "test/fixtures/rails_demo/neutral_rails_consumer"), root)
      schema = File.read(File.join(root, "db/schema.rb"))
      schema.sub!("    t.integer :amount, null: false", "    t.integer :amount, null: false\n    t.boolean :active, null: false")
      schema.sub!("  add_index :approval_requests", "  add_check_constraint :approval_requests, \"active = 1\", name: \"active_required\"\n\n  add_index :approval_requests")
      assert_includes schema, "t.boolean :active, null: false"
      assert_includes schema, "add_check_constraint :approval_requests, \"active = 1\", name: \"active_required\""
      File.write(File.join(root, "db/schema.rb"), schema)
      implementation = File.join(root, "app/models/rails_admin_policy.rb")
      File.write(implementation, <<~RUBY)
        class RailsAdminPolicy
          def self.allowed?(admin, active)
            admin
          end
        end
      RUBY
      rails_spec = spec.merge("witness_adapter" => {
        "kind" => "active_record_create", "model" => "ApprovalRequest",
        "attribute_map" => { "tenant_key" => "tenant_key", "requester_id" => "requester_id", "amount" => "amount", "status" => "status", "active" => "active" },
        "seed_records" => []
      })
      rails_spec["rows"] = [
        { "values" => { "admin" => false, "active" => true, "tenant_key" => "one", "requester_id" => 1, "amount" => 10, "status" => "pending" }, "result" => false },
        { "values" => { "admin" => true, "active" => true, "tenant_key" => "one", "requester_id" => 2, "amount" => 20, "status" => "pending" }, "result" => true }
      ]
      # Synthesis only uses the Boolean policy variables; the Rails adapter maps
      # additional concrete values from a baseline row.
      rails_spec["expressions"] = EXPRESSIONS
      rails_spec["runtime_arguments"] = %w[admin active]
      rails_spec["witness_adapter"]["attribute_map"]["amount"] = "amount"
      report = RailsFormal::VersionSpaceCEGIS.run(spec: rails_spec, impl_file: implementation,
        impl_class: "RailsAdminPolicy", impl_method: "allowed?", rails_root: root)

      assert_equal "unrealizable_witness", report.fetch("status")
      assert_equal "rejected", report.dig("rounds", 0, "runtime_observation", "status")
      assert_equal "ActiveRecord::StatementInvalid", report.dig("rounds", 0, "runtime_observation", "cause")
      assert_equal 2, report.fetch("rows_after")
      assert_equal false, report.fetch("converged")
    end
  end

  def test_rails_adapter_executes_the_implementation_after_a_realizable_record_is_created
    Dir.mktmpdir("cegis-rails-realizable-") do |dir|
      root = File.join(dir, "app")
      FileUtils.cp_r(File.join(ROOT, "test/fixtures/rails_demo/neutral_rails_consumer"), root)
      implementation = File.join(root, "app/models/rails_admin_policy.rb")
      File.write(implementation, <<~RUBY)
        class RailsAdminPolicy
          def self.allowed?(_active, admin)
            admin
          end
        end
      RUBY
      rails_spec = spec.merge("witness_adapter" => {
        "kind" => "active_record_create", "model" => "ApprovalRequest",
        "attribute_map" => {},
        "attributes" => { "tenant_key" => "one", "requester_id" => 1, "amount" => 10, "status" => "pending" },
        "seed_records" => []
      }, "runtime_arguments" => %w[active admin])

      report = RailsFormal::VersionSpaceCEGIS.run(spec: rails_spec, impl_file: implementation,
        impl_class: "RailsAdminPolicy", impl_method: "allowed?", rails_root: root)

      assert_equal "converged_for_supplied_candidates", report.fetch("status")
      assert_equal "observed", report.dig("rounds", 0, "runtime_observation", "status")
      assert_equal true, report.dig("rounds", 0, "runtime_observation", "result")
      assert_equal "ActiveRecord create", report.dig("rounds", 0, "runtime_observation", "enforcement")
      assert_equal [false, true], report.dig("rounds", 0, "input")
      assert_equal ["admin"], report.fetch("remaining_candidates")
      assert_equal 3, report.fetch("rows_after")
      assert_equal true, report.fetch("converged")

      spec_path = File.join(dir, "rails-spec.json")
      File.write(spec_path, JSON.generate(rails_spec))
      out, err, process = Open3.capture3(RbConfig.ruby, File.join(ROOT, "tools/version_space_cegis.rb"),
        "--allow-execution", "--spec", spec_path, "--impl-file", implementation, "--class", "RailsAdminPolicy",
        "--method", "allowed?", "--rails-root", root)
      cli_report = JSON.parse(out)
      assert_equal 0, process.exitstatus, err
      assert_equal "observed", cli_report.dig("rounds", 0, "runtime_observation", "status")
      assert_equal [false, true], cli_report.dig("rounds", 0, "input")
    end
  end

  def test_rails_adapter_does_not_treat_unbound_prose_constraints_as_database_facts
    rails_spec = spec(constraints: ["active is enforced true by the database"]).merge(
      "witness_adapter" => { "kind" => "active_record_create", "model" => "ApprovalRequest",
        "attributes" => { "tenant_key" => "one", "requester_id" => 1, "amount" => 1, "status" => "pending" },
        "attribute_map" => {} }
    )
    report = RailsFormal::VersionSpaceCEGIS.run(spec: rails_spec, impl_file: FIXTURE,
      impl_class: "AdminPolicy", impl_method: "allowed?", rails_root: File.join(ROOT,
        "test/fixtures/rails_demo/neutral_rails_consumer"))

    assert_equal "unknown_constraints_not_bound_to_schema", report.fetch("status")
    assert_equal false, report.fetch("converged")
    assert_nil report.dig("rounds", 0, "runtime_observation")
  end

  def test_rails_oracle_exception_is_reported_as_runtime_error
    Dir.mktmpdir("cegis-rails-runtime-error-") do |dir|
      root = File.join(dir, "app")
      FileUtils.cp_r(File.join(ROOT, "test/fixtures/rails_demo/neutral_rails_consumer"), root)
      implementation = File.join(root, "app/models/rails_admin_policy.rb")
      File.write(implementation, <<~RUBY)
        class RailsAdminPolicy
          def self.allowed?(_admin, _active)
            raise "oracle failed"
          end
        end
      RUBY
      rails_spec = spec.merge("witness_adapter" => {
        "kind" => "active_record_create", "model" => "ApprovalRequest", "attribute_map" => {},
        "attributes" => { "tenant_key" => "one", "requester_id" => 1, "amount" => 10, "status" => "pending" }
      }, "runtime_arguments" => %w[admin active])
      report = RailsFormal::VersionSpaceCEGIS.run(spec: rails_spec, impl_file: implementation,
        impl_class: "RailsAdminPolicy", impl_method: "allowed?", rails_root: root)

      assert_equal "runtime_error", report.fetch("status")
      assert_equal "runtime_error", report.dig("initial_observation_checks", 0, "runtime_observation", "status")
      assert_equal "RuntimeError", report.dig("initial_observation_checks", 0, "runtime_observation", "class")
      assert_equal 2, report.fetch("rows_after")
    end
  end
end
