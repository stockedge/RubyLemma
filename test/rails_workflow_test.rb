# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/trusted_approval"
require_relative "../lib/rails_formal/validation"
require_relative "../lib/rails_formal/workflow"

class RailsWorkflowTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  TOOL = File.join(ROOT, "tools", "rails_workflow.rb")
  PARENT_TOOL = File.join(ROOT, "tools", "rails_formal.rb")
  W = RailsFormal::Workflow

  def setup
    @temp_dirs = []
  end

  def teardown
    @temp_dirs.reverse_each do |dir|
      # Remove temporary isolated run copies robustly even if files are read-only.
      FileUtils.rm_rf(dir) if File.exist?(dir)
    end
  end

  def with_checkout
    dir = Dir.mktmpdir("rf01-workflow-checkout")
    @temp_dirs << dir
    git(dir, "init")
    git(dir, "config", "core.autocrlf", "false")
    git(dir, "config", "user.email", "ci@example.test")
    git(dir, "config", "user.name", "CI Test")
    yield dir
  end

  def with_workspace
    dir = Dir.mktmpdir("rf01-workflow-workspace")
    @temp_dirs << dir
    yield dir
  end

  def git(dir, *args)
    stdout, stderr, status = Open3.capture3("git", "-C", dir, *args)
    raise "git #{args.join(' ')} failed: #{stderr}" unless status.success?

    stdout.strip
  end

  def write(dir, relative, content)
    path = File.join(dir, relative)
    FileUtils.mkdir_p(File.dirname(path))
    File.write(path, content)
    path
  end

  def populate(dir, marker: nil)
    write(dir, "Gemfile", "source \"https://rubygems.org\"\ngem \"rails\"\n")
    write(dir, "Gemfile.lock", <<~LOCK)
      GEM
        remote: https://rubygems.org/
        specs:
          rails (8.0.5.2)

      PLATFORMS
        ruby

      DEPENDENCIES
        rails
    LOCK
    write(dir, "config/application.rb", "class Application; end\n")
    write(dir, "config/routes.rb", <<~RUBY)
      Rails.application.routes.draw do
        get "/orders", to: "orders#index"
        post "/orders", to: "orders#create"
      end
    RUBY
    write(dir, "app/models/order.rb", <<~RUBY)
      class Order
        before_save :normalize
        def normalize; end
      end
    RUBY
    if marker
      write(dir, "app/models/execution_trap.rb", <<~RUBY)
        File.write(#{marker.inspect}, "executed")
        raise "target Ruby code must not be loaded by static stages"
      RUBY
    end
    write(dir, "app/policies/order_policy.rb", "class OrderPolicy; end\n")
    write(dir, "app/services/order_service.rb", "class OrderService; end\n")
    write(dir, "app/controllers/orders_controller.rb", <<~RUBY)
      class OrdersController
        before_action :authenticate
      end
    RUBY
    write(dir, "db/schema.rb", "ActiveRecord::Schema.define do\nend\n")
    write(dir, "db/migrate/20261215000001_create_orders.rb", "class CreateOrders; end\n")
    write(dir, "spec/workflow_spec.rb", <<~RUBY)
      RSpec.describe "Workflow approval" do
        it "approves a valid request" do
          initial(total: 2, request_days: 2)
          approve 10, 1
          expect(status).to eq(200)
        end
      end
    RUBY
    write(dir, "README.md", "# Neutral workflow fixture\n")
  end

  def commit_fixture(dir)
    git(dir, "add", ".")
    git(dir, "commit", "-m", "neutral workflow fixture")
    git(dir, "rev-parse", "HEAD")
  end

  def run_cli(*args, tool: TOOL)
    Open3.capture3(RbConfig.ruby, tool, *args, chdir: ROOT)
  end

  def json(path)
    JSON.parse(File.binread(path))
  end

  def read_stage(workspace, stage)
    json(File.join(workspace, "stages", "#{stage}.json"))
  end

  def manifest(workspace)
    json(File.join(workspace, "manifest.json"))
  end

  def run_full(workspace, checkout, extra = [])
    run_cli("run", "--root", checkout, "--workspace", workspace,
            "--repository", "neutral-workflow", "--timeout", "30", *extra)
  end

  def normative_input_for(candidates, reviewer:, key:)
    entries = candidates.map do |candidate|
      id = candidate.fetch("id")
      entry = {
        "id" => id,
        "kind" => "normative",
        "version" => "1.0.0",
        "provenance" => {
          "kind" => "human_requirement",
          "path" => "requirements.md",
          "sha256" => Digest::SHA256.hexdigest("requirement #{id}"),
          "approved_by" => reviewer
        },
        "natural_language" => "The observed workflow expectation for #{id} is a human-approved requirement.",
        "formal" => {
          "language" => "policy_expression",
          "expression" => candidate.fetch("predicate")
        },
        "descriptive_candidate_ids" => [id],
        "correspondence" => [
          { "nl_span" => "workflow expectation", "formal_node" => candidate.fetch("predicate") }
        ],
        "ambiguities" => [],
        "counterexamples" => []
      }
      record = {
        "status" => "approved",
        "kind" => "normative_spec",
        "approval_id" => "appr-#{id}",
        "reviewer" => reviewer,
        "requirement_id" => id,
        "requirement_version" => entry.fetch("version"),
        "formal_sha256" => RailsFormal::SpecViews::SpecificationRegistry.formal_hash(entry),
        "natural_language_sha256" => RailsFormal::SpecViews::SpecificationRegistry.natural_language_hash(entry),
        "reason" => "Reviewed against the neutral requirement; formal expression matches.",
        "issued_at" => "2026-12-09T00:00:00Z",
        "expires_at" => "2030-01-01T00:00:00Z",
        "revoked" => false
      }
      entry["approval"] = RailsFormal::TrustedApproval.sign(record, key: key)
      entry
    end
    { "schema_version" => 1, "kind" => "rails_formal_spec_registry_input", "normative" => entries }
  end

  def reviewer_keys(reviewer:, candidate_ids:)
    {
      reviewer => {
        "key_id" => "reviewer-key-workflow",
        "key" => "neutral-workflow-reviewer-key-0001",
        "authority" => ["normative_requirement_approval"],
        "scope" => candidate_ids,
        "active" => true
      }
    }
  end

  def counterexample_artifact(property_id)
    trace = { "states" => [{ "status" => "denied", "amount" => 100 }] }
    {
      "schema_version" => 1,
      "id" => "a" * 24,
      "classification" => "unclassified",
      "property" => property_id,
      "total_days" => 0,
      "seed" => 198,
      "model" => { "path" => "model.qnt", "sha256" => "b" * 64 },
      "trace" => trace,
      "trace_sha256" => Digest::SHA256.hexdigest(JSON.generate(trace)),
      "minimization" => { "status" => "not_attempted" },
      "replay" => { "status" => "not_run" },
      "regression" => { "status" => "not_promoted" }
    }
  end

  def test_workflow_rejects_omitted_and_downgraded_properties
    runner = RailsFormal::Workflow::Runner.allocate
    property = runner.send(:generated_property, "p", "authorize tenant approval", "descriptive_unapproved", [])
    expected = { "authorization" => "high", "isolation" => "high", "approval" => "high" }
    assert_equal expected, property.fetch("risks")
    check = ->(rows) { runner.send(:check_workflow_risks!, { "properties" => rows }, [property]) }
    check.call([property])
    [property.merge("description" => "unrelated"),
     property.merge("candidate_status" => "approved_normative")].each do |replacement|
      assert_raises(RailsFormal::Workflow::InvalidInput) { check.call([replacement]) }
    end
    assert_raises(RailsFormal::Workflow::InvalidInput) { check.call([property, property.merge("id" => "extra")]) }
    assert_raises(RailsFormal::Workflow::InvalidInput) { check.call([property.reject { |key, _| key == "risk_terms" }]) }
    altered_terms = property.fetch("risk_terms").transform_values { |terms| [*terms, "untrusted alteration"] }
    assert_raises(RailsFormal::Workflow::InvalidInput) do
      check.call([property.merge("risk_terms" => altered_terms)])
    end
    assert_raises(RailsFormal::Workflow::InvalidInput) { check.call([]) }
    expected.each_key do |dimension|
      downgraded = property.merge("risks" => expected.merge(dimension => "low"))
      error = assert_raises(RailsFormal::Workflow::InvalidInput) { check.call([downgraded]) }
      assert_includes error.message, dimension
    end
  end

  def test_help_forbidden_options_schema_and_exit_codes
    stdout, stderr, status = run_cli("--help")
    assert_equal 0, status.exitstatus, stderr
    assert_includes stdout, "inventory -> evidence -> descriptive -> approval -> spec-map -> verification-plan -> execute -> counterexample -> report"
    assert_includes stdout, "4 corrupted/stale manifest"
    assert_includes stdout, "124 timeout"

    stdout, stderr, status = run_cli("workflow", "--help", tool: PARENT_TOOL)
    assert_equal 0, status.exitstatus, stderr
    assert_includes stdout, "Resumable Rails Formal workflow"

    with_checkout do |dir|
      populate(dir)
      with_workspace do |workspace|
        _out, stderr, status = run_cli("run", "--root", dir, "--workspace", workspace, "--llm")
        assert_equal 3, status.exitstatus
        assert_includes stderr, "rejected"
        _out, stderr, status = run_cli("run", "--root", dir, "--workspace", workspace, "--format", "xml")
        assert_equal 2, status.exitstatus
        assert_includes stderr, "unknown format"
        _out, stderr, status = run_cli("run", "--root", dir, "--workspace", workspace, "--timeout", "0")
        assert_equal 2, status.exitstatus, stderr
        assert_includes stderr, "timeout must be a positive integer"
        _out, stderr, status = run_cli("stage", "no-such-stage", "--root", dir, "--workspace", workspace)
        assert_equal 2, status.exitstatus
        assert_includes stderr, "unknown stage"
      end
    end
  end

  def test_execution_result_protocol_rejects_malformed_property_ids_and_statuses
    runner = W::Runner.allocate
    encode = lambda do |results|
      JSON.generate("schema_version" => 1, "kind" => "rails_formal_property_results", "results" => results)
    end

    valid, error = runner.send(:parse_execution_results,
                               encode.call([{ "property_id" => "property-a", "status" => "passed" }]),
                               ["property-a"])
    assert_nil error
    assert_equal [{ "property_id" => "property-a", "status" => "passed" }], valid

    [[{ "property_id" => 1, "status" => "passed" }],
     [{ "property_id" => "property-a", "status" => "maybe" }],
     [{ "property_id" => "property-a", "status" => "passed" },
      { "property_id" => "property-a", "status" => "passed" }],
     [{ "property_id" => "property-b", "status" => "passed" }]].each do |results|
      parsed, error = runner.send(:parse_execution_results, encode.call(results), ["property-a"])
      assert_empty parsed
      refute_nil error
    end

    assert_equal "passed", runner.send(:aggregate_execution_results,
                                        [{ "property_id" => "property-a", "status" => "passed" }])
    assert_equal "failed", runner.send(:aggregate_execution_results,
                                        [{ "property_id" => "property-a", "status" => "failed" }])
    assert_equal "unknown", runner.send(:aggregate_execution_results,
                                         [{ "property_id" => "property-a", "status" => "unknown" }])
    assert_equal "unknown", runner.send(:aggregate_execution_results, [])
  end

  def test_resume_rechecks_changed_bytes_with_the_same_dirty_path
    with_checkout do |dir|
      populate(dir)
      commit_fixture(dir)
      path = File.join(dir, "app/models/order.rb")
      File.open(path, "ab") { |f| f.write("# draft one") }
      with_workspace do |workspace|
        _, err, status = run_full(workspace, dir, ["--through", "descriptive"])
        assert_equal 0, status.exitstatus, err
        original = manifest(workspace)
        File.binwrite(path, File.binread(path).sub("draft one", "draft two"))
        _, err, status = run_full(workspace, dir, ["--through", "evidence"])
        assert_equal 0, status.exitstatus, err
        current = manifest(workspace)
        refute_equal original.dig("stages", "evidence", "output_sha256"),
                     current.dig("stages", "evidence", "output_sha256")
        refute current.fetch("stages").key?("descriptive")
        row = read_stage(workspace, "evidence").fetch("sources").find { |r| r["path"] == "app/models/order.rb" }
        assert_equal Digest::SHA256.file(path).hexdigest, row.fetch("sha256")
      end
    end
  end

  def test_installed_workflow_resumes_without_losing_pending_status_or_ignoring_map_inputs
    cli = ENV.fetch("RF198_TEST_CLI", File.join(ROOT, "bin/rubylemma"))
    with_checkout do |dir|
      populate(dir)
      commit_fixture(dir)
      with_workspace do |workspace|
        run = lambda do |expected, *args|
          out, err, code = Open3.capture3(RbConfig.ruby, cli, "workflow", "run", "--root", dir,
                                          "--workspace", workspace, *args, chdir: workspace)
          assert_equal expected, code.exitstatus, "#{err} #{out[0, 300]}"
        end
        run.call(0, "--through", "inventory")
        inventory = manifest(workspace).dig("stages", "inventory")
        2.times { run.call(3, "--through", "approval") }
        assert_equal inventory, manifest(workspace).dig("stages", "inventory")
        run.call(3, "--through", "spec-map")
        model = File.join(workspace, "model.json")
        run.call(2, "--through", "spec-map", "--spec-model", model)
        FileUtils.cp(File.join(ROOT, "rails_formal/assurance/spec_model.json"), model)
        2.times do
          File.open(model, "ab") { |f| f.write(" ") }
          run.call(3, "--through", "spec-map", "--spec-model", model)
          assert_equal Digest::SHA256.file(model).hexdigest,
                       read_stage(workspace, "spec-map").dig("reference_model", "model_sha256")
        end
        run.call(3)
        assert_equal "not_proved", read_stage(workspace, "report").fetch("proof_status")
        registry = read_stage(workspace, "verification-plan").fetch("registry")
        registry["require_all_risk_dimensions"] = false
        supplied = write(workspace, "supplied.json", JSON.generate(registry))
        run.call(3, "--property-registry", supplied)
        reviewed = read_stage(workspace, "verification-plan")
        assert_equal Digest::SHA256.file(supplied).hexdigest, reviewed.fetch("registry_sha256")
        assert_equal registry, reviewed.fetch("registry")
        planned = reviewed.dig("plan", "properties", 0)
        assert_includes planned.fetch("missing_required_risk_dimensions"), "isolation"
        assert_equal "gap", planned.fetch("status")
        original = registry.fetch("properties").first
        altered = original.merge("description" => "lastStatus == 403")
        changed = write(workspace, "changed.json", JSON.generate(registry.merge("properties" => [altered])))
        run.call(2, "--property-registry", changed)
        registry.fetch("properties").first["risks"] = { "crud" => "low" }
        downgraded = write(workspace, "downgraded.json", JSON.generate(registry))
        run.call(2, "--property-registry", downgraded)
        run.call(2, "--property-registry", File.join(workspace, "absent.json"))
        write(dir, "app/models/order.rb", "class Order; end")
        run.call(4)
      end
    end
  end

  def test_resume_rejects_v2_manifest_with_cached_stages_after_risk_terms_constraint
    old_contract = W::STAGE_CONTRACT.dup
    old_contract["rules"] = old_contract.fetch("rules").merge(
      "workflow_risk_floor" => "linked_scenario_high_v2"
    )
    old_digest = RailsFormal::StableDigest.sha256(old_contract)
    with_checkout do |dir|
      populate(dir)
      commit_fixture(dir)
      with_workspace do |workspace|
        stdout, stderr, status = run_cli("run", "--root", dir, "--workspace", workspace,
                                         "--through", "inventory")
        assert_equal 0, status.exitstatus, "#{stderr} #{stdout}"
        old_manifest = manifest(workspace)
        old_manifest["contract"]["sha256"] = old_digest
        old_manifest.fetch("stages").each_value { |record| record["contract_sha256"] = old_digest }
        old_manifest["manifest_checksum"] = RailsFormal::StableDigest.sha256(
          old_manifest.reject { |key, _| key == "manifest_checksum" }
        )
        File.binwrite(File.join(workspace, "manifest.json"), JSON.generate(old_manifest))

        _out, err, resumed = run_cli("run", "--root", dir, "--workspace", workspace,
                                    "--through", "inventory")
        assert_equal 4, resumed.exitstatus
        assert_includes err, "manifest contract digest mismatch"
        assert_equal old_manifest.fetch("stages"), manifest(workspace).fetch("stages")
      end
    end
  end

  def test_full_pipeline_pending_approval_binds_manifest_and_never_marks_proved
    with_checkout do |dir|
      marker = File.join(dir, "executed.marker")
      populate(dir, marker: marker)
      commit = commit_fixture(dir)
      before_status = git(dir, "status", "--porcelain")

      with_workspace do |workspace|
        stdout, stderr, status = run_full(workspace, dir,
                                          ["--revision", commit, "--require-revision", "--through", "inventory"])
        assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
        assert_equal %w[inventory], manifest(workspace).fetch("stages").keys
        inventory_record = manifest(workspace).dig("stages", "inventory")
        assert_equal "complete", inventory_record.fetch("status")
        assert_equal commit, inventory_record.fetch("commit")
        assert_equal W::CONTRACT_SHA256, inventory_record.fetch("contract_sha256")
        assert_equal 64, inventory_record.fetch("input_sha256").length
        assert inventory_record.fetch("artifact")

        # Resume independently and do not rerun the existing inventory stage.
        stdout, stderr, status = run_cli("stage", "evidence", "--root", dir, "--workspace", workspace,
                                         "--repository", "neutral-workflow", "--timeout", "30")
        assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
        resumed = manifest(workspace)
        assert_equal inventory_record, resumed.dig("stages", "inventory")
        assert_equal %w[inventory evidence], resumed.fetch("stages").keys
        evidence_record = resumed.dig("stages", "evidence")
        assert_equal evidence_record.fetch("output_sha256"), evidence_record.fetch("evidence_sha256")

        stdout, stderr, status = run_full(workspace, dir)
        assert_equal 3, status.exitstatus, "#{stdout}\n#{stderr}"

        document = manifest(workspace)
        RailsFormal::Validation.workflow_manifest!(document)
        assert_equal W::STAGES, document.fetch("stages").keys
        assert_equal commit, document.dig("target", "commit")
        assert_equal false, document.dig("target", "dirty")
        assert_equal W::CONTRACT_SHA256, document.dig("contract", "sha256")
        document.fetch("stages").each do |stage, record|
          assert_equal W::CONTRACT_SHA256, record.fetch("contract_sha256"), stage
          assert_equal commit, record.fetch("commit"), stage
          assert_equal evidence_record.fetch("output_sha256"), record.fetch("evidence_sha256"), stage unless stage == "inventory"
          assert record.fetch("artifact"), stage
          assert File.file?(File.join(workspace, record.fetch("artifact"))), stage
        end

        inventory = read_stage(workspace, "inventory")
        assert_equal true, inventory.dig("denominators", "files", "balanced")
        assert_equal false, inventory.dig("safety", "target_ruby_executed")
        evidence = read_stage(workspace, "evidence")
        assert_operator evidence.fetch("evidence").length, :>, 0
        descriptive = read_stage(workspace, "descriptive")
        refute_empty descriptive.fetch("candidates")
        assert_operator descriptive.fetch("unknowns").length, :>, 0
        assert_equal "pending_approval", descriptive.fetch("status")
        assert descriptive.fetch("candidate_status").all? { |row| row["proved"] == false && row["approved"] == false }
        assert_equal [], descriptive.fetch("proved_specifications")
        assert_equal 0, descriptive.dig("safety", "external_llm_calls")

        approval = read_stage(workspace, "approval")
        assert_equal "pending_approval", approval.fetch("status")
        assert_equal [], approval.fetch("approved_normative_ids")
        assert_equal [], approval.fetch("proved_specifications")
        assert approval.fetch("candidates").all? { |row| row["proved"] == false }
        refute_empty approval.fetch("pending_candidate_ids")

        map = read_stage(workspace, "spec-map")
        assert_equal "pending_approval", map.fetch("approval_status")
        assert_equal [], map.fetch("proved_specifications")
        assert_equal [], map.fetch("approved_normative_ids")
        refute_empty map.fetch("unapproved_candidate_ids")
        refute_empty map.dig("map", "verification", "unverified_requirements")

        plan = read_stage(workspace, "verification-plan")
        refute_empty plan.dig("plan", "properties")
        property = plan.dig("registry", "properties", 0)
        assert_includes property.dig("risk_terms", "approval"), "approve"
        assert_equal "high", property.dig("risks", "approval")
        assert_equal "pending", property.fetch("risk_review")
        assert_includes plan.dig("plan", "properties", 0, "required_methods"), "model_check"
        assert_includes plan.dig("plan", "properties", 0, "required_methods"), "pbt"
        assert plan.dig("plan", "properties").all? { |property|
          property.fetch("methods").values.all? { |status| status != "passed" }
        }
        assert_equal "pending_approval", plan.fetch("approval_status")
        assert_equal [], plan.fetch("proved_specifications")

        execution = read_stage(workspace, "execute")
        assert_equal "blocked", execution.fetch("status")
        assert_equal "normative_approval_pending_approval", execution.fetch("reason")
        assert_equal false, execution.fetch("explicit_execution_allow")
        assert_equal [], execution.fetch("proved_specifications")

        counterexamples = read_stage(workspace, "counterexample")
        assert_equal "none_recorded", counterexamples.fetch("status")
        report = read_stage(workspace, "report")
        assert_equal "pending_approval", report.fetch("status")
        assert_equal "not_proved", report.fetch("proof_status")
        assert_equal [], report.dig("provenance", "proved_specifications")
        refute_empty report.dig("provenance", "unapproved_candidate_ids")
        refute_empty report.dig("descriptive", "unknowns")

        assert_equal false, File.exist?(marker), "static workflow stages executed target code"
        assert_equal before_status, git(dir, "status", "--porcelain")
        refute_includes JSON.generate(document), dir

        stdout, stderr, status = run_cli("show", "--workspace", workspace)
        assert_equal 0, status.exitstatus, stderr
        assert_equal document.fetch("manifest_checksum"), JSON.parse(stdout).fetch("manifest_checksum")
        stdout, stderr, status = run_cli("validate", "--manifest", File.join(workspace, "manifest.json"))
        assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
        assert_equal "valid", JSON.parse(stdout).fetch("status")
      end
    end
  end

  def test_workspace_inside_checkout_and_stage_prerequisite_are_rejected
    with_checkout do |dir|
      populate(dir)
      commit_fixture(dir)
      inside = File.join(dir, "workflow-workspace")
      _out, stderr, status = run_cli("run", "--root", dir, "--workspace", inside)
      assert_equal 3, status.exitstatus
      assert_includes stderr, "outside the scanned checkout"
      refute File.exist?(File.join(inside, "manifest.json"))

      with_workspace do |workspace|
        _out, stderr, status = run_cli("stage", "descriptive", "--root", dir, "--workspace", workspace)
        assert_equal 4, status.exitstatus
        assert_includes stderr, "requires completed stage evidence"
        _out, stderr, status = run_cli("stage", "inventory", "--root", dir, "--workspace", workspace,
                                       "--revision", "0" * 40)
        assert_equal 2, status.exitstatus
        assert_includes stderr, "revision mismatch"
      end
    end
  end

  def test_workspace_inside_checkout_is_rejected_through_symlinked_checkout_alias
    with_checkout do |dir|
      populate(dir)
      commit_fixture(dir)
      alias_path = File.join(File.dirname(dir), "rf01-checkout-alias-#{Process.pid}-#{object_id}")
      File.symlink(dir, alias_path)
      @temp_dirs << alias_path
      workspace = File.join(alias_path, "workflow-workspace")

      _out, stderr, status = run_cli("run", "--root", dir, "--workspace", workspace)

      assert_equal 3, status.exitstatus
      assert_includes stderr, "outside the scanned checkout"
      refute File.exist?(File.join(File.realpath(dir), "workflow-workspace", "manifest.json"))
    end
  end

  def test_approval_execution_isolation_timeout_counterexample_and_resume
    with_checkout do |dir|
      marker = File.join(dir, "executed.marker")
      populate(dir, marker: marker)
      commit_fixture(dir)
      reviewer = "alice (requirements owner)"
      key = "neutral-workflow-reviewer-key-0001"

      with_workspace do |workspace|
        stdout, stderr, status = run_full(workspace, dir, ["--through", "descriptive"])
        assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
        descriptive = read_stage(workspace, "descriptive")
        candidates = descriptive.fetch("candidates")
        refute_empty candidates
        candidate_ids = candidates.map { |candidate| candidate.fetch("id") }

        stdout, stderr, status = run_cli("stage", "approval", "--root", dir, "--workspace", workspace)
        assert_equal 3, status.exitstatus, stderr
        assert_equal "pending_approval", read_stage(workspace, "approval").fetch("status")

        keys_path = File.join(workspace, "reviewer_keys.json")
        File.write(keys_path, JSON.pretty_generate(reviewer_keys(reviewer: reviewer, candidate_ids: candidate_ids)))
        normative_path = File.join(workspace, "normative.json")
        File.write(normative_path, JSON.pretty_generate(normative_input_for(candidates, reviewer: reviewer, key: key)))

        # Input schema negative: normative must be an array.
        invalid_normative = File.join(workspace, "invalid_normative.json")
        File.write(invalid_normative, JSON.generate("normative" => "not-an-array"))
        _out, stderr, status = run_cli("stage", "approval", "--root", dir, "--workspace", workspace,
                                       "--normative", invalid_normative, "--reviewer-keys", keys_path,
                                       "--trusted-reviewers", reviewer, "--now", "2026-12-11T00:00:00Z")
        assert_equal 2, status.exitstatus
        assert_includes stderr, "JSON Schema workflow-normative-input validation failed"

        # An unsigned/auto-approved document is rejected, not accepted.
        auto = json(normative_path)
        auto["normative"].each { |entry| entry["provenance"]["kind"] = "implementation_derivation" }
        auto_path = File.join(workspace, "auto_normative.json")
        File.write(auto_path, JSON.pretty_generate(auto))
        _out, stderr, status = run_cli("stage", "approval", "--root", dir, "--workspace", workspace,
                                       "--normative", auto_path, "--reviewer-keys", keys_path,
                                       "--trusted-reviewers", reviewer, "--now", "2026-12-11T00:00:00Z")
        assert_equal 3, status.exitstatus, stderr
        assert_equal "rejected", read_stage(workspace, "approval").fetch("status")
        assert_equal [], read_stage(workspace, "approval").fetch("approved_normative_ids")

        stdout, stderr, status = run_cli("stage", "approval", "--root", dir, "--workspace", workspace,
                                         "--normative", normative_path, "--reviewer-keys", keys_path,
                                         "--trusted-reviewers", reviewer, "--now", "2026-12-11T00:00:00Z")
        assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
        approval = read_stage(workspace, "approval")
        assert_equal "approved", approval.fetch("status")
        assert_equal candidate_ids.sort, approval.fetch("approved_normative_ids").sort
        assert_equal [], approval.fetch("proved_specifications")
        assert approval.fetch("candidates").all? { |row| row["approved"] == true && row["proved"] == false }

        stdout, stderr, status = run_full(workspace, dir)
        assert_equal 3, status.exitstatus, "#{stdout}\n#{stderr}"
        blocked = read_stage(workspace, "execute")
        assert_equal "blocked", blocked.fetch("status")
        assert_equal "explicit_execution_allow_required", blocked.fetch("reason")
        assert_equal false, File.exist?(marker)

        passing_script = <<~RUBY
          require "json"
          abort "bad environment" unless ENV["RAILS_ENV"] == "test" && ENV["RACK_ENV"] == "test"
          abort "network not denied" unless ENV["DISABLE_NETWORK"] == "1" && ENV["NETWORK_ALLOWED"] == "0"
          abort "missing checkout copy" unless File.file?("Gemfile")
          abort "not isolated copy" if File.exist?(#{marker.inspect})
          File.write("copy.marker", "ok")
          puts JSON.generate("schema_version" => 1, "kind" => "rails_formal_property_results",
                             "results" => [{ "property_id" => #{candidate_ids.first.inspect}, "status" => "passed" }])
        RUBY
        command = [RbConfig.ruby, "-e", passing_script]
        stdout, stderr, status = run_cli("stage", "execute", "--root", dir, "--workspace", workspace,
                                         "--allow-execution", "--execution-command", JSON.generate(command),
                                         "--select", candidate_ids.first, "--timeout", "30")
        assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
        execution = read_stage(workspace, "execute")
        assert_equal "passed", execution.fetch("status")
        assert_equal true, execution.dig("isolation", "isolated_copy")
        assert_equal false, execution.dig("isolation", "original_checkout_modified")
        assert_equal "temporary_checkout_copy", execution.dig("isolation", "mode")
        assert_equal false, execution.dig("isolation", "inherited_secret_environment")
        assert_equal [candidate_ids.first], execution.fetch("selected_property_ids")
        assert_equal "valid", execution.fetch("property_result_protocol")
        assert_equal "passed", execution.dig("results", 0, "status")
        assert execution.fetch("results").all? { |row| row["proved"] == false && row["specification_status"] == "approved_normative" }
        assert_equal [], execution.fetch("proved_specifications")
        refute File.exist?(marker)
        refute File.exist?(File.join(dir, "copy.marker"))

        # Exit 0 without one explicit result per selected property is unknown.
        unstructured = [RbConfig.ruby, "-e", "puts 'isolated-ok'"]
        _stdout, _stderr, status = run_cli("stage", "execute", "--root", dir, "--workspace", workspace,
                                           "--force", "--allow-execution", "--execution-command", JSON.generate(unstructured),
                                           "--select", candidate_ids.first, "--timeout", "30")
        assert_equal 1, status.exitstatus
        unknown_execution = read_stage(workspace, "execute")
        assert_equal "unknown", unknown_execution.fetch("status")
        assert_equal "property_result_protocol_json", unknown_execution.fetch("reason")
        assert_equal [], unknown_execution.fetch("results")
        assert_equal [], unknown_execution.fetch("proved_specifications")

        unknown_script = <<~RUBY
          require "json"
          puts JSON.generate("schema_version" => 1, "kind" => "rails_formal_property_results",
                             "results" => [{ "property_id" => #{candidate_ids.first.inspect}, "status" => "unknown" }])
        RUBY
        _stdout, _stderr, status = run_cli("stage", "execute", "--root", dir, "--workspace", workspace,
                                           "--force", "--allow-execution", "--execution-command",
                                           JSON.generate([RbConfig.ruby, "-e", unknown_script]),
                                           "--select", candidate_ids.first, "--timeout", "30")
        assert_equal 1, status.exitstatus
        reported_unknown = read_stage(workspace, "execute")
        assert_equal "unknown", reported_unknown.fetch("status")
        assert_equal "property_result_unknown", reported_unknown.fetch("reason")
        assert_equal "blocked", manifest(workspace).dig("stages", "execute", "status")

        # Timeout must be recorded as timeout, not success.
        stdout, stderr, status = run_cli("stage", "execute", "--root", dir, "--workspace", workspace,
                                         "--allow-execution", "--execution-command", JSON.generate([RbConfig.ruby, "-e", "sleep 5"]),
                                         "--timeout", "1")
        assert_equal 124, status.exitstatus, "#{stdout}\n#{stderr}"
        timeout_execution = read_stage(workspace, "execute")
        assert_equal "timeout", timeout_execution.fetch("status")
        assert_equal true, timeout_execution.fetch("timed_out")
        assert_equal 124, timeout_execution.fetch("exit_status")
        assert_equal [], timeout_execution.fetch("proved_specifications")
        manifest_after_timeout = manifest(workspace)
        assert_equal "timeout", manifest_after_timeout.dig("stages", "execute", "status")
        assert_equal "blocked", manifest_after_timeout.fetch("status")

        # Rerun a successful execution after timeout so report can bind it.
        stdout, stderr, status = run_cli("stage", "execute", "--root", dir, "--workspace", workspace,
                                         "--force", "--allow-execution", "--execution-command", JSON.generate(command),
                                         "--select", candidate_ids.first, "--timeout", "30")
        assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"

        counterexample_path = File.join(workspace, "counterexample.json")
        File.write(counterexample_path, JSON.pretty_generate(counterexample_artifact(candidate_ids.first)))
        stdout, stderr, status = run_cli("stage", "counterexample", "--root", dir, "--workspace", workspace,
                                         "--counterexample", counterexample_path)
        assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
        counterexamples = read_stage(workspace, "counterexample")
        assert_equal "open_counterexamples", counterexamples.fetch("status")
        assert_equal "open", counterexamples.dig("counterexamples", 0, "lifecycle_status")
        assert_equal [], counterexamples.fetch("proved_specifications")

        invalid_counterexample = File.join(workspace, "invalid_counterexample.json")
        File.write(invalid_counterexample, JSON.generate("schema_version" => 1, "id" => "short"))
        _out, stderr, status = run_cli("stage", "counterexample", "--root", dir, "--workspace", workspace,
                                       "--counterexample", invalid_counterexample)
        assert_equal 2, status.exitstatus
        assert_includes stderr, "counterexample schema validation failed"

        stdout, stderr, status = run_cli("stage", "report", "--root", dir, "--workspace", workspace)
        assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
        report = read_stage(workspace, "report")
        assert_equal "approved_unproved", report.fetch("gate_status")
        assert_equal "not_proved", report.fetch("proof_status")
        assert_equal [], report.dig("provenance", "proved_specifications")
        assert_equal candidate_ids.sort, report.dig("approval", "approved_normative_ids").sort
        assert_equal "passed", report.dig("execution", "status")
        assert_equal 1, report.dig("counterexamples", "counterexample_count")
        assert_equal false, File.exist?(marker)

        stdout, stderr, status = run_cli("validate", "--manifest", File.join(workspace, "manifest.json"))
        assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
      end
    end
  end

  def test_corrupted_manifest_and_artifact_are_rejected
    with_checkout do |dir|
      populate(dir)
      commit_fixture(dir)
      with_workspace do |workspace|
        _out, stderr, status = run_full(workspace, dir, ["--through", "descriptive"])
        assert_equal 0, status.exitstatus, stderr
        manifest_path = File.join(workspace, "manifest.json")
        original = File.binread(manifest_path)
        tampered = JSON.parse(original)
        tampered["stages"]["inventory"]["reason"] = "tampered status" if tampered.dig("stages", "inventory")
        tampered["stages"].fetch("inventory")["status"] = "complete"
        tampered["stages"].fetch("inventory")["details"] = { "tampered" => true }
        File.write(manifest_path, JSON.pretty_generate(tampered))

        stdout, stderr, status = run_cli("validate", "--manifest", manifest_path)
        assert_equal 4, status.exitstatus, stdout
        assert_includes stderr, "checksum mismatch"
        stdout, stderr, status = run_cli("show", "--workspace", workspace)
        assert_equal 4, status.exitstatus
        assert_includes stderr, "manifest error"
        _out, stderr, status = run_cli("stage", "evidence", "--root", dir, "--workspace", workspace)
        assert_equal 4, status.exitstatus

        # Restore valid manifest, then tamper with an artifact digest.
        File.binwrite(manifest_path, original)
        artifact_path = File.join(workspace, "stages", "inventory.json")
        original_artifact = File.binread(artifact_path)
        File.write(artifact_path, File.read(artifact_path) + " ")
        stdout, stderr, status = run_cli("validate", "--manifest", manifest_path)
        assert_equal 4, status.exitstatus, stdout
        assert_includes stderr, "artifact digest mismatch"

        # A matching file reached through a symlink must not count as a
        # workspace-contained stage artifact.
        File.binwrite(manifest_path, original)
        File.binwrite(artifact_path, original_artifact)
        external_copy = File.join(File.dirname(workspace), "inventory-copy.json")
        FileUtils.cp(artifact_path, external_copy)
        FileUtils.rm(artifact_path)
        File.symlink(external_copy, artifact_path)
        stdout, stderr, status = run_cli("validate", "--manifest", manifest_path)
        assert_equal 4, status.exitstatus, "symlinked artifact was accepted: #{stdout} #{stderr}"
        assert_includes stderr, "artifact escapes workspace"

        # Missing or malformed manifest is not accepted as valid.
        missing = File.join(workspace, "missing-manifest.json")
        _out, stderr, status = run_cli("validate", "--manifest", missing)
        assert_equal 2, status.exitstatus
        assert_includes stderr, "does not exist"
        malformed = File.join(workspace, "malformed.json")
        File.write(malformed, "{ not json")
        _out, stderr, status = run_cli("validate", "--manifest", malformed)
        assert_equal 4, status.exitstatus
        assert_includes stderr, "manifest JSON is invalid"
      end
    end
  end

  def test_manifest_validation_rejects_stage_evidence_digest_mismatch
    with_checkout do |dir|
      populate(dir)
      commit_fixture(dir)
      with_workspace do |workspace|
        _out, stderr, status = run_full(workspace, dir, ["--through", "descriptive"])
        assert_equal 0, status.exitstatus, stderr

        manifest_path = File.join(workspace, "manifest.json")
        document = manifest(workspace)
        document.dig("stages", "descriptive")["evidence_sha256"] = "f" * 64
        document["manifest_checksum"] = W.canonical_digest(document.reject { |key, _| key == "manifest_checksum" })
        File.write(manifest_path, JSON.pretty_generate(document))

        _stdout, stderr, status = run_cli("validate", "--manifest", manifest_path)
        assert_equal 4, status.exitstatus
        assert_includes stderr, "evidence digest mismatch"
      end
    end
  end

  def test_manifest_validation_rejects_downstream_stages_with_failed_dependencies
    with_checkout do |dir|
      populate(dir)
      commit_fixture(dir)
      with_workspace do |workspace|
        _out, stderr, status = run_full(workspace, dir, ["--through", "descriptive"])
        assert_equal 0, status.exitstatus, stderr

        manifest_path = File.join(workspace, "manifest.json")
        document = manifest(workspace)
        document.dig("stages", "evidence")["status"] = "failed"
        document["status"] = "blocked"
        document["manifest_checksum"] = W.canonical_digest(document.reject { |key, _| key == "manifest_checksum" })
        File.write(manifest_path, JSON.pretty_generate(document))

        _stdout, stderr, status = run_cli("validate", "--manifest", manifest_path)
        assert_equal 4, status.exitstatus
        assert_includes stderr, "requires evidence status complete"
      end
    end
  end

  def test_manifest_validation_rejects_completion_status_with_incomplete_stages
    with_checkout do |dir|
      populate(dir)
      commit_fixture(dir)
      with_workspace do |workspace|
        _out, stderr, status = run_full(workspace, dir, ["--through", "descriptive"])
        assert_equal 0, status.exitstatus, stderr

        manifest_path = File.join(workspace, "manifest.json")
        document = manifest(workspace)
        document["status"] = "complete"
        document["manifest_checksum"] = W.canonical_digest(document.reject { |key, _| key == "manifest_checksum" })
        File.write(manifest_path, JSON.pretty_generate(document))

        _stdout, stderr, status = run_cli("validate", "--manifest", manifest_path)
        assert_equal 4, status.exitstatus
        assert_includes stderr, "manifest status does not match stage statuses"
      end
    end
  end

  def test_manifest_validation_rejects_mismatched_workflow_task_identity
    with_checkout do |dir|
      populate(dir)
      commit_fixture(dir)
      with_workspace do |workspace|
        _out, stderr, status = run_full(workspace, dir, ["--through", "inventory"])
        assert_equal 0, status.exitstatus, stderr

        manifest_path = File.join(workspace, "manifest.json")
        document = manifest(workspace)
        document.fetch("workflow")["task"] = "W-RF01.4"
        document["manifest_checksum"] = W.canonical_digest(document.reject { |key, _| key == "manifest_checksum" })
        File.write(manifest_path, JSON.pretty_generate(document))

        _stdout, stderr, status = run_cli("validate", "--manifest", manifest_path)
        assert_equal 4, status.exitstatus
        assert_includes stderr, "workflow identity mismatch"
      end
    end
  end

  def test_evidence_stage_extracts_inventory_job_sources_and_lockfiles
    with_checkout do |dir|
      populate(dir)
      write(dir, "app/jobs/sync_job.rb", "class SyncJob; def perform; :synced; end; end\n")
      write(dir, "config/routes.rb", "Rails.application.routes.draw { post '/sync', to: 'sync#create' }\n")
      write(dir, "config/settings.yml", "feature_flags:\n  sync: true\n")
      write(dir, "gems.locked", "rails 8.0.5\n")
      write(dir, "package-lock.json", "{\"lockfileVersion\": 3}\n")
      commit_fixture(dir)
      with_workspace do |workspace|
        _out, stderr, status = run_full(workspace, dir, ["--through", "evidence"])
        assert_equal 0, status.exitstatus, stderr
        sources = read_stage(workspace, "evidence").fetch("sources").map { |source| source.fetch("path") }

        assert_includes sources, "app/jobs/sync_job.rb"
        assert_includes sources, "Gemfile"
        assert_includes sources, "Gemfile.lock"
        assert_includes sources, "gems.locked"
        assert_includes sources, "package-lock.json"
        assert_includes sources, "config/settings.yml"
        assert_includes sources, "config/routes.rb"
        coverage = read_stage(workspace, "evidence").fetch("coverage").to_h { |row| [row.fetch("source"), row] }
        assert_equal "not_scanned", coverage.dig("Gemfile", "status")
        assert_equal "not_scanned", coverage.dig("config/settings.yml", "status")
      end
    end
  end

  def test_evidence_stage_rejects_source_changed_after_inventory_with_same_dirty_path_set
    with_checkout do |dir|
      populate(dir)
      commit_fixture(dir)
      source_path = File.join(dir, "app/models/order.rb")
      File.write(source_path, File.read(source_path) + "# first dirty version\n")
      with_workspace do |workspace|
        _out, stderr, status = run_full(workspace, dir, ["--through", "inventory"])
        assert_equal 0, status.exitstatus, stderr

        File.write(source_path, File.read(source_path).sub("first dirty version", "second dirty version"))
        _out, stderr, status = run_cli("stage", "evidence", "--root", dir, "--workspace", workspace)
        assert_equal 2, status.exitstatus
        assert_includes stderr, "source digest does not match inventory"
      end
    end
  end

  def test_report_preserves_out_of_scope_inventory_paths_as_unknowns
    with_checkout do |dir|
      populate(dir)
      write(dir, "config/settings.yml", "feature_flags:\n  sync: true\n")
      commit_fixture(dir)
      with_workspace do |workspace|
        _out, _stderr, status = run_full(workspace, dir)
        assert_equal 3, status.exitstatus

        report = read_stage(workspace, "report")
        item = report.dig("descriptive", "unknowns").find do |unknown|
          unknown["path"] == "README.md" && unknown["status"] == "out_of_scope"
        end
        refute_nil item
        assert_equal "inventory_file_out_of_scope", item.fetch("kind")
        assert_equal "file is outside the declared read-only inventory categories", item.fetch("reason")
        assert_equal 1, report.dig("descriptive", "out_of_scope_summary", "count")
        unknown_paths = report.dig("descriptive", "unknowns").map { |unknown| unknown.fetch("path") }
        assert_includes unknown_paths, "Gemfile"
        assert_includes unknown_paths, "config/settings.yml"
      end
    end
  end

  def test_manifest_input_schema_is_versioned_and_checked_in
    schema = JSON.parse(File.read(File.join(ROOT, "rails_formal/schemas/workflow-manifest.schema.json")))
    assert_equal 1, schema.dig("properties", "schema_version", "const")
    assert_equal "rails_formal_workflow_manifest", schema.dig("properties", "kind", "const")
    assert_includes schema.fetch("required"), "manifest_checksum"
    assert_includes schema.fetch("required"), "contract"
    normative_schema = JSON.parse(File.read(File.join(ROOT, "rails_formal/schemas/workflow-normative-input.schema.json")))
    assert_equal ["normative"], normative_schema.fetch("required")
    assert_raises(ArgumentError) { RailsFormal::Validation.workflow_manifest!({ "schema_version" => 1 }) }
  end
end
