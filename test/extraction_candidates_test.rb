# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/extraction_candidates"
require_relative "../lib/rails_formal/validation"

class ExtractionCandidatesTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  FIXTURE = File.join(ROOT, "test", "fixtures", "extraction_candidates", "neutral_rails_app")
  CATALOG = File.join(ROOT, "rails_formal", "rules", "catalog.json")
  TOOL = File.join(ROOT, "tools", "extraction_candidates.rb")
  I = RailsFormal::ExtractionCandidates

  def setup
    @temp_dirs = []
  end

  def teardown
    @temp_dirs.reverse_each { |dir| FileUtils.rm_rf(dir) if File.exist?(dir) }
  end

  def fixture_document
    @@fixture_document ||= I.generate(
      root: FIXTURE, rules_path: CATALOG, repository: "neutral_rails_app", timeout: 60
    )
  end

  def deep_copy(value)
    JSON.parse(JSON.generate(value))
  end

  def run_cli(*args)
    Open3.capture3(RbConfig.ruby, TOOL, *args, chdir: ROOT)
  end

  def with_temp_fixture(copy_contract: true)
    dir = Dir.mktmpdir("rf03-extraction-candidates")
    @temp_dirs << dir
    FileUtils.cp_r(File.join(FIXTURE, "."), dir)
    FileUtils.rm_f(File.join(dir, "formal", "extraction_contract.json")) unless copy_contract
    yield dir
  end

  def source_sha256(path)
    Digest::SHA256.hexdigest(File.read(path, encoding: "utf-8").gsub("\r\n", "\n"))
  end

  def find_candidate(document, name)
    candidate = document.fetch("candidates").find { |entry| entry["name"] == name }
    refute_nil candidate, "missing candidate #{name}"
    candidate
  end

  def test_cli_help_forbidden_options_and_invalid_inputs
    stdout, stderr, status = run_cli("--help")
    assert_equal 0, status.exitstatus
    assert_includes stdout, "Usage:"
    assert_includes stdout, "generate"
    assert_includes stdout, "validate"
    assert_includes stdout, "never edits target source"
    assert_empty stderr

    _out, err, status = run_cli("generate", "--root", FIXTURE, "--apply")
    assert_equal 3, status.exitstatus
    assert_includes err, "forbidden"

    _out, err, status = run_cli("generate", "--root", FIXTURE, "--llm")
    assert_equal 3, status.exitstatus
    assert_includes err, "forbidden"

    _out, err, status = run_cli("generate", "--root", FIXTURE, "--execute")
    assert_equal 3, status.exitstatus
    assert_includes err, "forbidden"

    _out, err, status = run_cli("generate", "--root", FIXTURE, "--not-a-real-option")
    assert_equal 2, status.exitstatus
    assert_includes err, "invalid option"

    _out, err, status = run_cli("validate", "--input", File.join(ROOT, "does-not-exist.json"))
    assert_equal 1, status.exitstatus
    assert_includes err, "extraction_candidates"
  end

  def test_fixture_generates_scattered_typed_candidates_with_explicit_effect_boundaries
    document = fixture_document
    assert_same document, RailsFormal::Validation.extraction_candidates!(document)

    assert_equal 1, document.fetch("schema_version")
    assert_equal "rails_formal_extraction_candidates", document.fetch("kind")
    assert_equal "static_candidate_generation", document.fetch("mode")
    assert_equal "complete_with_unconfirmed", document.fetch("status")
    assert_equal false, document.dig("tool", "llm_used")
    assert_equal false, document.dig("tool", "target_ruby_executed")
    assert_equal "neutral_rails_app", document.dig("repository", "name")
    assert_equal "loaded", document.dig("independent_contract", "status")
    assert_equal "formal/extraction_contract.json", document.dig("independent_contract", "path")
    assert_match(/\A[0-9a-f]{64}\z/, document.dig("independent_contract", "sha256"))
    assert_equal "RailsFormal::BusinessRuleInventory", document.dig("inventory", "reused_module")

    governance = document.fetch("governance")
    assert_equal true, governance.fetch("candidate_only")
    assert_equal true, governance.fetch("auto_apply_forbidden")
    assert_equal false, governance.fetch("approved_for_refactor")
    assert_equal "not_established", governance.dig("normative_specification", "status")
    assert_equal false, governance.dig("normative_specification", "llm_used")
    assert_equal false, governance.dig("normative_specification", "llm_summary_is_normative")

    assert_equal 4, document.fetch("candidates").length
    assert_equal({ "authorization" => 1, "calculation" => 2, "approval" => 1 },
                 document.dig("analysis", "candidates", "by_kind"))

    auth = find_candidate(document, "leave_authorized")
    fee = find_candidate(document, "fee_within_limit")
    balance = find_candidate(document, "balance_sufficient")
    approval = find_candidate(document, "approval_open")
    [auth, fee, balance, approval].each do |candidate|
      assert_equal "safe_candidate_requires_review", candidate.fetch("status")
      assert_equal true, candidate.fetch("scattered"), candidate.fetch("name")
      assert_operator candidate.fetch("sites").length, :>=, 2
      assert_equal "requires_review", candidate.dig("review", "status")
      assert_equal false, candidate.dig("review", "approved")
      assert_equal true, candidate.dig("review", "auto_apply_forbidden")
      assert_equal true, candidate.dig("proposed_function", "pure")
      assert_equal true, candidate.dig("proposed_function", "typed")
      assert_empty candidate.dig("proposed_function", "hidden_effects")
      assert_empty candidate.dig("effect_boundary", "hidden_effects")
      assert_empty candidate.dig("effect_boundary", "unclassified_calls")
      assert_equal "complete", candidate.dig("contract", "status")
      assert_equal "matched", candidate.dig("contract", "oracle", "status")
      assert_equal false, candidate.dig("contract", "intended_specification_change")
      assert_equal "equivalent_over_finite_contract", candidate.dig("contract", "equivalence", "status")
      assert_equal false, candidate.dig("contract", "equivalence", "equivalence_claimed")
    end

    assert_equal %w[controller model policy], auth.fetch("scattered_categories")
    assert_equal %w[controller model policy service], fee.fetch("scattered_categories")
    assert_equal %w[model policy], balance.fetch("scattered_categories")
    assert_equal %w[controller model policy], approval.fetch("scattered_categories")

    auth_types = auth.dig("proposed_function", "parameters").to_h { |p| [p["name"], p["type"]] }
    assert_equal({ "actor_role" => "String", "actor_department" => "String", "owner_department" => "String" },
                 auth_types)
    fee_param = fee.dig("proposed_function", "parameters").first
    assert_equal "amount", fee_param.fetch("name")
    assert_equal "Integer", fee_param.fetch("type")
    assert_equal [0, 1, 10, 249, 250, 251, 374, 375, 750, 751], fee_param.fetch("domain")
    assert_equal "independent_contract", fee_param.fetch("domain_source")
    assert_equal ["approved_by_id"], approval.dig("proposed_function", "parameters").map { |p| p["name"] }
    assert_equal "Integer", approval.dig("proposed_function", "parameters").first.fetch("type")

    # Every candidate source span is repository-relative and matches the file digest.
    [auth, fee, balance, approval].each do |candidate|
      candidate.fetch("sites").each do |site|
        source = site.fetch("source")
        refute I.absolute_or_parent_path?(source.fetch("path"))
        refute_nil site["enclosing_method"]
        full_path = File.join(FIXTURE, source.fetch("path"))
        assert File.file?(full_path), source.fetch("path")
        assert_equal source_sha256(full_path), source.fetch("sha256"), source.fetch("path")
        assert_operator source.fetch("line"), :>=, 1
        assert_operator source.fetch("end_line"), :>=, source.fetch("line")
        assert_match(/\A[0-9a-f]{64}\z/, source.fetch("sha256"))
      end
    end

    # Independent contract: before/after observation domain, types, assumptions,
    # exceptions, effect order, frame, lazy evaluation, callbacks, transactions.
    [auth, fee, balance, approval].each do |candidate|
      contract = candidate.fetch("contract")
      before = contract.fetch("before")
      after = contract.fetch("after")
      %w[observation_domain types assumptions exceptions db_effect_order frame lazy_evaluation callbacks transactions].each do |field|
        assert before.key?(field), "#{candidate['name']} missing before.#{field}"
        assert after.key?(field), "#{candidate['name']} missing after.#{field}"
        assert_equal before[field], after[field], "#{candidate['name']} #{field} differs"
      end
      assert_equal true, before.dig("observation_domain", "finite")
      assert_equal "independent_contract", before.dig("observation_domain", "domain_source")
      refute_empty before.dig("observation_domain", "boundary_values")
      assert_equal "Boolean", before.dig("types", "return")
      refute_empty before.fetch("assumptions")
      assert_equal before.fetch("exceptions"), after.fetch("exceptions")
      assert_equal "passed", contract.dig("checks", "before_after_contract", "status")
      I::REQUIRED_CHECKS.each do |check|
        assert_equal "passed", contract.dig("checks", check, "status"), "#{candidate['name']} #{check}"
      end
    end
    assert_equal({ "true_count" => 3, "false_count" => 33, "domain_size" => 36 },
                 auth.dig("contract", "checks", "finite_domain_evaluation").slice("true_count", "false_count", "domain_size"))
    assert_equal 5, fee.dig("contract", "checks", "finite_domain_evaluation", "true_count")
    assert_equal 10, fee.dig("contract", "checks", "finite_domain_evaluation", "domain_size")
    assert_equal 24, balance.dig("contract", "checks", "finite_domain_evaluation", "true_count")
    assert_equal 48, balance.dig("contract", "checks", "finite_domain_evaluation", "domain_size")
    assert_equal 1, approval.dig("contract", "checks", "finite_domain_evaluation", "true_count")
    assert_equal "incomparable", balance.dig("contract", "checks", "semantic_diff_reused", "status")
    assert_equal "no_observed_difference", auth.dig("contract", "checks", "semantic_diff_reused", "status")

    fee_boundary = fee.fetch("effect_boundary")
    assert_equal 1, fee_boundary.dig("effect_counts", "db_reads")
    assert_operator fee_boundary.dig("effect_counts", "time_reads"), :>=, 1
    assert_operator fee_boundary.dig("effect_counts", "random_reads"), :>=, 1
    assert_operator fee_boundary.dig("effect_counts", "external_api_calls"), :>=, 1
    create_scope = "app/controllers/leave_requests_controller.rb#create"
    create_effects = fee.dig("contract", "before", "db_effect_order", "scopes", create_scope)
    refute_empty create_effects
    operations = create_effects.map { |event| [event["kind"], event["operation"]] }
    assert_includes operations, ["db_read", "Employee.find"]
    assert_includes operations, ["guard", "amount <= 250"]
    assert_includes operations, ["time_read", "Time.now"]
    assert_includes operations, ["random_read", "SecureRandom.hex"]
    assert_includes operations, ["external_api", "ExternalGateway.quote"]
    assert operations.index(["guard", "amount <= 250"]) < operations.index(["external_api", "ExternalGateway.quote"])

    approve_scope = "app/controllers/leave_requests_controller.rb#approve"
    approve_effects = approval.dig("contract", "before", "db_effect_order", "scopes", approve_scope)
    assert_includes approve_effects.map { |event| [event["kind"], event["operation"], event["inside_transaction"]] },
                    ["audit_write", "record.audit_approval!", true]
    assert_includes approve_effects.map { |event| [event["kind"], event["operation"], event["inside_transaction"]] },
                    ["db_write", "request.update!", true]
    transactions = approval.dig("contract", "before", "transactions")
    tx = transactions.find { |entry| entry["scope"] == approve_scope }
    refute_nil tx
    assert_equal ["record.audit_approval!", "request.update!"], tx.fetch("inside_effects")
    assert_equal({ "reads" => ["approved_by_id"], "writes" => ["status"] },
                 approval.dig("contract", "before", "frame", "callback_scopes", "app/models/leave_request.rb#ensure_approval_state"))
    callbacks = approval.dig("contract", "before", "callbacks")
    assert callbacks.any? { |cb| cb["class"] == "LeaveRequest" && cb["macro"] == "before_update" && cb["method"] == "ensure_approval_state" }
    lazy = auth.dig("contract", "before", "lazy_evaluation")
    assert_equal "equivalent_under_non_nil_assumptions", lazy.fetch("classification")
    assert_equal 2, lazy.fetch("short_circuit_operands").length

    assert_equal false, JSON.generate(document).include?(File.expand_path(FIXTURE))
  end

  def test_negative_examples_reject_call_order_lazy_eval_callback_and_transaction_changes
    document = fixture_document
    examples = document.fetch("negative_examples")
    assert_equal 4, examples.length
    assert_equal %w[call_order callback lazy_eval transaction],
                 examples.map { |entry| entry["mutation_kind"] }.sort
    assert_equal 4, document.dig("analysis", "negative_examples", "rejected")
    assert_equal 4, document.dig("analysis", "negative_examples", "passed")
    assert_equal 0, document.dig("analysis", "negative_examples", "failed")

    examples.each do |example|
      assert_equal "rejected", example.fetch("observed_status"), example.fetch("id")
      assert_equal "passed", example.fetch("negative_example_status"), example.fetch("id")
      assert_equal false, example.fetch("equivalence_claimed")
      assert_equal true, example.fetch("expected_rejected")
      refute_empty example.fetch("diff")
      refute_empty example.fetch("witness")
      assert_match(/\A[0-9a-f]{64}\z/, example.fetch("base_contract_sha256"))
      assert_match(/\A[0-9a-f]{64}\z/, example.fetch("mutated_contract_sha256"))
      refute_equal example.fetch("base_contract_sha256"), example.fetch("mutated_contract_sha256")
      expected_fields = example.fetch("expected_mismatch_fields")
      actual_fields = example.fetch("mismatch_fields")
      assert_empty(expected_fields - actual_fields, "#{example['id']} missing #{expected_fields - actual_fields}")
      assert_empty example.fetch("missing_expected_fields")
      assert_empty(example.fetch("diff").select { |diff| diff["before_sha256"] == diff["after_sha256"] })
    end

    by_kind = examples.to_h { |entry| [entry["mutation_kind"], entry] }
    assert_includes by_kind.fetch("call_order").fetch("mismatch_fields"), "db_effect_order"
    assert_includes by_kind.fetch("call_order").dig("mutation").fetch("scope"), "#approve"
    lazy_example = by_kind.fetch("lazy_eval")
    assert_includes lazy_example.fetch("mismatch_fields"), "db_effect_order"
    assert_includes lazy_example.fetch("mismatch_fields"), "lazy_evaluation"
    assert_equal 251, lazy_example.dig("witness", "input", "amount")
    callback_example = by_kind.fetch("callback")
    assert_includes callback_example.fetch("mismatch_fields"), "callbacks"
    assert_includes callback_example.fetch("mismatch_fields"), "frame"
    assert_equal "LeaveRequest", callback_example.dig("mutation", "class")
    transaction_example = by_kind.fetch("transaction")
    assert_includes transaction_example.fetch("mismatch_fields"), "transactions"
    assert_includes transaction_example.fetch("mismatch_fields"), "db_effect_order"
    assert_equal "request.update!", transaction_example.dig("mutation", "effect_operation")

    approval = find_candidate(document, "approval_open")
    fee = find_candidate(document, "fee_within_limit")
    assert_equal "passed", approval.dig("contract", "checks", "negative_examples", "status")
    assert_equal 3, approval.dig("contract", "checks", "negative_examples", "count")
    assert_equal "passed", fee.dig("contract", "checks", "negative_examples", "status")
    assert_equal 1, fee.dig("contract", "checks", "negative_examples", "count")
  end

  def test_hidden_time_random_external_effects_are_explicit_arguments_and_db_effects_fail_closed
    Dir.mktmpdir("rf03-hidden-effects") do |dir|
      @temp_dirs << dir
      FileUtils.mkdir_p(File.join(dir, "app/controllers"))
      FileUtils.mkdir_p(File.join(dir, "app/models"))
      FileUtils.mkdir_p(File.join(dir, "app/policies"))
      expression = 'actor.role == "manager" && Time.now.to_i >= 0 && SecureRandom.hex(8) == "x" && ExternalGateway.quote(1) == "q"'
      File.write(File.join(dir, "app/controllers/x_controller.rb"), <<~RUBY)
        # frozen_string_literal: true
        class XController < ApplicationController
          before_action :authenticate_user!
          def show
            owner = Employee.find(params[:id])
            actor = current_user
            return head :forbidden unless #{expression}
            render json: { ok: true }, status: :ok
          end
        end
      RUBY
      File.write(File.join(dir, "app/models/x.rb"), <<~RUBY)
        # frozen_string_literal: true
        class X < ApplicationRecord
          def allowed?(actor)
            #{expression}
          end
        end
      RUBY
      File.write(File.join(dir, "app/policies/x_policy.rb"), <<~RUBY)
        # frozen_string_literal: true
        class XPolicy
          def self.allowed?(actor)
            #{expression}
          end
        end
      RUBY

      document = I.generate(root: dir, rules_path: CATALOG, repository: "hidden_effects", timeout: 60)
      RailsFormal::Validation.extraction_candidates!(document)
      assert_equal 1, document.fetch("candidates").length
      candidate = document.fetch("candidates").first
      assert_equal "proposal_only", candidate.fetch("status")
      assert_equal "incomplete", candidate.dig("contract", "status")
      assert_equal "not_supplied", candidate.dig("contract", "oracle", "status")
      proposed = candidate.fetch("proposed_function")
      assert_equal true, proposed.fetch("pure")
      assert_empty proposed.fetch("hidden_effects")
      kinds = proposed.fetch("explicit_effects").map { |effect| effect["kind"] }.sort
      assert_equal %w[external_api random_read time_read], kinds
      proposed.fetch("explicit_effects").each do |effect|
        assert_equal "explicit_argument", effect.fetch("treatment")
        refute_empty effect.fetch("parameter")
        refute_nil effect.fetch("source")
      end
      lifts = proposed.fetch("explicit_arguments")
      assert_equal %w[external_result now_epoch random_token], lifts.map { |lift| lift["parameter"] }.sort
      assert_equal "Integer", lifts.find { |lift| lift["parameter"] == "now_epoch" }.fetch("type")
      assert_equal "String", lifts.find { |lift| lift["parameter"] == "random_token" }.fetch("type")
      parameter_names = proposed.fetch("parameters").map { |param| param["name"] }
      %w[actor_role now_epoch random_token external_result].each do |name|
        assert_includes parameter_names, name
      end
      assert proposed.fetch("parameters").any? { |param| param["name"] == "now_epoch" && param["domain_source"] == "lifted_effect" }
      lifted_args = candidate.dig("effect_boundary", "arguments").select { |arg| arg["origin"] == "lifted_effect" }
      assert_equal %w[external_result now_epoch random_token], lifted_args.map { |arg| arg["name"] }.sort
      assert_equal "passed_with_explicit_parameterization",
                   candidate.dig("contract", "checks", "expression_equivalence", "status")
      assert_equal "not_supplied", candidate.dig("contract", "checks", "independent_oracle", "status")
      refute_includes JSON.generate(document), File.expand_path(dir)

      # A database call inside the candidate expression is never hidden: it stays
      # in hidden_effects and the candidate fails closed instead of claiming purity.
      db_dir = File.join(dir, "db_guard")
      @temp_dirs << db_dir
      FileUtils.mkdir_p(File.join(db_dir, "app/controllers"))
      FileUtils.mkdir_p(File.join(db_dir, "app/models"))
      FileUtils.mkdir_p(File.join(db_dir, "app/policies"))
      db_expression = 'actor.role == "manager" && Employee.find(1).id == 1'
      {
        "app/controllers/x_controller.rb" => <<~RUBY,
          class XController < ApplicationController
            before_action :authenticate_user!
            def show
              actor = current_user
              return head :forbidden unless #{db_expression}
              render json: { ok: true }, status: :ok
            end
          end
        RUBY
        "app/models/x.rb" => <<~RUBY,
          class X < ApplicationRecord
            def allowed?(actor)
              #{db_expression}
            end
          end
        RUBY
        "app/policies/x_policy.rb" => <<~RUBY
          class XPolicy
            def self.allowed?(actor)
              #{db_expression}
            end
          end
        RUBY
      }.each { |relative, content| File.write(File.join(db_dir, relative), content) }

      db_document = I.generate(root: db_dir, rules_path: CATALOG, repository: "hidden_db", timeout: 60)
      RailsFormal::Validation.extraction_candidates!(db_document)
      db_candidate = db_document.fetch("candidates").first
      refute_nil db_candidate
      assert_equal "unsupported", db_candidate.fetch("status")
      assert_equal false, db_candidate.dig("proposed_function", "pure")
      hidden = db_candidate.dig("proposed_function", "hidden_effects")
      assert_equal ["db_read"], hidden.map { |effect| effect["kind"] }
      assert_equal "blocked_requires_explicit_effect", hidden.first.fetch("treatment")
      assert_equal hidden.map { |effect| effect["operation"] },
                   db_candidate.dig("effect_boundary", "hidden_effects").map { |effect| effect["operation"] }
    end
  end

  def test_missing_independent_contract_is_proposal_only_and_oracle_mismatch_blocks
    with_temp_fixture(copy_contract: false) do |dir|
      document = I.generate(root: dir, rules_path: CATALOG, repository: "no_contract", timeout: 60)
      RailsFormal::Validation.extraction_candidates!(document)
      assert_equal "complete_with_unconfirmed", document.fetch("status")
      assert_equal "not_supplied", document.dig("independent_contract", "status")
      refute_empty document.fetch("candidates")
      document.fetch("candidates").each do |candidate|
        assert_equal "proposal_only", candidate.fetch("status")
        assert_equal "incomplete", candidate.dig("contract", "status")
        assert_equal "not_supplied", candidate.dig("contract", "oracle", "status")
      end
      assert_empty document.fetch("negative_examples")
    end

    with_temp_fixture(copy_contract: true) do |dir|
      contract_path = File.join(dir, "formal", "extraction_contract.json")
      contract = JSON.parse(File.read(contract_path, encoding: "utf-8"))
      fee_contract = contract.fetch("candidates").find { |entry| entry["source_expression"] == "amount <= 250" }
      fee_contract["boundary_expectations"].find { |row| row["input"]["amount"] == 250 }["expected"] = false
      File.write(contract_path, JSON.generate(contract))
      document = I.generate(root: dir, rules_path: CATALOG, repository: "mismatch", timeout: 60)
      RailsFormal::Validation.extraction_candidates!(document)
      fee = find_candidate(document, "fee_within_limit")
      assert_equal "blocked", fee.fetch("status")
      assert_equal "mismatch", fee.dig("contract", "oracle", "status")
      assert_equal "failed", fee.dig("contract", "checks", "boundary_expectations", "status")
      refute_equal "safe_candidate_requires_review", fee.fetch("status")
      assert_equal 3, document.fetch("candidates").count { |candidate| candidate["status"] == "safe_candidate_requires_review" }
    end
  end

  def test_validation_and_cli_reject_tampered_documents_and_roundtrip_output
    document = deep_copy(fixture_document)
    Dir.mktmpdir("rf03-extraction-cli") do |dir|
      output = File.join(dir, "candidates.json")
      stdout, stderr, status = run_cli(
        "generate", "--root", FIXTURE, "--rules", CATALOG, "--contract",
        File.join(FIXTURE, "formal", "extraction_contract.json"),
        "--repository", "neutral_rails_app", "--output", output, "--timeout", "60"
      )
      assert_equal 0, status.exitstatus, stderr
      assert_empty stderr
      summary = JSON.parse(stdout)
      assert_equal "complete_with_unconfirmed", summary.fetch("status")
      assert_equal "candidates.json", summary.fetch("output")
      assert_equal Digest::SHA256.file(output).hexdigest, summary.fetch("output_sha256")
      assert_equal 4, summary.dig("candidates", "total")
      assert_equal 4, summary.dig("negative_examples", "rejected")
      refute_includes File.read(output), File.expand_path(FIXTURE)

      stdout, stderr, status = run_cli("validate", "--input", output)
      assert_equal 0, status.exitstatus, stderr
      validated = JSON.parse(stdout)
      assert_equal "valid", validated.fetch("status")
      assert_equal "complete_with_unconfirmed", validated.fetch("document_status")
      assert_equal 4, validated.dig("candidates", "total")

      text_out, _err, text_status = run_cli(
        "generate", "--root", FIXTURE, "--rules", CATALOG, "--repository", "neutral_rails_app", "--format", "text"
      )
      assert_equal 0, text_status.exitstatus
      assert_includes text_out, "candidate candidate-"
      assert_includes text_out, "negative negative-"
      assert_includes text_out, "independent_contract: loaded"

      tampered_dir = File.join(dir, "tampered")
      FileUtils.mkdir_p(tampered_dir)

      cases = {}
      tampered = deep_copy(document)
      tampered.fetch("candidates").first["status"] = "safe_candidate_requires_review"
      tampered.dig("candidates", 0, "contract")["checks"].fetch("finite_domain_evaluation")["status"] = "failed"
      cases["failed_safe_check"] = tampered

      tampered = deep_copy(document)
      tampered.fetch("governance")["approved_for_refactor"] = true
      cases["approved_for_refactor"] = tampered

      tampered = deep_copy(document)
      tampered.fetch("negative_examples").first["equivalence_claimed"] = true
      cases["negative_equivalence_claimed"] = tampered

      tampered = deep_copy(document)
      tampered.fetch("negative_examples").first["mutation_kind"] = "reordered_callback_removed"
      cases["unknown_mutation_kind"] = tampered

      tampered = deep_copy(document)
      tampered.fetch("candidates").first.fetch("sites").first.fetch("source")["path"] = "../outside.rb"
      cases["escaped_source_path"] = tampered

      tampered = deep_copy(document)
      tampered.fetch("candidates").first.fetch("proposed_function")["hidden_effects"] = [
        { "kind" => "time_read", "operation" => "Time.now" }
      ]
      cases["hidden_effect_on_pure_candidate"] = tampered

      tampered = deep_copy(document)
      tampered.fetch("negative_examples").pop
      cases["missing_negative_kind"] = tampered

      tampered = deep_copy(document)
      tampered.fetch("analysis").dig("candidates")["total"] += 1
      cases["unbalanced_candidate_count"] = tampered

      tampered = deep_copy(document)
      tampered.fetch("candidates").first.fetch("contract").fetch("before").delete("frame")
      cases["missing_contract_frame"] = tampered

      cases.each do |name, value|
        assert_raises(ArgumentError, name) { RailsFormal::Validation.extraction_candidates!(value) }
      end

      invalid_path = File.join(dir, "invalid.json")
      File.write(invalid_path, JSON.generate(cases.fetch("failed_safe_check")))
      stdout, stderr, status = run_cli("validate", "--input", invalid_path)
      assert_equal 1, status.exitstatus
      assert_equal "invalid", JSON.parse(stdout).fetch("status")
      assert_includes stderr, "extraction_candidates"
    end
  end

  def test_static_scan_never_executes_target_ruby_and_generation_is_deterministic
    with_temp_fixture(copy_contract: true) do |dir|
      marker = File.join(dir, "executed.marker")
      File.write(File.join(dir, "app/models/execution_trap.rb"), <<~RUBY)
        File.write(#{marker.inspect}, "executed")
        raise "target Ruby must not be loaded"
      RUBY
      first = I.generate(root: dir, rules_path: CATALOG, repository: "trap_fixture", timeout: 60)
      refute File.exist?(marker), "target Ruby source was executed"
      assert_equal false, first.dig("tool", "target_ruby_executed")
      second = I.generate(root: dir, rules_path: CATALOG, repository: "trap_fixture", timeout: 60)
      assert_equal first.fetch("input_manifest_sha256"), second.fetch("input_manifest_sha256")
      strip_timing = lambda do |value|
        copy = deep_copy(value)
        copy.fetch("tool").delete("duration_seconds")
        copy
      end
      assert_equal strip_timing.call(first), strip_timing.call(second)
    end
  end
end
