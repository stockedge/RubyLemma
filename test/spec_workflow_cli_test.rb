# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "tmpdir"
require "fileutils"
require "digest"
require_relative "../tools/spec_workflow"
require_relative "../lib/rails_formal/spec_change_support"
require_relative "../lib/rails_formal/spec_answerability_gate"
require_relative "../lib/rails_formal/predicate_rules"
require_relative "../lib/rails_formal/non_nil_rules"
require_relative "../lib/rails_formal/truthy_rules"
require_relative "../lib/rails_formal/falsey_rules"
require_relative "../lib/rails_formal/empty_rules"
require_relative "../lib/rails_formal/frozen_rules"
require_relative "../lib/rails_formal/exist_rules"
require_relative "../lib/rails_formal/nil_rules"
require_relative "../lib/rails_formal/include_rules"
require_relative "../lib/rails_formal/exclude_rules"
require_relative "../lib/rails_formal/hash_key_rules"
require_relative "../lib/rails_formal/collection_rules"
require_relative "../lib/rails_formal/have_attributes_rules"
require_relative "../lib/rails_formal/cover_rules"
require_relative "../lib/rails_formal/respond_to_rules"
%w[include_false_nil include_false_nil_literals include_true_nil include_true_nil_literals include_true_false].each do |rule_file|
  require_relative "../lib/rails_formal/#{rule_file}_rules"
end
%w[include_odd include_even include_positive include_negative include_zero all_odd all_even all_positive all_negative all_zero].each do |rule_file|
  require_relative "../lib/rails_formal/#{rule_file}_rules"
end
%w[include_odd_even include_positive_negative include_odd_zero include_positive_zero include_negative_zero include_positive_negative_zero include_odd_even_zero include_odd_positive_zero include_odd_negative_zero include_even_positive_zero include_even_negative_zero include_odd_even_positive include_odd_even_negative include_odd_positive_negative include_even_positive_negative].each do |rule_file|
  require_relative "../lib/rails_formal/#{rule_file}_rules"
end
%w[exclude_negative exclude_positive exclude_even exclude_zero exclude_odd exclude_odd_even exclude_positive_negative exclude_even_zero exclude_odd_zero exclude_positive_zero exclude_negative_zero exclude_odd_positive exclude_odd_negative exclude_even_positive exclude_even_negative].each do |rule_file|
  require_relative "../lib/rails_formal/#{rule_file}_rules"
end
%w[prefix exclude_prefix substring exclude_substring].each do |rule_file|
  require_relative "../lib/rails_formal/#{rule_file}_rules"
end
%w[contain_odd_even contain_odd_positive contain_odd_odd contain_even_even contain_positive_negative contain_positive_positive contain_negative_negative contain_zero_zero contain_positive_zero contain_negative_zero contain_odd_zero contain_even_zero contain_literal_even contain_literal_zero contain_literal_odd contain_literal_positive contain_literal_negative contain_literal_nil contain_nil_be_nil contain_be_nil_be_nil contain_literal_falsey contain_literal_truthy contain_false_falsey contain_false_nil contain_true_nil contain_nil_falsey contain_be_nil_falsey contain_falsey_falsey].each do |rule_file|
  require_relative "../lib/rails_formal/#{rule_file}_rules"
end
require_relative "../lib/rails_formal/approval_cli"
require_relative "fixtures/rspec_expectation_extractor/amount_approval_rule"

class SpecWorkflowCliTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  CLI = File.join(REPO_ROOT, "tools", "spec_workflow.rb")
  MINITEST_EVIDENCE_FIXTURE = File.expand_path(
    "fixtures/rspec_expectation_extractor/ledger_account_minitest.rb", __dir__
  )
  S = RailsFormal::SpecChangeSupport

  def test_output_write_failure_preserves_existing_json_file
    Dir.mktmpdir("workflow-atomic-output") do |dir|
      path = File.join(dir, "receipt.json")
      File.write(path, "{\"previous\":true}\n")
      unserializable = Object.new
      def unserializable.to_json(*)
        raise TypeError, "fixture serialization failure"
      end
      assert_raises(TypeError) { SpecWorkflowCli.write_output(path, unserializable) }
      assert_equal({ "previous" => true }, JSON.parse(File.read(path)))
      assert_equal ["receipt.json"], Dir.children(dir)
    end
  end

  def test_rename_failure_preserves_existing_receipt_and_cleans_temporary_file
    Dir.mktmpdir("workflow-atomic-rename") do |dir|
      path = File.join(dir, "receipt.json")
      previous = "{\"previous\":true}\n"
      File.write(path, previous)
      original_rename = File.method(:rename)
      File.define_singleton_method(:rename) { |_source, _destination| raise Errno::EACCES, "injected rename failure" }
      begin
        assert_raises(Errno::EACCES) { SpecWorkflowCli.write_output(path, "current" => true) }
      ensure
        File.define_singleton_method(:rename, original_rename)
      end
      assert_equal previous, File.read(path)
      assert_equal ["receipt.json"], Dir.children(dir)
    end
  end

  def test_cli_json_survives_c_locale
    out, err, status = Open3.capture3({ "LANG" => "C", "LC_ALL" => "C" }, "ruby", CLI, "extract", "--domain", "discount")
    assert status.success?, err
    doc = JSON.parse(out)
    assert_equal "discounted_price", doc.dig("target", "method")
    refute_empty doc.fetch("expectations")
  end

  def test_verify_contract_graph_cli_reports_schema_and_lean_results
    graph_test = Object.new.extend(Module.new do
      define_method(:make_graph) do
        gate = RailsFormal::SpecAnswerabilityGate
        formula = { "ge" => [{ "var" => "x" }, { "int" => 0 }] }
        make_contract = lambda do |id|
          { "id" => id, "version" => "1.0.0", "precondition" => "(x >= 0)",
            "guarantee" => "(x >= 0)", "conclusion" => "(x >= 0)",
            "formal" => { "precondition" => formula, "guarantee" => formula, "conclusion" => formula },
            "db_changes" => [], "external_side_effects" => [] }
        end
        child = make_contract.call("child")
        { "schema_version" => gate::CONTRACT_GRAPH_SCHEMA_VERSION, "kind" => gate::CONTRACT_GRAPH_KIND,
          "root_id" => "parent", "formal_context" => { "variables" => { "x" => "Int" } },
          "contracts" => [make_contract.call("parent"), child],
          "edges" => [{ "parent" => "parent", "child" => "child", "child_contract_sha256" => gate.contract_sha256(child),
                        "unresolved_dependencies" => [] }] }
      end
    end)

    Dir.mktmpdir("contract-graph-cli") do |dir|
      graph_path = File.join(dir, "graph.json")
      File.write(graph_path, JSON.pretty_generate(graph_test.make_graph))
      out, err, status = Open3.capture3("ruby", CLI, "verify-contract-graph", "--input", graph_path)
      assert status.success?, err
      report = JSON.parse(out)
      assert_equal true, report.fetch("schema_valid")
      assert_equal "verified", report.fetch("status")
      assert_equal "lean_checked", report.dig("edges", 0, "implication_verification", "status")
      assert_match(/\A[0-9a-f]{64}\z/, report.fetch("schema_artifact_sha256"))
      assert_equal Digest::SHA256.file(File.join(REPO_ROOT, "lib/rails_formal/spec_answerability_gate.rb")).hexdigest,
                   report.fetch("verifier_source_sha256")
      assert_match(/\A[0-9a-f]{64}\z/, report.fetch("proof_environment_sha256"))
      assert_equal report.fetch("schema_artifact_sha256"), report.dig("proof_environment", "schema_artifact_sha256")
      assert_match(/\A[0-9a-f]{64}\z/, report.dig("proof_environment", "input_graph_sha256"))
      assert_match(/\A[0-9a-f]{64}\z/, report.dig("proof_environment", "current_digest_input_sha256"))
      assert_equal Digest::SHA256.hexdigest(JSON.generate(report.fetch("proof_environment"))),
                   report.fetch("proof_environment_sha256")
      assert_equal "lean_checked", report.dig("proof_environment", "edge_receipts", 0, "status")
      assert_match(/\A[0-9a-f]{64}\z/, report.dig("proof_environment", "edge_receipts", 0, "lean_source_sha256"))

      boolean_graph = graph_test.make_graph
      boolean_graph["formal_context"]["variables"]["enabled"] = "Bool"
      boolean_condition = { "not" => { "var" => "enabled" } }
      boolean_graph.fetch("contracts").each do |contract|
        contract["formal"] = { "precondition" => boolean_condition, "guarantee" => boolean_condition,
                               "conclusion" => boolean_condition }
        contract["precondition"] = "not (enabled)"
        contract["guarantee"] = "not (enabled)"
        contract["conclusion"] = "not (enabled)"
      end
      boolean_graph.fetch("edges").first["child_contract_sha256"] =
        RailsFormal::SpecAnswerabilityGate.contract_sha256(boolean_graph.fetch("contracts").last)
      boolean_graph_path = File.join(dir, "boolean-graph.json")
      File.write(boolean_graph_path, JSON.pretty_generate(boolean_graph))
      out, err, status = Open3.capture3("ruby", CLI, "verify-contract-graph", "--input", boolean_graph_path)
      assert status.success?, err
      boolean_report = JSON.parse(out)
      assert_equal "verified", boolean_report.fetch("status"), boolean_report.inspect
      assert_equal "lean_checked", boolean_report.dig("edges", 0, "implication_verification", "status")
      assert_includes boolean_report.dig("edges", 0, "implication_verification", "lean_source"), "enabled = true"

      previous = report.fetch("proof_environment_sha256")
      out, err, status = Open3.capture3("ruby", CLI, "verify-contract-graph", "--input", graph_path,
                                       "--previous-proof-environment-sha256", previous)
      assert status.success?, err
      report = JSON.parse(out)
      assert_equal true, report.fetch("previous_environment_match")
      assert_equal true, report.fetch("verification_reran")

      changed_graph = graph_test.make_graph
      changed_graph.fetch("contracts").first["version"] = "1.0.1"
      File.write(graph_path, JSON.pretty_generate(changed_graph))
      out, err, status = Open3.capture3("ruby", CLI, "verify-contract-graph", "--input", graph_path,
                                       "--previous-proof-environment-sha256", previous)
      assert status.success?, err
      report = JSON.parse(out)
      assert_equal false, report.fetch("previous_environment_match")
      assert_equal true, report.fetch("verification_reran")
      assert_equal "lean_checked", report.dig("edges", 0, "implication_verification", "status")

      receipt_graph_path = File.join(dir, "receipt-graph.json")
      receipt_path = File.join(dir, "proof-receipt.json")
      receipt_graph = graph_test.make_graph
      File.write(receipt_graph_path, JSON.pretty_generate(receipt_graph))
      out, err, status = Open3.capture3("ruby", CLI, "verify-contract-graph", "--input", receipt_graph_path,
                                       "--receipt", receipt_path)
      assert status.success?, err
      first_receipt = JSON.parse(File.read(receipt_path))
      assert_equal JSON.parse(out).fetch("proof_environment_sha256"), first_receipt.fetch("proof_environment_sha256")

      out, err, status = Open3.capture3("ruby", CLI, "verify-contract-graph", "--input", receipt_graph_path,
                                       "--receipt", receipt_path)
      assert status.success?, err
      report = JSON.parse(out)
      assert_equal true, report.fetch("previous_environment_match")

      receipt_graph.fetch("contracts").first["version"] = "1.0.1"
      File.write(receipt_graph_path, JSON.pretty_generate(receipt_graph))
      out, err, status = Open3.capture3("ruby", CLI, "verify-contract-graph", "--input", receipt_graph_path,
                                       "--receipt", receipt_path)
      assert status.success?, err
      report = JSON.parse(out)
      assert_equal false, report.fetch("previous_environment_match")
      assert_equal "verified", report.fetch("status")
      assert_equal "lean_checked", report.dig("edges", 0, "implication_verification", "status")

      out, err, status = Open3.capture3("ruby", CLI, "verify-contract-graph", "--input", receipt_graph_path,
                                       "--receipt", receipt_path)
      assert status.success?, err
      assert_equal true, JSON.parse(out).fetch("previous_environment_match")

      invalid_receipt = File.join(dir, "invalid-receipt.json")
      invalid_receipt_text = JSON.generate("proof_environment_sha256" => "bad")
      File.write(invalid_receipt, invalid_receipt_text)
      _out, err, status = Open3.capture3("ruby", CLI, "verify-contract-graph", "--input", receipt_graph_path,
                                         "--receipt", invalid_receipt)
      refute status.success?
      assert_match(/previous proof environment digest must be a lowercase SHA-256/, err)
      assert_equal invalid_receipt_text, File.read(invalid_receipt)

      invalid_graph = graph_test.make_graph
      invalid_graph.fetch("contracts").first.delete("formal")
      File.write(graph_path, JSON.pretty_generate(invalid_graph))
      out, err, status = Open3.capture3("ruby", CLI, "verify-contract-graph", "--input", graph_path)
      assert status.success?, err
      report = JSON.parse(out)
      assert_equal false, report.fetch("schema_valid")
      assert_equal "invalid", report.fetch("status")
    end
  end

  def test_contract_edge_lean_operators_prove_and_reject_obligations
    gate = RailsFormal::SpecAnswerabilityGate
    p_var = { "var" => "p" }
    q_var = { "var" => "q" }
    premise = { "and" => [{ "ne" => [p_var, q_var] }, p_var] }
    consequence = { "ne" => [q_var, p_var] }
    render = lambda do |ast|
      case ast
      when p_var then "p"
      when q_var then "q"
      when premise then "((p != q) and p)"
      when consequence then "(q != p)"
      else raise "unexpected test formula: #{ast.inspect}"
      end
    end
    make_contract = lambda do |id, precondition, guarantee = p_var|
      guarantee_text = render.call(guarantee)
      { "id" => id, "precondition" => render.call(precondition), "guarantee" => guarantee_text,
        "conclusion" => guarantee_text,
        "formal" => { "precondition" => precondition, "guarantee" => guarantee, "conclusion" => guarantee } }
    end
    graph = { "formal_context" => { "variables" => { "p" => "Prop", "q" => "Prop" } } }

    proved = gate.verify_contract_edge_implications(make_contract.call("parent", premise),
                                                    make_contract.call("child", consequence), graph)
    assert_equal "lean_checked", proved.fetch("status"), proved.inspect
    assert_equal [[], []], proved.fetch("axiom_dependencies").values
    assert_includes proved.fetch("lean_source"), "∀ (p : Prop) (q : Prop)"
    assert_includes proved.fetch("lean_source"), "(p ≠ q) ∧ p"
    assert_includes proved.fetch("lean_source"), "\u2192 ((q \u2260 p))"
    assert_includes proved.fetch("lean_source"), "exact Ne.symm h.1"
    refute_includes proved.fetch("lean_source"), "import Lean"
    refute_includes proved.fetch("lean_source"), "omega"
    refute_includes proved.fetch("lean_source"), "Rails.StringAmbiguity"
    refute_includes proved.fetch("lean_source"), "Rails.CollectionAmbiguity"
    assert_includes proved.fetch("lean_source"), "#print axioms parent_precondition_implies_child_requirement"

    rejected = gate.verify_contract_edge_implications(make_contract.call("parent", p_var),
                                                      make_contract.call("child", q_var), graph)
    assert_equal "unknown", rejected.fetch("status")
    assert_equal "formal_obligation_not_proved", rejected.fetch("reason")
    refute rejected.fetch("timed_out", false)
  end

  def test_contract_ne_symmetry_does_not_bypass_general_search_for_unrelated_consequence
    gate = RailsFormal::SpecAnswerabilityGate
    var = ->(name) { { "var" => name } }
    ne = ->(left, right) { { "ne" => [var.call(left), var.call(right)] } }
    zero = { "int" => 0 }
    premise = { "and" => [{ "ne" => [var.call("x"), zero] }, { "gt" => [var.call("x"), { "int" => 2 }] }] }
    conclusion = { "gt" => [var.call("x"), { "int" => 1 }] }
    assert_nil gate.contract_ne_symmetry_projection(premise, conclusion)
    assert_equal "h.1", gate.contract_ne_symmetry_projection(premise, { "ne" => [zero, var.call("x")] })
    nested = { "and" => [var.call("irrelevant"), { "and" => [{ "ne" => [var.call("x"), zero] }, var.call("x")] }] }
    assert_equal "h.2.1", gate.contract_ne_symmetry_projection(nested, { "ne" => [zero, var.call("x")] })
    disjunction = { "or" => [{ "ne" => [var.call("x"), zero] }, ne.call("a", "b")] }
    assert_nil gate.contract_ne_symmetry_projection(disjunction, { "ne" => [zero, var.call("x")] })

    gt_two = { "gt" => [var.call("x"), { "int" => 2 }] }
    gt_one = { "gt" => [var.call("x"), { "int" => 1 }] }
    swapped_ne = { "ne" => [zero, var.call("x")] }
    contract = lambda do |id, pre, guarantee|
      rendered_pre = gate.render_contract_formula(pre)
      rendered_guarantee = gate.render_contract_formula(guarantee)
      { "id" => id, "precondition" => rendered_pre, "guarantee" => rendered_guarantee,
        "conclusion" => rendered_guarantee,
        "formal" => { "precondition" => pre, "guarantee" => guarantee, "conclusion" => guarantee } }
    end
    proved = gate.verify_contract_edge_implications(
      contract.call("parent", premise, swapped_ne),
      contract.call("child", gt_one, premise),
      { "formal_context" => { "variables" => { "x" => "Int" } } }
    )
    assert_equal "lean_checked", proved.fetch("status"), proved.inspect
    assert_includes proved.fetch("lean_source"), "omega"
    assert_includes proved.fetch("lean_source"), "exact Ne.symm h.1"
  end

  def test_verify_contract_graph_cli_reports_fresh_evidence_binding_status
    Dir.mktmpdir("contract-graph-cli-fresh-evidence") do |dir|
      graph = evidence_bound_contract_graph(dir)
      graph_path = File.join(dir, "graph.json")
      File.write(graph_path, JSON.pretty_generate(graph))

      out, err, status = Open3.capture3("ruby", CLI, "verify-contract-graph", "--input", graph_path,
                                        "--repo-root", dir)
      assert status.success?, err
      report = JSON.parse(out)
      assert_equal "verified", report.fetch("status"), report.inspect
      assert_equal "all_nodes_digest_bound", report.fetch("evidence_binding_status")
      assert_equal "digest_bound_evidence_checked_not_semantically_proved", report.fetch("runtime_semantic_binding")
      assert_empty report.fetch("stale_evidence_nodes")
    end
  end

  def test_verify_contract_graph_cli_rejects_stale_evidence_binding_with_nonzero_exit
    Dir.mktmpdir("contract-graph-cli-stale-evidence") do |dir|
      graph = evidence_bound_contract_graph(dir)
      File.write(File.join(dir, "child_spec.rb"), "child evidence tampered after binding\n")
      graph_path = File.join(dir, "graph.json")
      File.write(graph_path, JSON.pretty_generate(graph))

      out, err, status = Open3.capture3("ruby", CLI, "verify-contract-graph", "--input", graph_path,
                                        "--repo-root", dir)
      refute status.success?, "stale evidence binding must fail the CLI"
      report = JSON.parse(out)
      assert_equal "evidence_stale", report.fetch("status"), report.inspect
      assert_equal false, report.fetch("valid")
      assert_equal "stale", report.fetch("evidence_binding_status")
      assert_includes report.fetch("invalidated_parents"), "parent"
      refute_empty report.fetch("invalidated_parents")
      assert_includes report.fetch("stale_evidence_nodes"), "child"
    end
  end

  def fresh_minitest_evidence_doc
    doc = RailsFormal::RSpecExpectationExtractor.extract_minitest(
      test_path: MINITEST_EVIDENCE_FIXTURE, repo_root: REPO_ROOT
    )
    JSON.parse(JSON.generate(doc))
  end

  def write_minitest_evidence_contract_graph(dir, documents)
    gate = RailsFormal::SpecAnswerabilityGate
    formula = { "ge" => [{ "var" => "x" }, { "int" => 0 }] }
    make_contract = lambda do |id|
      { "id" => id, "version" => "1.0.0", "precondition" => "(x >= 0)",
        "guarantee" => "(x >= 0)", "conclusion" => "(x >= 0)",
        "formal" => { "precondition" => formula, "guarantee" => formula, "conclusion" => formula },
        "db_changes" => [], "external_side_effects" => [] }
    end
    parent = make_contract.call("parent")
    child = make_contract.call("child")
    [parent, child].each do |contract|
      id = contract.fetch("id")
      filename = "#{id}_minitest_evidence.json"
      path = File.join(dir, filename)
      File.write(path, JSON.pretty_generate(documents.fetch(id)), encoding: "utf-8")
      contract["evidence_binding"] = {
        "evidence_path" => filename,
        "evidence_sha256" => Digest::SHA256.file(path).hexdigest,
        "framework" => "minitest"
      }
    end
    { "schema_version" => gate::CONTRACT_GRAPH_SCHEMA_VERSION, "kind" => gate::CONTRACT_GRAPH_KIND,
      "root_id" => "parent", "formal_context" => { "variables" => { "x" => "Int" } },
      "contracts" => [parent, child],
      "edges" => [{ "parent" => "parent", "child" => "child",
                    "child_contract_sha256" => gate.contract_sha256(child),
                    "unresolved_dependencies" => [] }] }
  end

  def test_verify_contract_graph_cli_verifies_fresh_minitest_evidence_integrity
    Dir.mktmpdir("contract-graph-cli-minitest-integrity", REPO_ROOT) do |dir|
      documents = { "parent" => fresh_minitest_evidence_doc, "child" => fresh_minitest_evidence_doc }
      graph_path = File.join(dir, "graph.json")
      File.write(graph_path, JSON.pretty_generate(write_minitest_evidence_contract_graph(dir, documents)))

      out, err, status = Open3.capture3(
        "ruby", CLI, "verify-contract-graph", "--input", graph_path,
        "--repo-root", dir, "--verify-evidence-integrity"
      )
      assert status.success?, err
      report = JSON.parse(out)
      assert_equal "verified", report.fetch("status"), report.inspect
      assert_equal true, report.fetch("valid")
      assert_equal "all_nodes_verifier_checked", report.fetch("evidence_binding_status")
      assert_equal true, report.dig("evidence_verifier_results", "parent", "valid")
      assert_equal true, report.dig("evidence_verifier_results", "child", "valid")
      assert_equal "minitest", report.dig("evidence_verifier_results", "child", "framework")
    end
  end

  def test_verify_contract_graph_cli_rejects_tampered_minitest_evidence_integrity
    Dir.mktmpdir("contract-graph-cli-minitest-tampered", REPO_ROOT) do |dir|
      parent_doc = fresh_minitest_evidence_doc
      child_doc = fresh_minitest_evidence_doc
      target = child_doc.fetch("expectations").find do |expectation|
        expectation["execution_status"] == "passed" && expectation["extraction_status"] == "extracted"
      end
      refute_nil target
      target.fetch("runtime_evidence").first["observed_value"] = 999_999
      graph = write_minitest_evidence_contract_graph(dir, { "parent" => parent_doc, "child" => child_doc })
      graph_path = File.join(dir, "graph.json")
      File.write(graph_path, JSON.pretty_generate(graph))

      out, err, status = Open3.capture3(
        "ruby", CLI, "verify-contract-graph", "--input", graph_path,
        "--repo-root", dir, "--verify-evidence-integrity"
      )
      refute status.success?, "tampered Minitest evidence must fail integrity verification"
      report = JSON.parse(out)
      assert_equal "evidence_stale", report.fetch("status"), report.inspect
      assert_equal false, report.fetch("valid")
      assert_includes report.fetch("errors"), "evidence_integrity_failed:child"
      assert_equal false, report.dig("evidence_verifier_results", "child", "valid")
      assert_includes report.fetch("stale_evidence_nodes"), "child"
    end
  end

  def evidence_bound_contract_graph(dir)
    gate = RailsFormal::SpecAnswerabilityGate
    formula = { "ge" => [{ "var" => "x" }, { "int" => 0 }] }
    make_contract = lambda do |id|
      { "id" => id, "version" => "1.0.0", "precondition" => "(x >= 0)",
        "guarantee" => "(x >= 0)", "conclusion" => "(x >= 0)",
        "formal" => { "precondition" => formula, "guarantee" => formula, "conclusion" => formula },
        "db_changes" => [], "external_side_effects" => [] }
    end
    parent = make_contract.call("parent")
    child = make_contract.call("child")
    File.write(File.join(dir, "parent_spec.rb"), "parent evidence v1\n")
    File.write(File.join(dir, "child_spec.rb"), "child evidence v1\n")
    [parent, child].each do |contract|
      filename = "#{contract.fetch('id')}_spec.rb"
      contract["evidence_binding"] = {
        "evidence_path" => filename,
        "evidence_sha256" => Digest::SHA256.file(File.join(dir, filename)).hexdigest,
        "framework" => "rspec"
      }
    end
    { "schema_version" => gate::CONTRACT_GRAPH_SCHEMA_VERSION, "kind" => gate::CONTRACT_GRAPH_KIND,
      "root_id" => "parent", "formal_context" => { "variables" => { "x" => "Int" } },
      "contracts" => [parent, child],
      "edges" => [{ "parent" => "parent", "child" => "child",
                    "child_contract_sha256" => gate.contract_sha256(child),
                    "unresolved_dependencies" => [] }] }
  end

  def test_extended_rspec_extract_records_change_matcher_without_calling_it_equality
    spec = File.join(REPO_ROOT, "test/fixtures/rspec_expectation_extractor/amount_approval_rule_spec.rb")
    out, err, status = Open3.capture3("ruby", CLI, "extract", "--extended", "--spec", spec,
                                     "--class", "NeutralAmountApprovalRule", "--method", "approvable?")
    assert status.success?, err
    doc = JSON.parse(out)
    assert_equal "NeutralAmountApprovalRule", doc.dig("target", "class")
    assert_equal "rspec", doc.fetch("framework")
    assert_match(/\A[0-9a-f]{64}\z/, doc.fetch("extractor_sha256"))
    refute_empty doc.fetch("expectations")
  end

  def test_generalize_rejects_extractor_ir_after_its_source_changes
    Dir.mktmpdir("workflow-stale-ir") do |dir|
      spec = File.join(dir, "stale_policy_spec.rb")
      artifact = File.join(dir, "expectations.json")
      File.write(spec, <<~RUBY)
        class StaleWorkflowPolicy
          def self.allowed?(value) = value.positive?
        end
        RSpec.describe StaleWorkflowPolicy do
          it "allows positive values" do
            expect(StaleWorkflowPolicy.allowed?(1)).to eq(true)
          end
        end
      RUBY

      out, err, status = Open3.capture3("ruby", CLI, "extract", "--spec", spec,
        "--class", "StaleWorkflowPolicy", "--method", "allowed?", "--output", artifact)
      assert status.success?, err
      extracted = JSON.parse(out)
      assert_equal "rspec", extracted.fetch("framework")
      assert_equal "source_unchanged", extracted.dig("runtime_probe", "observation_status")
      assert_equal 1, extracted.dig("counts", "success")
      assert_match(/\A[0-9a-f]{64}\z/, extracted.fetch("extractor_sha256"))
      fresh, reason = SpecWorkflowCli.send(:fresh_extractor_evidence?, extracted, source_path: spec)
      assert_equal [true, nil], [fresh, reason]
      missing_framework = extracted.reject { |key, _value| key == "framework" }
      assert_equal [false, "missing_extractor_framework"], SpecWorkflowCli.send(
        :fresh_extractor_evidence?, missing_framework, source_path: spec
      )
      tampered_rspec_trace = Marshal.load(Marshal.dump(extracted))
      tampered_rspec_trace.dig("runtime_probe", "trace_payload")["tampered"] = true
      assert_equal [false, "rspec_runtime_trace_payload_digest_mismatch"], SpecWorkflowCli.send(
        :fresh_extractor_evidence?, tampered_rspec_trace, source_path: spec
      )
      mismatched_rspec_version = Marshal.load(Marshal.dump(extracted))
      mismatched_rspec_version.dig("runtime_probe", "trace_payload", "runtime_environment")["rspec_version"] = "0.0.0"
      trace_payload = mismatched_rspec_version.dig("runtime_probe", "trace_payload")
      mismatched_rspec_version.dig("runtime_probe")["trace_digest"] = Digest::SHA256.hexdigest(JSON.pretty_generate(trace_payload))
      stale, reason = SpecWorkflowCli.send(:fresh_extractor_evidence?, mismatched_rspec_version, source_path: spec)
      assert_equal [false, "rspec_runtime_environment_mismatch"], [stale, reason]
      old_extractor = extracted.reject { |key, _value| key == "extractor_sha256" }
      stale, reason = SpecWorkflowCli.send(:fresh_extractor_evidence?, old_extractor, source_path: spec)
      assert_equal [false, "missing_extractor_digest"], [stale, reason]
      changed_extractor = extracted.merge("extractor_sha256" => "0" * 64)
      stale, reason = SpecWorkflowCli.send(:fresh_extractor_evidence?, changed_extractor, source_path: spec)
      assert_equal [false, "extractor_source_stale"], [stale, reason]

      mismatched_artifact = File.join(dir, "mismatched_expectations.json")
      extracted.fetch("expectations").first["runtime_trace_digest"] = "0" * 64
      File.write(mismatched_artifact, JSON.generate(extracted))
      out, err, status = Open3.capture3("ruby", CLI, "generalize", "--domain", "amount", "--input", mismatched_artifact)
      assert status.success?, err
      mismatch = JSON.parse(out)
      assert_equal "evidence_stale", mismatch.fetch("status")
      assert_equal ["expectation_runtime_evidence_mismatch"], mismatch.fetch("stale_artifacts")

      extracted = JSON.parse(File.read(artifact, encoding: "utf-8"))
      tampered_trace = Marshal.load(Marshal.dump(extracted))
      tampered_trace.dig("runtime_probe", "trace_payload")["tampered"] = true
      tampered_trace_path = File.join(dir, "tampered_trace.json")
      File.write(tampered_trace_path, JSON.generate(tampered_trace))
      out, err, status = Open3.capture3("ruby", CLI, "generalize", "--domain", "amount", "--input", tampered_trace_path)
      assert status.success?, err
      rejected_trace = JSON.parse(out)
      assert_equal "evidence_stale", rejected_trace.fetch("status")
      assert_equal ["rspec_runtime_trace_payload_digest_mismatch"], rejected_trace.fetch("stale_artifacts")

      File.write(spec, File.read(spec).sub("value.positive?", "value.negative?"))
      out, err, status = Open3.capture3("ruby", CLI, "generalize", "--domain", "amount", "--input", artifact)
      assert status.success?, err
      result = JSON.parse(out)
      assert_equal "evidence_stale", result.fetch("status")
      assert_equal ["source_digest_stale"], result.fetch("stale_artifacts")
      assert_empty result.fetch("candidates", [])
    end
  end

  def test_generalize_rejects_stale_extractor_artifact_from_saved_workflow_state
    Dir.mktmpdir("workflow-stale-state") do |dir|
      spec = File.join(dir, "stale_state_policy_spec.rb")
      state = File.join(dir, "state.json")
      File.write(spec, <<~RUBY)
        class StaleStatePolicy
          def self.allowed?(value) = value.positive?
        end
        RSpec.describe StaleStatePolicy do
          it "allows positive values" do
            expect(StaleStatePolicy.allowed?(1)).to eq(true)
          end
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end

      extracted = run_cli.call("extract", "--spec", spec, "--class", "StaleStatePolicy", "--method", "allowed?")
      assert_equal 1, extracted.dig("counts", "success")
      artifact = JSON.parse(File.binread(state)).fetch("stages").fetch("extract").fetch("artifact")
      { "revision_mismatch" => artifact.merge("revision" => "not-a-commit"),
        "count_mismatch" => artifact.merge("counts" => artifact.fetch("counts").merge("success" => 99)) }.each do |code, changed|
        path = File.join(dir, "#{code}.json")
        File.binwrite(path, JSON.generate(changed))
        out, err, status = Open3.capture3("ruby", CLI, "generalize", "--domain", "amount", "--input", path)
        assert status.success?, err
        rejected = JSON.parse(out)
        assert_equal "evidence_stale", rejected.fetch("status")
        assert_equal ["rspec_evidence_document_invalid"], rejected.fetch("stale_artifacts")
        assert_includes rejected.fetch("verification_errors"), code
        assert_equal false, rejected.fetch("normative_approved")
        assert_empty rejected.fetch("candidates", [])
      end
      File.write(spec, File.read(spec).sub("value.positive?", "value.negative?"))

      result = run_cli.call("generalize", "--domain", "amount")
      assert_equal "evidence_stale", result.fetch("status")
      assert_equal ["source_digest_stale"], result.fetch("stale_artifacts")
      assert_empty result.fetch("candidates", [])
    end
  end

  def test_minitest_discount_workflow_uses_only_verified_target_calls
    Dir.mktmpdir do |dir|
      state = File.join(dir, "state.json")
      path = File.join(dir, "pricing_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        class PricingTest < Minitest::Test
          def self.price(p, r) = p * (100 - r) / 100
          def self.other(p, r) = p - p * r / 100
          def test_prices
            assert_equal 900, PricingTest.price(1000, 10), "exact"
            assert_equal 91, PricingTest.other(101, 10)
            assert_equal 91, PricingTest.price(101, 10)
          end
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end
      args = ["extract", "--minitest", path, "--class", "PricingTest", "--method", "price", "--domain", "discount"]
      extracted = run_cli.call(*args)
      assert_equal "minitest", extracted["framework"]
      assert_equal 1, extracted.dig("counts", "failed")
      generated = run_cli.call("generalize")
      assert_equal 1, generated.fetch("training_examples_checked").size
      assert_equal 2, generated.fetch("surviving_candidate_ids").size
      ask = ["ask", "--price", "101", "--rate", "10"]
      assert_equal "underspecified", run_cli.call(*ask)["status"]

      File.write(path, File.read(path).sub("PricingTest.price(1000, 10)", "PricingTest.other(1000, 10)"))
      run_cli.call(*args)
      assert_equal "missing_example", run_cli.call("generalize")["status"]
      assert_equal "unsupported", run_cli.call(*ask)["status"]
    end
  end

  # Execute the same shell fixture under Git Bash on Windows.
  def install_proof_double(path)
    if Gem.win_platform?
      bash = File.join(ENV.fetch("ProgramFiles"), "Git", "bin", "bash.exe")
      File.binwrite("#{path}.bat", %Q(@"#{bash}" "#{path}" %*\r\n))
    else
      FileUtils.chmod(0o755, path)
    end
  end

  def test_app_report_qa_uses_spec_candidates_and_refuses_implementation_claims
    Dir.mktmpdir do |dir|
      report_path = File.join(dir, "recovery.json")
      target = { "class" => "Policy", "method" => "allowed?", "normative_approved" => false }
      rows = [
        { "input" => [0], "output" => false, "polarity" => "to", "evidence_id" => "policy:zero" },
        { "input" => [1], "output" => true, "polarity" => "to", "evidence_id" => "policy:one" }
      ]
      artifact = RailsFormal::PredicateRules.synthesize(rows, "predicate", target)
      assert_equal "candidates_generated", artifact["status"]
      target_row = target.merge(
        "status" => artifact["status"], "domain" => "predicate", "lean_status" => "lean_checked",
        "candidate_set_sha256" => Digest::SHA256.hexdigest(JSON.generate(artifact)),
        "training_examples" => rows, "candidates" => artifact.fetch("candidates"),
        "excluded_training_examples" => [],
        "excluded_training_examples_sha256" => Digest::SHA256.hexdigest(JSON.generate([])),
        "surviving_candidate_ids" => artifact.fetch("surviving_candidate_ids")
      )
      source_digest = "c" * 64
      FileUtils.mkdir_p(File.join(dir, "spec"))
      source_path = File.join(dir, "spec/policy_spec.rb")
      source = "describe Policy do\nend\n"
      # The fixture must contain the exact bytes committed to by source_digest.
      File.binwrite(source_path, source)
      source_digest = Digest::SHA256.hexdigest(source)
      target_row["source_digest"] = source_digest
      # The persisted label is untrusted; asking must re-run Lean from the regenerated artifact.
      target_row["lean_status"] = "forged_checked_label"
      File.write(report_path, JSON.generate(
        "kind" => "ruby_lemma_app_rule_recovery", "root" => "policy_app",
        "status" => "recovered_hypotheses", "normative_approved" => false,
        "tests" => [{ "path" => "spec/policy_spec.rb", "source_digest" => source_digest, "targets" => [target_row] }],
        "cross_file_targets" => [],
        "implementation_source" => "DO_NOT_DISCLOSE_IMPLEMENTATION_7d32"
      ))

      ask = lambda do |question_kind, env = {}|
        out, err, status = Open3.capture3(env, "ruby", CLI, "ask", "--app-report", report_path,
          "--class", "Policy", "--method", "allowed?", "--input", "[1]",
          "--question-kind", question_kind, "--source-root", dir)
        assert status.success?, err
        JSON.parse(out)
      end

      business_answer = ask.call("business_norm")
      assert_equal "underspecified", business_answer["status"], business_answer.inspect
      assert_nil business_answer["answer"]
      assert_equal true, business_answer["hypothetical_output"]
      refute_includes business_answer.to_json, "DO_NOT_DISCLOSE_IMPLEMENTATION_7d32"
      assert_equal "lean_checked", business_answer.dig("proof_reverification", "status")

      fake_bin = File.join(dir, "bin")
      FileUtils.mkdir_p(fake_bin)
      fake_path = "#{fake_bin}#{File::PATH_SEPARATOR}#{ENV.fetch('PATH')}"
      write_fake_command(fake_bin, "lean",
        shell: "#!/bin/sh\ncat >/dev/null\nprintf 'injected Lean failure\\n' >&2\nexit 1\n",
        ruby: "$stdin.read\nwarn 'injected Lean failure'\nexit 1\n")
      failed_proof = ask.call("business_norm", { "PATH" => fake_path })
      assert_equal "proof_search_unknown", failed_proof["status"]
      assert_nil failed_proof["answer"]
      assert_equal "unknown", failed_proof.dig("proof_reverification", "status")

      # Lean may print an axiom report for an early theorem and then fail on a
      # later command. A partial report must never be accepted as complete.
      write_fake_command(fake_bin, "lean",
        shell: <<~SH,
          #!/bin/sh
          cat >/dev/null
          printf "'candidate_0_sound' does not depend on any axioms\\n"
          exit 0
        SH
        ruby: "$stdin.read\nputs \"'candidate_0_sound' does not depend on any axioms\"\n")
      partial_proof = ask.call("business_norm", { "PATH" => fake_path })
      assert_equal "proof_search_unknown", partial_proof["status"]
      assert_equal false, partial_proof.dig("proof_reverification", "reported_theorem_count_matches")

      write_fake_command(fake_bin, "lean",
        shell: <<~SH,
          #!/bin/sh
          source=$(cat)
          theorem=$(printf "%s" "$source" | sed -n 's/^#print axioms //p' | head -n 1)
          printf "'%s' depends on axioms: [sorryAx]\\n" "$theorem"
          exit 0
        SH
        ruby: <<~RUBY)
          source = $stdin.read
          theorem = source.scan(/^#print axioms (.+)$/).flatten.first.to_s.strip
          puts "'\#{theorem}' depends on axioms: [sorryAx]"
        RUBY
      sorry_proof = ask.call("business_norm", { "PATH" => fake_path })
      assert_equal "proof_search_unknown", sorry_proof["status"]
      assert_equal "unknown", sorry_proof.dig("proof_reverification", "status")

      implementation_answer = ask.call("current_implementation")
      assert_equal "unsupported", implementation_answer["status"]
      assert_nil implementation_answer["answer"]
      assert_includes implementation_answer.fetch("out_of_scope"), "unverified_implementation_correspondence_or_non_unique_spec"
    end
  end

  def test_amount_queries_and_distinguishing_input_use_generated_predicates
    Dir.mktmpdir do |dir|
      state = File.join(dir, "state.json")
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end
      run_cli.call("extract", "--domain", "amount")
      generated = run_cli.call("generalize")
      unchecked = run_cli.call("subsumption")
      assert_equal "generated_unchecked", unchecked.fetch("status")
      assert_equal "finite_training_example_consistency_only", unchecked.fetch("assurance_label")
      verified = run_cli.call("subsumption", "--check")
      assert_equal "lean_checked", verified.fetch("status"), verified.fetch("stderr", "")
      assert_equal "finite_training_example_consistency_only", verified.fetch("assurance_label")
      assert_equal verified.fetch("candidate_ids").length * generated.fetch("training_examples_checked").length,
        verified.fetch("checked_assertions")
      witness = run_cli.call("distinguish")
      assert_equal "distinguishing_input_found", witness["status"]
      assert_equal "bounded_candidate_training_neighborhood_search", witness.fetch("search_scope")
      assert_equal false, witness.fetch("search_is_exhaustive")
      assert_equal({ "type" => "int", "min" => -2, "max" => 100_002 },
        witness.fetch("candidate_training_neighborhood"))
      assert_equal(-66, witness.dig("search_domain", "min"))
      assert_equal 100_066, witness.dig("search_domain", "max")
      assert_includes witness.fetch("candidate_critical_points"), 100_000
      assert_equal witness.fetch("search_domain"), witness.dig("pair_results", 0, "search_space", "domain")
      assert_equal witness.dig("pairwise_search", "candidate_pair_count"), witness.fetch("pair_results").length
      assert_operator witness.dig("pairwise_search", "distinguishing_pair_count"), :>=, 1
      input = witness.fetch("distinguishing_input")
      assert_kind_of Integer, input
      assert_includes 0..100_000, input
      refute_equal 0, input % 1000
      answer = run_cli.call("ask", "--input", input.to_s)
      assert_equal "underspecified", answer["status"]
      assert_equal "return_value", answer["observed_target"]
      refute_match(/discount/, answer.to_json)
      agreed = run_cli.call("ask", "--input", "50000")
      assert_equal [true], agreed["candidate_outputs"].map { |row| row["output"] }.uniq
      assert_equal "underspecified", agreed.fetch("status")
      assert_equal "ambiguous", agreed.dig("candidate_ambiguity", "status")
      assert_kind_of Integer, agreed.dig("candidate_ambiguity", "witness_input")
      invalid = run_cli.call("ask", "--input", "false")
      assert_equal "unsupported", invalid["status"]
      assert_empty invalid["candidate_outputs"]

      tampered_state = File.join(dir, "tampered-state.json")
      persisted = JSON.parse(File.read(state))
      persisted.dig("stages", "generalize", "artifact", "candidates", 0)["postcondition_expr"] = "true"
      persisted.dig("stages", "generalize")["artifact_sha256"] = Digest::SHA256.hexdigest(
        JSON.generate(persisted.dig("stages", "generalize", "artifact"))
      )
      File.write(tampered_state, JSON.generate(persisted))
      tampered_out, tampered_err, tampered_status = Open3.capture3(
        "ruby", CLI, "subsumption", "--check", "--state", tampered_state
      )
      assert tampered_status.success?, tampered_err
      tampered = JSON.parse(tampered_out)
      assert_equal "unsupported", tampered.fetch("status")
      assert_equal 0, tampered.fetch("checked_assertions")

      ask_out, ask_err, ask_status = Open3.capture3(
        "ruby", CLI, "ask", "--domain", "amount", "--input", "50000", "--state", tampered_state
      )
      assert ask_status.success?, ask_err
      tampered_answer = JSON.parse(ask_out)
      assert_equal "unsupported", tampered_answer.fetch("status")
      assert_empty Array(tampered_answer["candidate_outputs"])

      distinguish_out, distinguish_err, distinguish_status = Open3.capture3(
        "ruby", CLI, "distinguish", "--domain", "amount", "--state", tampered_state
      )
      assert distinguish_status.success?, distinguish_err
      assert_equal "no_candidates_to_distinguish", JSON.parse(distinguish_out).fetch("status")
    end
  end

  def test_constant_integer_collection_include_flows_through_generalize_subsumption_and_source_binding
    Dir.mktmpdir("workflow-integer-collection") do |dir|
      state = File.join(dir, "state.json")
      spec = File.join(dir, "codes_spec.rb")
      File.write(spec, <<~RUBY)
        class WorkflowCodes
          def self.codes(key) = [2, 4]
        end
        RSpec.describe WorkflowCodes do
          it("includes the first member") { expect(WorkflowCodes.codes("alpha")).to include(2) }
          it("excludes an absent member") { expect(WorkflowCodes.codes("beta")).not_to include(9) }
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end

      extracted = run_cli.call("extract", "--spec", spec, "--class", "WorkflowCodes", "--method", "codes")
      assert_equal 2, extracted.dig("counts", "success")
      generated = run_cli.call("generalize", "--holdout-ratio", "0.5")
      assert_equal "candidates_generated", generated["status"], generated.inspect
      assert_equal "include", generated.fetch("domain")
      assert_equal "candidates_generated", generated.fetch("status"), generated.inspect
      assert_equal "integer_collection_return", generated.fetch("candidate_family")
      assert_equal [[2, 4]], generated.fetch("candidates").first.fetch("outputs")
      assert_equal "matched_on_holdout", generated.dig("holdout_evaluation", "status")

      proof = run_cli.call("subsumption", "--check")
      assert_equal "lean_checked", proof.fetch("status"), proof.inspect
      assert_equal 2, proof.fetch("checked_assertions")

      tampered_path = File.join(dir, "tampered.json")
      tampered = JSON.parse(File.read(state))
      stage = tampered.dig("stages", "generalize")
      stage.fetch("artifact").fetch("training_examples_checked").first["members"] = [99]
      stage["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(stage.fetch("artifact")))
      File.write(tampered_path, JSON.generate(tampered))
      out, err, status = Open3.capture3("ruby", CLI, "subsumption", "--check", "--state", tampered_path)
      assert status.success?, err
      rejected = JSON.parse(out)
      refute_equal "lean_checked", rejected.fetch("status")
      assert_equal 0, rejected.fetch("checked_assertions")
    end
  end

  def test_minitest_include_expectations_flow_through_collection_candidate_and_lean
    Dir.mktmpdir("workflow-minitest-collection") do |dir|
      state = File.join(dir, "state.json")
      spec = File.join(dir, "codes_test.rb")
      File.write(spec, <<~RUBY)
        require "minitest/autorun"
        class WorkflowMinitestCodes < Minitest::Test
          def self.codes(key) = [2, 4]
          def test_present_member = assert_includes WorkflowMinitestCodes.codes("alpha"), 2
          def test_absent_member = refute_includes WorkflowMinitestCodes.codes("beta"), 9
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end

      extracted = run_cli.call("extract", "--minitest", spec, "--class", "WorkflowMinitestCodes", "--method", "codes")
      assert_equal 2, extracted.dig("counts", "success")
      generated = run_cli.call("generalize", "--holdout-ratio", "0.5")
      assert_equal "candidates_generated", generated["status"], generated.inspect
      assert_equal "include", generated.fetch("domain")
      assert_equal "integer_collection_return", generated.fetch("candidate_family")
      assert_equal "matched_on_holdout", generated.dig("holdout_evaluation", "status")

      proof = run_cli.call("subsumption", "--check")
      assert_equal "lean_checked", proof.fetch("status"), proof.inspect
      assert_equal 2, proof.fetch("checked_assertions")
    end
  end

  def test_integer_singleton_collection_function_flows_through_source_bound_workflow
    Dir.mktmpdir("workflow-integer-singleton-collection") do |dir|
      state = File.join(dir, "state.json")
      spec = File.join(dir, "codes_spec.rb")
      File.write(spec, <<~RUBY)
        class WorkflowIntegerCodes
          def self.codes(key) = [key]
        end
        RSpec.describe WorkflowIntegerCodes do
          it("contains the argument") { expect(WorkflowIntegerCodes.codes(2)).to include(2) }
          it("does not contain another value") { expect(WorkflowIntegerCodes.codes(9)).not_to include(2) }
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end

      extracted = run_cli.call("extract", "--spec", spec, "--class", "WorkflowIntegerCodes", "--method", "codes")
      assert_equal 2, extracted.dig("counts", "success")
      generated = run_cli.call("generalize", "--holdout-ratio", "0.5")
      assert_equal "candidates_generated", generated.fetch("status"), generated.inspect
      assert_equal "singleton_input", generated.fetch("scope")
      assert_equal ["integer_collection_singleton_input"], generated.fetch("candidates").map { |candidate| candidate.fetch("candidate_kind") }
      assert_equal 1, generated.fetch("holdout_rejected_candidate_ids").length
      assert_equal "holdout_discriminated_candidates", generated.dig("holdout_evaluation", "status")

      proof = run_cli.call("subsumption", "--check")
      assert_equal "lean_checked", proof.fetch("status"), proof.inspect
      assert_equal 2, proof.fetch("checked_assertions")
    end
  end

  def test_integer_range_collection_function_flows_through_source_bound_workflow
    Dir.mktmpdir("workflow-integer-range-collection") do |dir|
      state = File.join(dir, "state.json")
      spec = File.join(dir, "codes_spec.rb")
      File.write(spec, <<~RUBY)
        class WorkflowIntegerRangeCodes
          def self.codes(key) = key.negative? ? [] : (0..key).to_a
        end
        RSpec.describe WorkflowIntegerRangeCodes do
          it("includes its upper bound") { expect(WorkflowIntegerRangeCodes.codes(2)).to include(2) }
          it("excludes values above its upper bound") { expect(WorkflowIntegerRangeCodes.codes(4)).not_to include(8, 9) }
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end

      extracted = run_cli.call("extract", "--spec", spec, "--class", "WorkflowIntegerRangeCodes", "--method", "codes")
      assert_equal 2, extracted.dig("counts", "success")
      generated = run_cli.call("generalize", "--holdout-ratio", "0.5")
      assert_equal "candidates_generated", generated.fetch("status"), generated.inspect
      assert_equal "range_from_zero", generated.fetch("scope")
      assert_equal ["integer_collection_range_from_zero"], generated.fetch("candidates").map { |candidate| candidate.fetch("candidate_kind") }
      assert_equal 1, generated.fetch("holdout_rejected_candidate_ids").length
      assert_equal "holdout_discriminated_candidates", generated.dig("holdout_evaluation", "status")

      proof = run_cli.call("subsumption", "--check")
      assert_equal "lean_checked", proof.fetch("status"), proof.inspect
      assert_equal 2, proof.fetch("checked_assertions")
    end
  end

  def test_integer_step_range_collection_function_flows_through_source_bound_workflow
    Dir.mktmpdir("workflow-integer-step-range-collection") do |dir|
      state = File.join(dir, "state.json")
      spec = File.join(dir, "codes_spec.rb")
      File.write(spec, <<~RUBY)
        class WorkflowIntegerStepRangeCodes
          def self.codes(key) = key.negative? ? [] : (0..key).step(2).to_a
        end
        RSpec.describe WorkflowIntegerStepRangeCodes do
          it("includes the last even code") { expect(WorkflowIntegerStepRangeCodes.codes(5)).to include(4) }
          it("excludes values above the input") { expect(WorkflowIntegerStepRangeCodes.codes(8)).not_to include(9, 10) }
          it("is empty below zero") { expect(WorkflowIntegerStepRangeCodes.codes(-1)).not_to include(0) }
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end

      extracted = run_cli.call("extract", "--spec", spec, "--class", "WorkflowIntegerStepRangeCodes", "--method", "codes")
      assert_equal 3, extracted.dig("counts", "success")
      generated = run_cli.call("generalize", "--holdout-ratio", "0.34")
      assert_equal "candidates_generated", generated.fetch("status"), generated.inspect
      assert_equal "integer_collection_range_by_step", generated.dig("candidates", 0, "candidate_kind")
      assert_equal 2, generated.dig("candidates", 0, "step")
      assert_equal "matched_on_holdout", generated.dig("holdout_evaluation", "status")

      proof = run_cli.call("subsumption", "--check")
      assert_equal "lean_checked", proof.fetch("status"), proof.inspect
      assert_operator proof.fetch("checked_assertions"), :>=, 2
    end
  end

  def test_single_step_range_observation_is_disambiguated_by_source_bound_holdout
    Dir.mktmpdir("workflow-integer-step-range-single-observation") do |dir|
      state = File.join(dir, "state.json")
      spec = File.join(dir, "codes_spec.rb")
      File.write(spec, <<~RUBY)
        class WorkflowSingleStepRangeCodes
          def self.codes(key) = key.negative? ? [] : (0..key).step(2).to_a
        end
        RSpec.describe WorkflowSingleStepRangeCodes do
          it("includes the last even code") { expect(WorkflowSingleStepRangeCodes.codes(5)).to include(4) }
          it("includes the later even code") { expect(WorkflowSingleStepRangeCodes.codes(7)).to include(6) }
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end

      extracted = run_cli.call("extract", "--spec", spec, "--class", "WorkflowSingleStepRangeCodes", "--method", "codes")
      assert_equal 2, extracted.dig("counts", "success")
      generated = run_cli.call("generalize", "--holdout-ratio", "0.5")
      assert_equal "candidates_generated", generated.fetch("status"), generated.inspect
      assert_equal ["integer_collection_range_by_step"], generated.fetch("candidates").map { |candidate| candidate.fetch("candidate_kind") }
      assert_equal "holdout_discriminated_candidates", generated.dig("holdout_evaluation", "status")
      assert_equal 1, generated.fetch("holdout_rejected_candidate_ids").length

      proof = run_cli.call("subsumption", "--check")
      assert_equal "lean_checked", proof.fetch("status"), proof.inspect
      assert_equal 2, proof.fetch("checked_assertions")
    end
  end

  def test_integer_affine_tuple_collection_function_flows_through_source_bound_workflow
    Dir.mktmpdir("workflow-integer-affine-tuple-collection") do |dir|
      state = File.join(dir, "state.json")
      spec = File.join(dir, "codes_spec.rb")
      File.write(spec, <<~RUBY)
        class WorkflowIntegerAffineCodes
          def self.codes(key) = [key, (2 * key) + 1]
        end
        RSpec.describe WorkflowIntegerAffineCodes do
          it("contains both mapped codes") { expect(WorkflowIntegerAffineCodes.codes(1)).to include(1, 3) }
          it("excludes nearby values") { expect(WorkflowIntegerAffineCodes.codes(3)).not_to include(4, 8) }
          it("contains later mapped codes") { expect(WorkflowIntegerAffineCodes.codes(5)).to include(5, 11) }
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end

      extracted = run_cli.call("extract", "--spec", spec, "--class", "WorkflowIntegerAffineCodes", "--method", "codes")
      assert_equal 3, extracted.dig("counts", "success")
      generated = run_cli.call("generalize", "--holdout-ratio", "0.34")
      assert_equal "candidates_generated", generated.fetch("status"), generated.inspect
      assert_equal "integer_collection_affine_map", generated.dig("candidates", 0, "candidate_kind")
      assert_equal [[1, 0], [2, 1]], generated.dig("candidates", 0, "affine_offsets")
      assert_equal "matched_on_holdout", generated.dig("holdout_evaluation", "status")
      rebound = SpecWorkflowCli.inferred_artifact(JSON.parse(File.read(state)))
      assert_equal "integer_collection_return", rebound && rebound["candidate_family"], "affine collection artifact failed source-bound revalidation"

      proof = run_cli.call("subsumption", "--check")
      assert_equal "lean_checked", proof.fetch("status"), proof.inspect
      assert_equal 4, proof.fetch("checked_assertions")
    end
  end

  def test_singleton_affine_array_flows_through_source_bound_workflow
    Dir.mktmpdir("workflow-singleton-affine-array") do |dir|
      state = File.join(dir, "state.json")
      spec = File.join(dir, "code_spec.rb")
      File.write(spec, <<~RUBY)
        class WorkflowSingletonAffineCode
          def self.code(key) = [2 * key + 1]
        end
        RSpec.describe WorkflowSingletonAffineCode do
          it("contains the first mapped code") { expect(WorkflowSingletonAffineCode.code(1)).to include(3) }
          it("contains the second mapped code") { expect(WorkflowSingletonAffineCode.code(3)).to include(7) }
          it("contains the held out mapped code") { expect(WorkflowSingletonAffineCode.code(5)).to include(11) }
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end

      extracted = run_cli.call("extract", "--spec", spec, "--class", "WorkflowSingletonAffineCode", "--method", "code")
      assert_equal 3, extracted.dig("counts", "success")
      generated = run_cli.call("generalize", "--holdout-ratio", "0.34")
      assert_equal "candidates_generated", generated.fetch("status"), generated.inspect
      assert_equal "integer_collection_affine_map", generated.dig("candidates", 0, "candidate_kind")
      assert_equal [[2, 1]], generated.dig("candidates", 0, "affine_offsets")
      assert_equal "matched_on_holdout", generated.dig("holdout_evaluation", "status"), generated.inspect

      proof = run_cli.call("subsumption", "--check")
      assert_equal "lean_checked", proof.fetch("status"), proof.inspect
      assert_equal 4, proof.fetch("checked_assertions")
    end
  end

  def test_generalize_reserves_complete_example_groups_for_holdout_evaluation
    Dir.mktmpdir("workflow-holdout") do |dir|
      spec = File.join(dir, "holdout_policy_spec.rb")
      state = File.join(dir, "state.json")
      File.write(spec, <<~RUBY)
        class HoldoutPolicy
          def self.allowed?(value) = value >= 10
        end
        RSpec.describe HoldoutPolicy do
          it("allows ten") { expect(HoldoutPolicy.allowed?(10)).to eq(true) }
          it("allows twenty") { expect(HoldoutPolicy.allowed?(20)).to eq(true) }
          it("rejects seven") { expect(HoldoutPolicy.allowed?(7)).to eq(false) }
          it("rejects three") { expect(HoldoutPolicy.allowed?(3)).to eq(false) }
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end

      extracted = run_cli.call("extract", "--spec", spec, "--class", "HoldoutPolicy", "--method", "allowed?")
      assert_equal 4, extracted.dig("counts", "success")
      generated = run_cli.call("generalize", "--domain", "amount", "--holdout-ratio", "0.25")

      assert_equal "candidates_generated", generated.fetch("status")
      evaluation = generated.fetch("holdout_evaluation")
      assert_equal "finite_holdout_examples_only", evaluation.fetch("scope")
      refute_equal "unknown", evaluation.fetch("status")
      partition = generated.fetch("holdout_partition")
      train_groups = partition.fetch("train_example_ids")
      heldout_groups = partition.fetch("eval_example_ids")
      refute_empty heldout_groups
      assert_equal 3, train_groups.length
      assert_empty train_groups & heldout_groups
      assert_equal train_groups.length + heldout_groups.length, extracted.fetch("expectations").map { |row| row.fetch("example_id") }.uniq.length
      refute generated.fetch("candidates").any? { |candidate| candidate["normative_approved"] }
    end
  end

  def test_generalize_refuses_holdout_when_only_one_example_group_exists
    Dir.mktmpdir("workflow-single-group-holdout") do |dir|
      spec = File.join(dir, "single_group_policy_spec.rb")
      state = File.join(dir, "state.json")
      File.write(spec, <<~RUBY)
        class SingleGroupPolicy
          def self.allowed?(value) = value >= 10
        end
        RSpec.describe SingleGroupPolicy do
          it("allows ten") { expect(SingleGroupPolicy.allowed?(10)).to eq(true) }
        end
      RUBY
      extract_out, extract_err, extract_status = Open3.capture3(
        "ruby", CLI, "extract", "--spec", spec, "--class", "SingleGroupPolicy", "--method", "allowed?",
        "--state", state
      )
      assert extract_status.success?, extract_err
      assert_equal 1, JSON.parse(extract_out).dig("counts", "success")

      out, err, status = Open3.capture3(
        "ruby", CLI, "generalize", "--domain", "amount", "--holdout-ratio", "0.25", "--state", state
      )
      assert status.success?, err
      result = JSON.parse(out)
      assert_equal "unknown", result.fetch("status")
      assert_equal "independent_holdout_requires_multiple_example_groups", result.fetch("reason")
      refute result.fetch("normative_approved")
      saved_state = JSON.parse(File.read(state, encoding: "utf-8"))
      refute saved_state.dig("stages", "generalize")
    end
  end

  def test_generalize_evaluates_string_prefix_candidates_on_runtime_holdout
    Dir.mktmpdir("workflow-prefix-holdout") do |dir|
      spec = File.join(dir, "prefix_policy_spec.rb")
      state = File.join(dir, "state.json")
      File.write(spec, <<~RUBY)
        class HoldoutPrefix
          def self.label(value) = "alpha-\#{value}"
        end
        RSpec.describe HoldoutPrefix do
          it("one") { expect(HoldoutPrefix.label(1)).to start_with("a") }
          it("two") { expect(HoldoutPrefix.label(2)).to start_with("a") }
          it("three") { expect(HoldoutPrefix.label(3)).to start_with("a") }
          it("four") { expect(HoldoutPrefix.label(4)).to start_with("a") }
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end

      extracted = run_cli.call("extract", "--spec", spec, "--class", "HoldoutPrefix", "--method", "label")
      assert_equal 4, extracted.dig("counts", "success")
      generated = run_cli.call("generalize", "--domain", "prefix", "--holdout-ratio", "0.25")

      assert_equal "prefix", generated.fetch("domain")
      assert_equal "holdout_inconclusive", generated.fetch("status")
      assert_equal "finite_holdout_examples_only", generated.dig("holdout_evaluation", "scope")
      assert_equal "unknown", generated.dig("holdout_evaluation", "status")
      candidate_statuses = generated.dig("holdout_evaluation", "candidate_results").map { |row| row.fetch("status") }.sort
      assert_equal %w[matched_on_holdout unknown], candidate_statuses
      constant_id = generated.fetch("candidates").find { |candidate| candidate["output_mode"] == "constant_output" }.fetch("candidate_id")
      assert_equal "matched_on_holdout", generated.dig("holdout_evaluation", "candidate_results").find { |row| row["candidate_id"] == constant_id }.fetch("status")
      assert generated.fetch("candidates").all? { |candidate| candidate["normative_approved"] == false }

      tampered_state = File.join(dir, "forged-holdout-state.json")
      tampered = JSON.parse(File.read(state))
      heldout_artifact = tampered.dig("stages", "generalize", "artifact")
      heldout_artifact["status"] = "candidates_generated"
      heldout_artifact["holdout_inconclusive_candidate_ids"] = []
      heldout_artifact["holdout_evaluation"]["status"] = "matched_on_holdout"
      heldout_artifact["holdout_evaluation"]["candidate_results"].each do |candidate_result|
        candidate_result["status"] = "matched_on_holdout"
      end
      tampered.dig("stages", "generalize")["status"] = "candidates_generated"
      tampered.dig("stages", "generalize")["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(heldout_artifact))
      File.write(tampered_state, JSON.generate(tampered))
      out, err, status = Open3.capture3("ruby", CLI, "ask", "--input", "[99]", "--question-kind", "business_norm",
                                        "--state", tampered_state)
      assert status.success?, err
      forged_holdout_answer = JSON.parse(out)
      refute_equal "answerable_from_spec", forged_holdout_answer.fetch("status")
      assert_nil forged_holdout_answer["answer"]

      tampered_extract_state = File.join(dir, "forged-extraction-state.json")
      tampered_extract = JSON.parse(File.read(state))
      extract_stage = tampered_extract.dig("stages", "extract")
      extract_stage.dig("artifact", "expectations", 0)["expected_value"] = "forged-needle"
      extract_stage["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(extract_stage.fetch("artifact")))
      File.write(tampered_extract_state, JSON.generate(tampered_extract))
      out, err, status = Open3.capture3("ruby", CLI, "ask", "--input", "[1]", "--question-kind", "point_observation",
                                        "--state", tampered_extract_state)
      assert status.success?, err
      forged_extract_answer = JSON.parse(out)
      refute_equal "observed_for_this_input_only", forged_extract_answer.fetch("status")
      assert_nil forged_extract_answer["answer"]

      verified = run_cli.call("subsumption", "--check")
      assert_equal "lean_checked", verified.fetch("status"), verified.inspect
      assert_equal verified.dig("lean", "audit", "theorem_count"),
                   verified.dig("lean", "audit", "reported_theorem_count")

      fake_bin = File.join(dir, "fake-bin")
      FileUtils.mkdir_p(fake_bin)
      fake_path = "#{fake_bin}#{File::PATH_SEPARATOR}#{ENV.fetch('PATH')}"
      write_fake_command(fake_bin, "lake",
        shell: <<~SH,
          #!/bin/sh
          cat >/dev/null
          printf "'accepts_output_row_0' does not depend on any axioms\\n"
          exit 0
        SH
        ruby: "$stdin.read\nputs \"'accepts_output_row_0' does not depend on any axioms\"\n")
      out, err, status = Open3.capture3({ "PATH" => fake_path },
        "ruby", CLI, "subsumption", "--check", "--state", state)
      assert status.success?, err
      incomplete_proof = JSON.parse(out)
      assert_equal "lean_check_failed", incomplete_proof.fetch("status")
      assert_operator incomplete_proof.dig("lean", "audit", "theorem_count"), :>,
                      incomplete_proof.dig("lean", "audit", "reported_theorem_count")

      write_fake_command(fake_bin, "lake",
        shell: <<~SH,
          #!/bin/sh
          source=$(cat)
          printf "%s\\n" "$source" | sed -n 's/^#print axioms //p' | while IFS= read -r theorem; do
            printf "'%s' depends on axioms: [sorryAx]\\n" "$theorem"
          done
          exit 0
        SH
        ruby: <<~RUBY)
          source = $stdin.read
          source.scan(/^#print axioms (.+)$/).flatten.each do |theorem|
            puts "'\#{theorem.strip}' depends on axioms: [sorryAx]"
          end
        RUBY
      out, err, status = Open3.capture3({ "PATH" => fake_path },
        "ruby", CLI, "subsumption", "--check", "--state", state)
      assert status.success?, err
      forbidden_proof = JSON.parse(out)
      assert_equal "lean_check_failed", forbidden_proof.fetch("status")
      assert_includes forbidden_proof.dig("lean", "audit", "forbidden_axioms"), "sorryAx"

      business_norm = run_cli.call("ask", "--input", "[99]", "--question-kind", "business_norm")
      assert_equal "proof_search_unknown", business_norm.fetch("status")
      assert_nil business_norm["answer"]
      current_implementation = run_cli.call("ask", "--input", "[99]", "--question-kind", "current_implementation")
      assert_equal "proof_search_unknown", current_implementation.fetch("status")
      assert_nil current_implementation["answer"]
      observation = run_cli.call("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal "observed_for_this_input_only", observation.fetch("status"), observation.inspect
      assert_equal "alpha-1", observation.fetch("answer")

      tampered = JSON.parse(File.read(state))
      stage = tampered.dig("stages", "generalize")
      artifact = stage.fetch("artifact")
      artifact.fetch("candidates").first.fetch("outputs")[0] = "forged-output"
      stage["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(artifact))
      File.write(state, JSON.generate(tampered))
      forged = run_cli.call("ask", "--input", "[1]", "--question-kind", "point_observation")
      refute_equal "observed_for_this_input_only", forged.fetch("status"), forged.inspect
      assert_nil forged["answer"]
    end
  end

  def test_non_string_candidate_query_rejects_rewritten_rspec_static_evidence
    Dir.mktmpdir("workflow-generic-evidence-reverify") do |dir|
      spec = File.join(dir, "rule_spec.rb")
      state = File.join(dir, "state.json")
      File.write(spec, <<~RUBY)
        class EvidenceBoundRule
          def self.value(input) = "present-\#{input}"
        end
        RSpec.describe EvidenceBoundRule do
          it("returns a non-nil value") { expect(EvidenceBoundRule.value(1)).not_to be_nil }
          it("returns another non-nil value") { expect(EvidenceBoundRule.value(2)).not_to be_nil }
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end

      extracted = run_cli.call("extract", "--spec", spec, "--class", "EvidenceBoundRule", "--method", "value")
      assert_equal 2, extracted.dig("counts", "success")
      generated = run_cli.call("generalize", "--domain", "non_nil")
      assert_equal "candidates_generated", generated.fetch("status"), generated.inspect
      valid = run_cli.call("ask", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal "observed_for_this_input_only", valid.fetch("status")
      assert_equal "present-1", valid.fetch("answer")

      tampered_state = File.join(dir, "tampered.json")
      tampered = JSON.parse(File.read(state))
      extract_stage = tampered.dig("stages", "extract")
      extract_stage.dig("artifact", "expectations", 0, "matcher")["name"] = "eq"
      extract_stage["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(extract_stage.fetch("artifact")))
      File.write(tampered_state, JSON.generate(tampered))
      out, err, status = Open3.capture3("ruby", CLI, "ask", "--input", "[1]", "--question-kind", "point_observation",
                                        "--state", tampered_state)
      assert status.success?, err
      response = JSON.parse(out)
      refute_equal "observed_for_this_input_only", response.fetch("status")
      assert_nil response["answer"]

      forged_row_state = File.join(dir, "forged-training-row.json")
      forged_rows = JSON.parse(File.read(state))
      generalize_stage = forged_rows.dig("stages", "generalize")
      generalize_artifact = generalize_stage.fetch("artifact")
      generalize_artifact.fetch("training_examples_checked").first["input"] = [999]
      regenerated = RailsFormal::NonNilRules.synthesize(
        generalize_artifact.fetch("training_examples_checked"), "non_nil", generalize_artifact.fetch("target")
      )
      regenerated["domain"] = "non_nil"
      generalize_stage["artifact"] = regenerated
      generalize_stage["status"] = regenerated.fetch("status")
      generalize_stage["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(regenerated))
      forged_rows["active_candidate_ids"] = regenerated.fetch("surviving_candidate_ids")
      File.write(forged_row_state, JSON.generate(forged_rows))
      out, err, status = Open3.capture3("ruby", CLI, "ask", "--input", "[999]", "--question-kind", "point_observation",
                                        "--state", forged_row_state)
      assert status.success?, err
      forged_row_answer = JSON.parse(out)
      refute_equal "observed_for_this_input_only", forged_row_answer.fetch("status")
      assert_nil forged_row_answer["answer"]

      forged_observation_state = File.join(dir, "forged-training-observation.json")
      forged_observation = JSON.parse(File.read(state))
      observation_stage = forged_observation.dig("stages", "generalize")
      observation_artifact = observation_stage.fetch("artifact")
      observation_artifact.fetch("training_examples_checked").first["observed"] = "forged-observation"
      observation_artifact.fetch("training_examples_checked").first["observed_values"] = ["forged-observation"]
      regenerated = RailsFormal::NonNilRules.synthesize(
        observation_artifact.fetch("training_examples_checked"), "non_nil", observation_artifact.fetch("target")
      )
      regenerated["domain"] = "non_nil"
      observation_stage["artifact"] = regenerated
      observation_stage["status"] = regenerated.fetch("status")
      observation_stage["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(regenerated))
      forged_observation["active_candidate_ids"] = regenerated.fetch("surviving_candidate_ids")
      File.write(forged_observation_state, JSON.generate(forged_observation))
      out, err, status = Open3.capture3("ruby", CLI, "ask", "--input", "[1]", "--question-kind", "point_observation",
                                        "--state", forged_observation_state)
      assert status.success?, err
      forged_observed_answer = JSON.parse(out)
      refute_equal "observed_for_this_input_only", forged_observed_answer.fetch("status")
      assert_nil forged_observed_answer["answer"]

      forged_derived_state = File.join(dir, "forged-training-derived-fields.json")
      forged_derived = JSON.parse(File.read(state))
      derived_stage = forged_derived.dig("stages", "generalize")
      derived_artifact = derived_stage.fetch("artifact")
      derived_artifact.fetch("training_examples_checked").first["output"] = false
      regenerated = RailsFormal::NonNilRules.synthesize(
        derived_artifact.fetch("training_examples_checked"), "non_nil", derived_artifact.fetch("target")
      )
      regenerated["domain"] = "non_nil"
      derived_stage["artifact"] = regenerated
      derived_stage["status"] = regenerated.fetch("status")
      derived_stage["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(regenerated))
      forged_derived["active_candidate_ids"] = regenerated.fetch("surviving_candidate_ids")
      File.write(forged_derived_state, JSON.generate(forged_derived))
      out, err, status = Open3.capture3("ruby", CLI, "ask", "--input", "[1]", "--question-kind", "point_observation",
                                        "--state", forged_derived_state)
      assert status.success?, err
      forged_derived_answer = JSON.parse(out)
      refute_equal "observed_for_this_input_only", forged_derived_answer.fetch("status")
      assert_nil forged_derived_answer["answer"]
    end
  end

  def test_truthy_and_falsey_candidate_rows_reject_forged_derived_fields
    scenarios = [
      ["truthy", "TruthyEvidenceRule", 'def self.value(input) = "yes-#{input}"', "be_truthy", "output", false],
      ["falsey", "FalseyEvidenceRule", 'def self.value(input) = (input == 1 ? nil : false)', "be_falsey", "output", "forged"]
    ]

    scenarios.each do |domain, klass, method_body, matcher, field, forged_value|
      Dir.mktmpdir("workflow-#{domain}-row-binding") do |dir|
        spec = File.join(dir, "#{domain}_spec.rb")
        state = File.join(dir, "state.json")
        File.write(spec, <<~RUBY)
          class #{klass}
            #{method_body}
          end
          RSpec.describe #{klass} do
            it("checks input one") { expect(#{klass}.value(1)).to #{matcher} }
            it("checks input two") { expect(#{klass}.value(2)).to #{matcher} }
          end
        RUBY
        run_cli = lambda do |*args|
          out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
          assert status.success?, err
          JSON.parse(out)
        end
        extracted = run_cli.call("extract", "--spec", spec, "--class", klass, "--method", "value")
        assert_equal 2, extracted.dig("counts", "success"), domain
        generated = run_cli.call("generalize", "--domain", domain)
        assert_equal "candidates_generated", generated.fetch("status"), domain
        valid = run_cli.call("ask", "--input", "[1]", "--question-kind", "point_observation")
        assert_equal "observed_for_this_input_only", valid.fetch("status"), domain

        tampered_state = File.join(dir, "tampered.json")
        tampered = JSON.parse(File.read(state))
        stage = tampered.dig("stages", "generalize")
        artifact = stage.fetch("artifact")
        artifact.fetch("training_examples_checked").first[field] = forged_value
        family = domain == "truthy" ? RailsFormal::TruthyRules : RailsFormal::FalseyRules
        regenerated = family.synthesize(artifact.fetch("training_examples_checked"), domain, artifact.fetch("target"))
        regenerated["domain"] = domain
        stage["artifact"] = regenerated
        stage["status"] = regenerated.fetch("status")
        stage["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(regenerated))
        tampered["active_candidate_ids"] = regenerated.fetch("surviving_candidate_ids")
        File.write(tampered_state, JSON.generate(tampered))
        out, err, status = Open3.capture3("ruby", CLI, "ask", "--input", "[1]", "--question-kind", "point_observation",
                                          "--state", tampered_state)
        assert status.success?, err
        response = JSON.parse(out)
        refute_equal "observed_for_this_input_only", response.fetch("status"), domain
        assert_nil response["answer"], domain
      end
    end
  end

  def test_empty_frozen_and_exist_candidate_rows_reject_forged_derived_fields
    scenarios = [
      ["empty", "EmptyEvidenceRule", 'def self.value(input) = (input == 1 ? "" : [])', "be_empty", "empty"],
      ["frozen", "FrozenEvidenceRule", 'def self.value(_input) = "ready".freeze', "be_frozen", "frozen"],
      ["exist", "ExistEvidenceRule", 'def self.value(_input) = Pathname.new("/tmp")', "exist", "exist"]
    ]

    scenarios.each do |domain, klass, method_body, matcher, family_name|
      Dir.mktmpdir("workflow-#{domain}-row-binding") do |dir|
        spec = File.join(dir, "#{domain}_spec.rb")
        state = File.join(dir, "state.json")
        File.write(spec, <<~RUBY)
          class #{klass}
            #{method_body}
          end
          RSpec.describe #{klass} do
            it("checks input one") { expect(#{klass}.value(1)).to #{matcher} }
            it("checks input two") { expect(#{klass}.value(2)).to #{matcher} }
          end
        RUBY
        run_cli = lambda do |*args|
          out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
          assert status.success?, "#{domain}: #{err}"
          JSON.parse(out)
        end
        extracted = run_cli.call("extract", "--spec", spec, "--class", klass, "--method", "value")
        assert_equal 2, extracted.dig("counts", "success"), domain
        generated = run_cli.call("generalize", "--domain", domain)
        assert_equal "candidates_generated", generated.fetch("status"), domain
        valid = run_cli.call("ask", "--input", "[1]", "--question-kind", "point_observation")
        assert_equal "observed_for_this_input_only", valid.fetch("status"), domain

        tampered_state = File.join(dir, "tampered.json")
        tampered = JSON.parse(File.read(state))
        stage = tampered.dig("stages", "generalize")
        artifact = stage.fetch("artifact")
        artifact.fetch("training_examples_checked").first["output"] = "forged-output"
        family = {
          "empty" => RailsFormal::EmptyRules,
          "frozen" => RailsFormal::FrozenRules,
          "exist" => RailsFormal::ExistRules
        }.fetch(family_name)
        regenerated = family.synthesize(artifact.fetch("training_examples_checked"), domain, artifact.fetch("target"))
        regenerated["domain"] = domain
        stage["artifact"] = regenerated
        stage["status"] = regenerated.fetch("status")
        stage["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(regenerated))
        tampered["active_candidate_ids"] = regenerated.fetch("surviving_candidate_ids")
        File.write(tampered_state, JSON.generate(tampered))
        out, err, status = Open3.capture3("ruby", CLI, "ask", "--input", "[1]", "--question-kind", "point_observation",
                                          "--state", tampered_state)
        assert status.success?, "#{domain}: #{err}"
        response = JSON.parse(out)
        refute_equal "observed_for_this_input_only", response.fetch("status"), domain
        assert_nil response["answer"], domain
      end
    end
  end

  def test_type_nil_and_falsey_candidate_rows_reject_forged_derived_fields
    scenarios = [
      ["instance_of", "InstanceEvidenceRule", 'def self.value(_input) = 2', 'be_instance_of(Integer)', "instance_of"],
      ["kind_of", "KindEvidenceRule", 'def self.value(_input) = 2', 'be_kind_of(Numeric)', "kind_of"],
      ["respond_to", "RespondEvidenceRule", 'def self.value(_input) = "ready"', 'respond_to(:upcase)', "respond_to"],
      ["nil", "NilEvidenceRule", 'def self.value(_input) = nil', 'be_nil', "nil"],
      ["falsey", "FalseyEvidenceRule", 'def self.value(_input) = false', 'be_falsey', "falsey"]
    ]

    scenarios.each do |domain, klass, method_body, matcher, family_name|
      Dir.mktmpdir("workflow-#{domain}-row-binding") do |dir|
        spec = File.join(dir, "#{domain}_spec.rb")
        state = File.join(dir, "state.json")
        File.write(spec, <<~RUBY)
          class #{klass}
            #{method_body}
          end
          RSpec.describe #{klass} do
            it("checks input one") { expect(#{klass}.value(1)).to #{matcher} }
            it("checks input two") { expect(#{klass}.value(2)).to #{matcher} }
          end
        RUBY
        run_cli = lambda do |*args|
          out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
          assert status.success?, "#{domain}: #{err}"
          JSON.parse(out)
        end
        extracted = run_cli.call("extract", "--spec", spec, "--class", klass, "--method", "value")
        assert_equal 2, extracted.dig("counts", "success"), domain
        generated = run_cli.call("generalize", "--domain", domain)
        assert_equal "candidates_generated", generated.fetch("status"), domain

        tampered_state = File.join(dir, "tampered.json")
        tampered = JSON.parse(File.read(state))
        stage = tampered.dig("stages", "generalize")
        artifact = stage.fetch("artifact")
        artifact.fetch("training_examples_checked").first["output"] = "forged-output"
        family = {
          "instance_of" => RailsFormal::InstanceOfRules,
          "kind_of" => RailsFormal::KindOfRules,
          "respond_to" => RailsFormal::RespondToRules,
          "nil" => RailsFormal::NilRules,
          "falsey" => RailsFormal::FalseyRules
        }.fetch(family_name)
        regenerated = family.synthesize(artifact.fetch("training_examples_checked"), domain, artifact.fetch("target"))
        regenerated["domain"] = domain
        stage["artifact"] = regenerated
        stage["status"] = regenerated.fetch("status")
        stage["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(regenerated))
        tampered["active_candidate_ids"] = regenerated.fetch("surviving_candidate_ids")
        File.write(tampered_state, JSON.generate(tampered))
        out, err, status = Open3.capture3("ruby", CLI, "ask", "--input", "[1]", "--question-kind", "point_observation",
                                          "--state", tampered_state)
        assert status.success?, "#{domain}: #{err}"
        response = JSON.parse(out)
        refute_equal "observed_for_this_input_only", response.fetch("status"), domain
        assert_nil response["answer"], domain
      end
    end
  end

  def test_integer_collection_candidate_rows_reject_forged_derived_fields
    scenarios = [
      ["include_odd", "IncludeOddEvidenceRule", '[1]', 'include(be_odd)', RailsFormal::IncludeOddRules],
      ["include_even", "IncludeEvenEvidenceRule", '[2]', 'include(be_even)', RailsFormal::IncludeEvenRules],
      ["include_positive", "IncludePositiveEvidenceRule", '[1]', 'include(be_positive)', RailsFormal::IncludePositiveRules],
      ["include_negative", "IncludeNegativeEvidenceRule", '[-1]', 'include(be_negative)', RailsFormal::IncludeNegativeRules],
      ["include_zero", "IncludeZeroEvidenceRule", '[0]', 'include(0)', RailsFormal::IncludeZeroRules],
      ["all_odd", "AllOddEvidenceRule", '[1]', 'all(be_odd)', RailsFormal::AllOddRules],
      ["all_even", "AllEvenEvidenceRule", '[2]', 'all(be_even)', RailsFormal::AllEvenRules],
      ["all_positive", "AllPositiveEvidenceRule", '[1]', 'all(be_positive)', RailsFormal::AllPositiveRules],
      ["all_negative", "AllNegativeEvidenceRule", '[-1]', 'all(be_negative)', RailsFormal::AllNegativeRules],
      ["all_zero", "AllZeroEvidenceRule", '[0]', 'all(be_zero)', RailsFormal::AllZeroRules]
    ]

    scenarios.each do |domain, klass, return_value, matcher, family|
      Dir.mktmpdir("workflow-#{domain}-row-binding") do |dir|
        spec = File.join(dir, "#{domain}_spec.rb")
        state = File.join(dir, "state.json")
        File.write(spec, <<~RUBY)
          class #{klass}
            def self.value(_input) = #{return_value}
          end
          RSpec.describe #{klass} do
            it("checks input one") { expect(#{klass}.value(1)).to #{matcher} }
            it("checks input two") { expect(#{klass}.value(2)).to #{matcher} }
          end
        RUBY
        run_cli = lambda do |*args|
          out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
          assert status.success?, "#{domain}: #{err}"
          JSON.parse(out)
        end
        extracted = run_cli.call("extract", "--spec", spec, "--class", klass, "--method", "value")
        assert_equal 2, extracted.dig("counts", "success"), domain
        generated = run_cli.call("generalize", "--domain", domain)
        assert_equal "candidates_generated", generated.fetch("status"), domain

        tampered_state = File.join(dir, "tampered.json")
        tampered = JSON.parse(File.read(state))
        stage = tampered.dig("stages", "generalize")
        artifact = stage.fetch("artifact")
        artifact.fetch("training_examples_checked").first["output"] = "forged-output"
        regenerated = family.synthesize(artifact.fetch("training_examples_checked"), domain, artifact.fetch("target"))
        regenerated["domain"] = domain
        stage["artifact"] = regenerated
        stage["status"] = regenerated.fetch("status")
        stage["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(regenerated))
        tampered["active_candidate_ids"] = regenerated.fetch("surviving_candidate_ids")
        File.write(tampered_state, JSON.generate(tampered))
        out, err, status = Open3.capture3("ruby", CLI, "ask", "--input", "[1]", "--question-kind", "point_observation",
                                          "--state", tampered_state)
        assert status.success?, "#{domain}: #{err}"
        response = JSON.parse(out)
        refute_equal "observed_for_this_input_only", response.fetch("status"), domain
        assert_nil response["answer"], domain
      end
    end
  end

  def test_integer_exclusion_candidate_rows_reject_forged_derived_fields
    scenarios = [
      ["exclude_negative", "ExcludeNegativeEvidenceRule", '[0, 1]', 'not_to include(be_negative)', RailsFormal::ExcludeNegativeRules],
      ["exclude_positive", "ExcludePositiveEvidenceRule", '[0, -1]', 'not_to include(be_positive)', RailsFormal::ExcludePositiveRules],
      ["exclude_even", "ExcludeEvenEvidenceRule", '[1]', 'not_to include(be_even)', RailsFormal::ExcludeEvenRules],
      ["exclude_zero", "ExcludeZeroEvidenceRule", '[1]', 'not_to include(0)', RailsFormal::ExcludeZeroRules],
      ["exclude_odd", "ExcludeOddEvidenceRule", '[2]', 'not_to include(be_odd)', RailsFormal::ExcludeOddRules],
      ["exclude_odd_even", "ExcludeOddEvenEvidenceRule", '[]', 'not_to include(be_odd, be_even)', RailsFormal::ExcludeOddEvenRules],
      ["exclude_positive_negative", "ExcludePositiveNegativeEvidenceRule", '[0]', 'not_to include(be_positive, be_negative)', RailsFormal::ExcludePositiveNegativeRules],
      ["exclude_even_zero", "ExcludeEvenZeroEvidenceRule", '[1]', 'not_to include(be_even, be_zero)', RailsFormal::ExcludeEvenZeroRules],
      ["exclude_odd_zero", "ExcludeOddZeroEvidenceRule", '[2]', 'not_to include(be_odd, be_zero)', RailsFormal::ExcludeOddZeroRules],
      ["exclude_positive_zero", "ExcludePositiveZeroEvidenceRule", '[-1]', 'not_to include(be_positive, be_zero)', RailsFormal::ExcludePositiveZeroRules],
      ["exclude_negative_zero", "ExcludeNegativeZeroEvidenceRule", '[1]', 'not_to include(be_negative, be_zero)', RailsFormal::ExcludeNegativeZeroRules],
      ["exclude_odd_positive", "ExcludeOddPositiveEvidenceRule", '[-2]', 'not_to include(be_odd, be_positive)', RailsFormal::ExcludeOddPositiveRules],
      ["exclude_odd_negative", "ExcludeOddNegativeEvidenceRule", '[2]', 'not_to include(be_odd, be_negative)', RailsFormal::ExcludeOddNegativeRules],
      ["exclude_even_positive", "ExcludeEvenPositiveEvidenceRule", '[-1]', 'not_to include(be_even, be_positive)', RailsFormal::ExcludeEvenPositiveRules],
      ["exclude_even_negative", "ExcludeEvenNegativeEvidenceRule", '[1]', 'not_to include(be_even, be_negative)', RailsFormal::ExcludeEvenNegativeRules]
    ]

    scenarios.each do |domain, klass, return_value, matcher, family|
      Dir.mktmpdir("workflow-#{domain}-row-binding") do |dir|
        spec = File.join(dir, "#{domain}_spec.rb")
        state = File.join(dir, "state.json")
        File.write(spec, <<~RUBY)
          class #{klass}
            def self.value(_input) = #{return_value}
          end
          RSpec.describe #{klass} do
            it("checks input one") { expect(#{klass}.value(1)).#{matcher} }
            it("checks input two") { expect(#{klass}.value(2)).#{matcher} }
          end
        RUBY
        run_cli = lambda do |*args|
          out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
          assert status.success?, "#{domain}: #{err}"
          JSON.parse(out)
        end
        extracted = run_cli.call("extract", "--spec", spec, "--class", klass, "--method", "value")
        assert_equal 2, extracted.dig("counts", "success"), domain
        generated = run_cli.call("generalize", "--domain", domain)
        assert_equal "candidates_generated", generated.fetch("status"), domain

        tampered_state = File.join(dir, "tampered.json")
        tampered = JSON.parse(File.read(state))
        stage = tampered.dig("stages", "generalize")
        artifact = stage.fetch("artifact")
        artifact.fetch("training_examples_checked").first["output"] = "forged-output"
        regenerated = family.synthesize(artifact.fetch("training_examples_checked"), domain, artifact.fetch("target"))
        regenerated["domain"] = domain
        stage["artifact"] = regenerated
        stage["status"] = regenerated.fetch("status")
        stage["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(regenerated))
        tampered["active_candidate_ids"] = regenerated.fetch("surviving_candidate_ids")
        File.write(tampered_state, JSON.generate(tampered))
        out, err, status = Open3.capture3("ruby", CLI, "ask", "--input", "[1]", "--question-kind", "point_observation",
                                          "--state", tampered_state)
        assert status.success?, "#{domain}: #{err}"
        response = JSON.parse(out)
        refute_equal "observed_for_this_input_only", response.fetch("status"), domain
        assert_nil response["answer"], domain
      end
    end
  end

  def test_string_candidate_rows_reject_forged_derived_fields
    scenarios = [
      ["prefix", "PrefixEvidenceRule", 'input == 1 ? "alpha" : "alpine"', 'to start_with("al")', RailsFormal::PrefixRules],
      ["exclude_prefix", "ExcludePrefixEvidenceRule", 'input == 1 ? "beta" : "bravo"', 'not_to start_with("al")', RailsFormal::ExcludePrefixRules],
      ["substring", "SubstringEvidenceRule", 'input == 1 ? "alpha" : "alpine"', 'to include("al")', RailsFormal::SubstringRules],
      ["exclude_substring", "ExcludeSubstringEvidenceRule", 'input == 1 ? "beta" : "bravo"', 'not_to include("al")', RailsFormal::ExcludeSubstringRules]
    ]

    scenarios.each do |domain, klass, expression, matcher, family|
      Dir.mktmpdir("workflow-#{domain}-row-binding") do |dir|
        spec = File.join(dir, "#{domain}_spec.rb")
        state = File.join(dir, "state.json")
        File.write(spec, <<~RUBY)
          class #{klass}
            def self.value(input) = #{expression}
          end
          RSpec.describe #{klass} do
            it("checks input one") { expect(#{klass}.value(1)).#{matcher} }
            it("checks input two") { expect(#{klass}.value(2)).#{matcher} }
          end
        RUBY
        run_cli = lambda do |*args|
          out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
          assert status.success?, "#{domain}: #{err}"
          JSON.parse(out)
        end
        extracted = run_cli.call("extract", "--spec", spec, "--class", klass, "--method", "value")
        assert_equal 2, extracted.dig("counts", "success"), domain
        generated = run_cli.call("generalize", "--domain", domain)
        assert_equal "candidates_generated", generated.fetch("status"), domain

        tampered_state = File.join(dir, "tampered.json")
        tampered = JSON.parse(File.read(state))
        stage = tampered.dig("stages", "generalize")
        artifact = stage.fetch("artifact")
        artifact.fetch("training_examples_checked").first["output"] = "forged-output"
        regenerated = family.synthesize(artifact.fetch("training_examples_checked"), domain, artifact.fetch("target"))
        regenerated["domain"] = domain
        stage["artifact"] = regenerated
        stage["status"] = regenerated.fetch("status")
        stage["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(regenerated))
        tampered["active_candidate_ids"] = regenerated.fetch("surviving_candidate_ids")
        File.write(tampered_state, JSON.generate(tampered))
        out, err, status = Open3.capture3("ruby", CLI, "ask", "--input", "[1]", "--question-kind", "point_observation",
                                          "--state", tampered_state)
        assert status.success?, "#{domain}: #{err}"
        response = JSON.parse(out)
        refute_equal "observed_for_this_input_only", response.fetch("status"), domain
        assert_nil response["answer"], domain
      end
    end
  end

  def test_membership_hash_and_exact_collection_rows_reject_forged_fields
    scenarios = [
      ["include", "IncludeEvidenceRule", 'input == 1 ? [2, 4] : [4, 2]', 'to include(2, 4)', RailsFormal::IncludeRules],
      ["exclude", "ExcludeEvidenceRule", 'input == 1 ? [1, 3] : [3, 1]', 'not_to include(2, 4)', RailsFormal::ExcludeRules],
      ["hash_keys", "HashEvidenceRule", 'input == 1 ? { a: 1, b: 2 } : { b: 2, a: 1 }', 'to have_key(:a)', RailsFormal::HashKeyRules],
      ["collection", "CollectionEvidenceRule", 'input == 1 ? [1, 2] : [2, 1]', 'to contain_exactly(1, 2)', RailsFormal::CollectionRules]
    ]

    scenarios.each do |domain, klass, expression, matcher, family|
      Dir.mktmpdir("workflow-#{domain}-row-binding") do |dir|
        spec = File.join(dir, "#{domain}_spec.rb")
        state = File.join(dir, "state.json")
        File.write(spec, <<~RUBY)
          class #{klass}
            def self.value(input) = #{expression}
          end
          RSpec.describe #{klass} do
            it("checks input one") { expect(#{klass}.value(1)).#{matcher} }
            it("checks input two") { expect(#{klass}.value(2)).#{matcher} }
          end
        RUBY
        run_cli = lambda do |*args|
          out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
          assert status.success?, "#{domain}: #{err}"
          JSON.parse(out)
        end
        extracted = run_cli.call("extract", "--spec", spec, "--class", klass, "--method", "value")
        assert_equal 2, extracted.dig("counts", "success"), domain
        generated = run_cli.call("generalize", "--domain", domain)
        assert_equal "candidates_generated", generated.fetch("status"), domain

        tampered_state = File.join(dir, "tampered.json")
        tampered = JSON.parse(File.read(state))
        stage = tampered.dig("stages", "generalize")
        artifact = stage.fetch("artifact")
        artifact.fetch("training_examples_checked").first["output"] = "forged-output"
        regenerated = family.synthesize(artifact.fetch("training_examples_checked"), domain, artifact.fetch("target"))
        regenerated["domain"] = domain
        stage["artifact"] = regenerated
        stage["status"] = regenerated.fetch("status")
        stage["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(regenerated))
        tampered["active_candidate_ids"] = Array(regenerated["surviving_candidate_ids"])
        File.write(tampered_state, JSON.generate(tampered))
        out, err, status = Open3.capture3("ruby", CLI, "ask", "--input", "[1]", "--question-kind", "point_observation",
                                          "--state", tampered_state)
        assert status.success?, "#{domain}: #{err}"
        response = JSON.parse(out)
        refute_equal "observed_for_this_input_only", response.fetch("status"), domain
        assert_nil response["answer"], domain
      end
    end
  end

  def test_contain_matcher_candidate_rows_reject_forged_fields
    scenarios = [
      ["contain_odd_even", "ContainOddEvenEvidenceRule", '[1, 2]', 'contain_exactly(be_odd, be_even)'],
      ["contain_odd_positive", "ContainOddPositiveEvidenceRule", '[1, 2]', 'contain_exactly(be_odd, be_positive)'],
      ["contain_odd_odd", "ContainOddOddEvidenceRule", '[1, 3]', 'contain_exactly(be_odd, be_odd)'],
      ["contain_even_even", "ContainEvenEvenEvidenceRule", '[2, 4]', 'contain_exactly(be_even, be_even)'],
      ["contain_positive_negative", "ContainPositiveNegativeEvidenceRule", '[1, -1]', 'contain_exactly(be_positive, be_negative)'],
      ["contain_positive_positive", "ContainPositivePositiveEvidenceRule", '[1, 3]', 'contain_exactly(be_positive, be_positive)'],
      ["contain_negative_negative", "ContainNegativeNegativeEvidenceRule", '[-1, -3]', 'contain_exactly(be_negative, be_negative)'],
      ["contain_zero_zero", "ContainZeroZeroEvidenceRule", '[0, 0]', 'contain_exactly(be_zero, be_zero)'],
      ["contain_positive_zero", "ContainPositiveZeroEvidenceRule", '[1, 0]', 'contain_exactly(be_positive, be_zero)'],
      ["contain_negative_zero", "ContainNegativeZeroEvidenceRule", '[-1, 0]', 'contain_exactly(be_negative, be_zero)'],
      ["contain_odd_zero", "ContainOddZeroEvidenceRule", '[1, 0]', 'contain_exactly(be_odd, be_zero)'],
      ["contain_even_zero", "ContainEvenZeroEvidenceRule", '[2, 0]', 'contain_exactly(be_even, be_zero)'],
      ["contain_literal_even", "ContainLiteralEvenEvidenceRule", '[2, 4]', 'contain_exactly(2, be_even)'],
      ["contain_literal_zero", "ContainLiteralZeroEvidenceRule", '[0, 0]', 'contain_exactly(0, be_zero)'],
      ["contain_literal_odd", "ContainLiteralOddEvidenceRule", '[1, 3]', 'contain_exactly(1, be_odd)'],
      ["contain_literal_positive", "ContainLiteralPositiveEvidenceRule", '[1, 2]', 'contain_exactly(1, be_positive)'],
      ["contain_literal_negative", "ContainLiteralNegativeEvidenceRule", '[-1, -2]', 'contain_exactly(-1, be_negative)'],
      ["contain_literal_nil", "ContainLiteralNilEvidenceRule", '[2, nil]', 'contain_exactly(2, be_nil)'],
      ["contain_nil_be_nil", "ContainNilBeNilEvidenceRule", '[nil, nil]', 'contain_exactly(nil, be_nil)'],
      ["contain_be_nil_be_nil", "ContainBeNilBeNilEvidenceRule", '[nil, nil]', 'contain_exactly(be_nil, be_nil)'],
      ["contain_literal_falsey", "ContainLiteralFalseyEvidenceRule", '[1, false]', 'contain_exactly(1, be_falsey)'],
      ["contain_literal_truthy", "ContainLiteralTruthyEvidenceRule", '[1, true]', 'contain_exactly(1, be_truthy)'],
      ["contain_false_falsey", "ContainFalseFalseyEvidenceRule", '[false, nil]', 'contain_exactly(false, be_falsey)'],
      ["contain_false_nil", "ContainFalseNilEvidenceRule", '[false, nil]', 'contain_exactly(false, be_nil)'],
      ["contain_true_nil", "ContainTrueNilEvidenceRule", '[true, nil]', 'contain_exactly(true, be_nil)'],
      ["contain_nil_falsey", "ContainNilFalseyEvidenceRule", '[nil, false]', 'contain_exactly(nil, be_falsey)'],
      ["contain_be_nil_falsey", "ContainBeNilFalseyEvidenceRule", '[nil, false]', 'contain_exactly(be_nil, be_falsey)'],
      ["contain_falsey_falsey", "ContainFalseyFalseyEvidenceRule", '[false, nil]', 'contain_exactly(be_falsey, be_falsey)']
    ]

    scenarios.each do |domain, klass, return_value, matcher|
      Dir.mktmpdir("workflow-#{domain}-row-binding") do |dir|
        spec = File.join(dir, "#{domain}_spec.rb")
        state = File.join(dir, "state.json")
        File.write(spec, <<~RUBY)
          class #{klass}
            def self.value(_input) = #{return_value}
          end
          RSpec.describe #{klass} do
            it("checks input one") { expect(#{klass}.value(1)).to #{matcher} }
            it("checks input two") { expect(#{klass}.value(2)).to #{matcher} }
          end
        RUBY
        run_cli = lambda do |*args|
          out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
          assert status.success?, "#{domain}: #{err}"
          JSON.parse(out)
        end
        extracted = run_cli.call("extract", "--spec", spec, "--class", klass, "--method", "value")
        assert_equal 2, extracted.dig("counts", "success"), domain
        generated = run_cli.call("generalize", "--domain", domain)
        assert_equal "candidates_generated", generated.fetch("status"), domain

        tampered_state = File.join(dir, "tampered.json")
        tampered = JSON.parse(File.read(state))
        stage = tampered.dig("stages", "generalize")
        artifact = stage.fetch("artifact")
        artifact.fetch("training_examples_checked").first["output"] = "forged-output"
        family = RailsFormal.const_get(domain.split("_").map(&:capitalize).join + "Rules")
        regenerated = family.synthesize(artifact.fetch("training_examples_checked"), domain, artifact.fetch("target"))
        regenerated["domain"] = domain
        stage["artifact"] = regenerated
        stage["status"] = regenerated.fetch("status")
        stage["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(regenerated))
        tampered["active_candidate_ids"] = Array(regenerated["surviving_candidate_ids"])
        File.write(tampered_state, JSON.generate(tampered))
        out, err, status = Open3.capture3("ruby", CLI, "ask", "--input", "[1]", "--question-kind", "point_observation",
                                          "--state", tampered_state)
        assert status.success?, "#{domain}: #{err}"
        response = JSON.parse(out)
        refute_equal "observed_for_this_input_only", response.fetch("status"), domain
        assert_nil response["answer"], domain
      end
    end
  end

  def test_expanded_include_candidate_rows_reject_forged_fields
    scenarios = [
      ["include_odd_even", "IncludeOddEvenEvidenceRule", '[1, 2]', 'include(be_odd, be_even)'],
      ["include_positive_negative", "IncludePositiveNegativeEvidenceRule", '[1, -1]', 'include(be_positive, be_negative)'],
      ["include_odd_zero", "IncludeOddZeroEvidenceRule", '[1, 0]', 'include(be_odd, be_zero)'],
      ["include_positive_zero", "IncludePositiveZeroEvidenceRule", '[1, 0]', 'include(be_positive, be_zero)'],
      ["include_negative_zero", "IncludeNegativeZeroEvidenceRule", '[-1, 0]', 'include(be_negative, be_zero)'],
      ["include_positive_negative_zero", "IncludePositiveNegativeZeroEvidenceRule", '[1, -1, 0]', 'include(be_positive, be_negative, be_zero)'],
      ["include_odd_even_zero", "IncludeOddEvenZeroEvidenceRule", '[1, 2, 0]', 'include(be_odd, be_even, be_zero)'],
      ["include_odd_positive_zero", "IncludeOddPositiveZeroEvidenceRule", '[1, 0]', 'include(be_odd, be_positive, be_zero)'],
      ["include_odd_negative_zero", "IncludeOddNegativeZeroEvidenceRule", '[-1, 0]', 'include(be_odd, be_negative, be_zero)'],
      ["include_even_positive_zero", "IncludeEvenPositiveZeroEvidenceRule", '[2, 0]', 'include(be_even, be_positive, be_zero)'],
      ["include_even_negative_zero", "IncludeEvenNegativeZeroEvidenceRule", '[-2, 0]', 'include(be_even, be_negative, be_zero)'],
      ["include_odd_even_positive", "IncludeOddEvenPositiveEvidenceRule", '[1, 2]', 'include(be_odd, be_even, be_positive)'],
      ["include_odd_even_negative", "IncludeOddEvenNegativeEvidenceRule", '[-1, -2]', 'include(be_odd, be_even, be_negative)'],
      ["include_odd_positive_negative", "IncludeOddPositiveNegativeEvidenceRule", '[1, -1]', 'include(be_odd, be_positive, be_negative)'],
      ["include_even_positive_negative", "IncludeEvenPositiveNegativeEvidenceRule", '[2, -2]', 'include(be_even, be_positive, be_negative)'],
      ["include_false_nil", "IncludeFalseNilEvidenceRule", '[false, nil]', 'include(false, nil)'],
      ["include_false_nil_literals", "IncludeFalseNilLiteralsEvidenceRule", '[false, nil]', 'include(false, nil)'],
      ["include_true_nil", "IncludeTrueNilEvidenceRule", '[true, nil]', 'include(true, nil)'],
      ["include_true_nil_literals", "IncludeTrueNilLiteralsEvidenceRule", '[true, nil]', 'include(true, nil)'],
      ["include_true_false", "IncludeTrueFalseEvidenceRule", '[true, false]', 'include(true, false)']
    ]

    scenarios.each do |domain, klass, return_value, matcher|
      Dir.mktmpdir("workflow-#{domain}-row-binding") do |dir|
        spec = File.join(dir, "#{domain}_spec.rb")
        state = File.join(dir, "state.json")
        File.write(spec, <<~RUBY)
          class #{klass}
            def self.value(_input) = #{return_value}
          end
          RSpec.describe #{klass} do
            it("checks input one") { expect(#{klass}.value(1)).to #{matcher} }
            it("checks input two") { expect(#{klass}.value(2)).to #{matcher} }
          end
        RUBY
        run_cli = lambda do |*args|
          out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
          assert status.success?, "#{domain}: #{err}"
          JSON.parse(out)
        end
        extracted = run_cli.call("extract", "--spec", spec, "--class", klass, "--method", "value")
        assert_equal 2, extracted.dig("counts", "success"), domain
        generated = run_cli.call("generalize", "--domain", domain)
        assert_equal "candidates_generated", generated.fetch("status"), domain

        tampered_state = File.join(dir, "tampered.json")
        tampered = JSON.parse(File.read(state))
        stage = tampered.dig("stages", "generalize")
        artifact = stage.fetch("artifact")
        artifact.fetch("training_examples_checked").first["output"] = "forged-output"
        family = RailsFormal.const_get(domain.split("_").map(&:capitalize).join + "Rules")
        regenerated = family.synthesize(artifact.fetch("training_examples_checked"), domain, artifact.fetch("target"))
        regenerated["domain"] = domain
        stage["artifact"] = regenerated
        stage["status"] = regenerated.fetch("status")
        stage["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(regenerated))
        tampered["active_candidate_ids"] = Array(regenerated["surviving_candidate_ids"])
        File.write(tampered_state, JSON.generate(tampered))
        out, err, status = Open3.capture3("ruby", CLI, "ask", "--input", "[1]", "--question-kind", "point_observation",
                                          "--state", tampered_state)
        assert status.success?, "#{domain}: #{err}"
        response = JSON.parse(out)
        refute_equal "observed_for_this_input_only", response.fetch("status"), domain
        assert_nil response["answer"], domain
      end
    end
  end

  def test_affine_bounds_candidate_rows_bind_operator_and_bound_to_runtime_sample
    target = { "class" => "BoundsEvidenceRule", "method" => "value" }
    expectation = {
      "expectation_id" => "bounds-example-1", "operation" => { "receiver" => target["class"], "method" => target["method"], "args" => [1] },
      "matcher" => { "operator" => ">", "polarity" => "to", "supported" => true },
      "expected_value" => 0, "extraction_status" => "extracted", "execution_status" => "passed", "observation_status" => "observed",
      "runtime_match_status" => "matched",
      "runtime_evidence" => [{ "execution_id" => "bounds-example-1", "outcome" => "passed", "target_serializable" => true, "observed_value" => 1,
                               "sample" => { "operator" => ">", "expected" => 0, "args" => [1] } }]
    }
    extraction = { "target" => target, "expectations" => [expectation] }
    row = { "input" => [1], "output" => 0, "operator" => ">", "polarity" => "to",
            "evidence_id" => "bounds-example-1" }
    artifact = { "domain" => "affine_bounds", "target" => target, "training_examples_checked" => [row] }

    assert SpecWorkflowCli.send(:candidate_training_rows_bind_to_extraction?, artifact, extraction)
    forged = Marshal.load(Marshal.dump(artifact))
    forged["training_examples_checked"][0]["operator"] = ">="
    refute SpecWorkflowCli.send(:candidate_training_rows_bind_to_extraction?, forged, extraction)
    forged = Marshal.load(Marshal.dump(artifact))
    forged["training_examples_checked"][0]["output"] = 1
    refute SpecWorkflowCli.send(:candidate_training_rows_bind_to_extraction?, forged, extraction)
  end

  def test_bounds_candidate_rows_reconstruct_comparison_and_parity_refinement_from_extraction
    target = { "class" => "BoundsEvidenceRule", "method" => "value" }
    comparison = {
      "expectation_id" => "bounds-comparison-1", "operation" => { "receiver" => target["class"], "method" => target["method"], "args" => [1] },
      "matcher" => { "name" => "be", "operator" => ">", "polarity" => "to", "supported" => true },
      "expected_value" => 0, "extraction_status" => "extracted", "execution_status" => "passed", "observation_status" => "observed",
      "runtime_match_status" => "matched",
      "runtime_evidence" => [{ "execution_id" => "bounds-comparison-1", "outcome" => "passed", "target_serializable" => true,
                               "observed_value" => 2, "sample" => { "operator" => ">", "expected" => 0, "args" => [1] } }]
    }
    upper_comparison = Marshal.load(Marshal.dump(comparison)).merge(
      "expectation_id" => "bounds-comparison-2",
      "matcher" => { "name" => "be", "operator" => "<=", "polarity" => "to", "supported" => true },
      "expected_value" => 2,
      "runtime_evidence" => [{ "execution_id" => "bounds-comparison-2", "outcome" => "passed", "target_serializable" => true,
                               "observed_value" => 2, "sample" => { "operator" => "<=", "expected" => 2, "args" => [1] } }]
    )
    parity = {
      "expectation_id" => "bounds-parity-1", "operation" => { "receiver" => target["class"], "method" => target["method"], "args" => [1] },
      "matcher" => { "name" => "be_even", "polarity" => "to", "supported" => true },
      "expected_value" => "even", "parity" => "even", "extraction_status" => "extracted", "execution_status" => "passed",
      "observation_status" => "observed", "runtime_match_status" => "matched",
      "runtime_evidence" => [{ "execution_id" => "bounds-parity-1", "outcome" => "passed", "target_serializable" => true,
                               "observed_value" => 2 }]
    }
    extraction = { "target" => target, "expectations" => [comparison, upper_comparison, parity] }
    rows = [
      { "input" => [1], "output" => 0, "operator" => ">", "observed" => 2, "polarity" => "to", "evidence_id" => "bounds-comparison-1" },
      { "input" => [1], "output" => 2, "operator" => "<=", "observed" => 2, "polarity" => "to", "evidence_id" => "bounds-comparison-2" },
      { "input" => [1], "output" => 1, "operator" => "!=", "observed" => 2, "polarity" => "to", "evidence_id" => "bounds-parity-1" }
    ]
    artifact = { "domain" => "bounds", "target" => target, "training_examples_checked" => rows }

    assert SpecWorkflowCli.send(:candidate_training_rows_bind_to_extraction?, artifact, extraction)
    forged = Marshal.load(Marshal.dump(artifact))
    forged["training_examples_checked"][2]["output"] = 2
    refute SpecWorkflowCli.send(:candidate_training_rows_bind_to_extraction?, forged, extraction)
    forged_extraction = Marshal.load(Marshal.dump(extraction))
    forged_extraction["expectations"][0]["runtime_evidence"][0]["sample"]["expected"] = 9
    refute SpecWorkflowCli.send(:candidate_training_rows_bind_to_extraction?, artifact, forged_extraction)
    forged_extraction = Marshal.load(Marshal.dump(extraction))
    forged_extraction["expectations"][2]["runtime_evidence"][0]["observed_value"] = 1
    refute SpecWorkflowCli.send(:candidate_training_rows_bind_to_extraction?, artifact, forged_extraction)
  end

  def test_parity_candidate_rows_bind_parity_observation_and_output
    target = { "class" => "ParityEvidenceRule", "method" => "value" }
    expectation = {
      "expectation_id" => "parity-evidence-1", "operation" => { "receiver" => target["class"], "method" => target["method"], "args" => [1] },
      "matcher" => { "name" => "be_even", "polarity" => "to", "supported" => true },
      "expected_value" => true, "parity" => "even", "extraction_status" => "extracted", "execution_status" => "passed",
      "observation_status" => "observed", "runtime_match_status" => "matched",
      "runtime_evidence" => [{ "execution_id" => "parity-evidence-1", "outcome" => "passed", "target_serializable" => true,
                               "observed_value" => 4 }]
    }
    extraction = { "target" => target, "expectations" => [expectation] }
    row = { "input" => [1], "output" => "even", "observed" => 4, "polarity" => "to", "evidence_id" => "parity-evidence-1" }
    artifact = { "domain" => "parity", "target" => target, "training_examples_checked" => [row] }

    assert SpecWorkflowCli.send(:candidate_training_rows_bind_to_extraction?, artifact, extraction)
    forged = Marshal.load(Marshal.dump(artifact))
    forged["training_examples_checked"][0]["output"] = "odd"
    refute SpecWorkflowCli.send(:candidate_training_rows_bind_to_extraction?, forged, extraction)
    forged_extraction = Marshal.load(Marshal.dump(extraction))
    forged_extraction["expectations"][0]["runtime_evidence"][0]["observed_value"] = 3
    refute SpecWorkflowCli.send(:candidate_training_rows_bind_to_extraction?, artifact, forged_extraction)
  end

  def test_bounds_inferred_artifact_rejects_forged_intervals_after_digest_recalculation
    target = { "class" => "BoundsEvidenceRule", "method" => "value" }
    rows = [{ "input" => [1], "output" => 0, "operator" => ">", "polarity" => "to", "evidence_id" => "bounds-1" },
            { "input" => [1], "output" => 3, "operator" => "<=", "polarity" => "to", "evidence_id" => "bounds-2" }]
    artifact = RailsFormal::IntegerBounds.synthesize(rows, "bounds", target)
    state = {
      "domain" => "bounds", "active_candidate_ids" => artifact.fetch("surviving_candidate_ids"),
      "stages" => { "generalize" => { "status" => artifact.fetch("status"), "artifact" => artifact,
                                      "artifact_sha256" => Digest::SHA256.hexdigest(JSON.generate(artifact)) } }
    }

    assert_equal artifact, SpecWorkflowCli.send(:inferred_artifact, state)
    forged = Marshal.load(Marshal.dump(state))
    forged_artifact = forged.dig("stages", "generalize", "artifact")
    forged_artifact.fetch("intervals")[0]["lower"] = 2
    forged.dig("stages", "generalize")["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(forged_artifact))
    assert_nil SpecWorkflowCli.send(:inferred_artifact, forged)
  end

  def test_real_bounds_workflow_refuses_interval_tampering_after_digest_recalculation
    Dir.mktmpdir("workflow-bounds-artifact-binding") do |dir|
      spec = File.join(dir, "bounds_spec.rb")
      state = File.join(dir, "state.json")
      File.write(spec, <<~'RUBY')
        class BoundsWorkflowRule
          def self.value(_input) = 2
        end
        RSpec.describe BoundsWorkflowRule do
          it("is above zero") { expect(BoundsWorkflowRule.value(1)).to be > 0 }
          it("is at most three") { expect(BoundsWorkflowRule.value(1)).to be <= 3 }
          it("is even") { expect(BoundsWorkflowRule.value(1)).to be_even }
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end

      extracted = run_cli.call("extract", "--spec", spec, "--class", "BoundsWorkflowRule", "--method", "value")
      assert_equal 3, extracted.dig("counts", "success")
      generated = run_cli.call("generalize", "--domain", "bounds")
      assert_equal "candidates_generated", generated.fetch("status"), generated.inspect
      assert_equal 2, generated.dig("intervals", 0, "lower")
      assert_equal 2, generated.dig("intervals", 0, "upper")

      tampered = JSON.parse(File.read(state))
      stage = tampered.dig("stages", "generalize")
      artifact = stage.fetch("artifact")
      artifact.fetch("intervals")[0]["lower"] = 3
      stage["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(artifact))
      tampered_path = File.join(dir, "tampered.json")
      File.write(tampered_path, JSON.generate(tampered))
      out, err, status = Open3.capture3("ruby", CLI, "ask", "--input", "[1]", "--question-kind", "point_observation",
                                        "--state", tampered_path)
      assert status.success?, err
      response = JSON.parse(out)
      refute_equal "observed_for_this_input_only", response.fetch("status")
      assert_nil response["answer"]
    end
  end

  def test_bounds_holdout_keeps_unseen_integer_inputs_unknown
    Dir.mktmpdir("workflow-bounds-holdout") do |dir|
      spec = File.join(dir, "bounds_holdout_spec.rb")
      state = File.join(dir, "state.json")
      File.write(spec, <<~'RUBY')
        class BoundsHoldoutRule
          def self.value(input) = input
        end
        RSpec.describe BoundsHoldoutRule do
          it("two") do
            expect(BoundsHoldoutRule.value(2)).to be > 0
            expect(BoundsHoldoutRule.value(2)).to be <= 10
            expect(BoundsHoldoutRule.value(2)).to be_even
          end
          it("four") do
            expect(BoundsHoldoutRule.value(4)).to be > 0
            expect(BoundsHoldoutRule.value(4)).to be <= 10
            expect(BoundsHoldoutRule.value(4)).to be_even
          end
          it("six") do
            expect(BoundsHoldoutRule.value(6)).to be > 0
            expect(BoundsHoldoutRule.value(6)).to be <= 10
            expect(BoundsHoldoutRule.value(6)).to be_even
          end
          it("eight") do
            expect(BoundsHoldoutRule.value(8)).to be > 0
            expect(BoundsHoldoutRule.value(8)).to be <= 10
            expect(BoundsHoldoutRule.value(8)).to be_even
          end
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end
      extracted = run_cli.call("extract", "--spec", spec, "--class", "BoundsHoldoutRule", "--method", "value")
      assert_equal 12, extracted.dig("counts", "success")
      generated = run_cli.call("generalize", "--domain", "bounds", "--holdout-ratio", "0.25")
      assert_equal "holdout_inconclusive", generated.fetch("status"), generated.inspect
      assert_equal "unknown", generated.dig("holdout_evaluation", "status")
      assert generated.fetch("candidates").all? { |candidate| candidate["normative_approved"] == false }
      asked = run_cli.call("ask", "--input", "[10]", "--question-kind", "point_observation")
      assert_nil asked["answer"]
      refute_equal "observed_for_this_input_only", asked["status"]
    end
  end

  def test_bounds_holdout_checks_candidates_for_a_recorded_integer_input
    Dir.mktmpdir("workflow-bounds-known-holdout") do |dir|
      spec = File.join(dir, "bounds_known_holdout_spec.rb")
      state = File.join(dir, "state.json")
      File.write(spec, <<~'RUBY')
        class BoundsKnownHoldoutRule
          def self.value(_input) = 4
        end
        RSpec.describe BoundsKnownHoldoutRule do
          it("first") do
            expect(BoundsKnownHoldoutRule.value(4)).to be > 0
            expect(BoundsKnownHoldoutRule.value(4)).to be <= 10
            expect(BoundsKnownHoldoutRule.value(4)).to be_even
          end
          it("second") do
            expect(BoundsKnownHoldoutRule.value(4)).to be > 0
            expect(BoundsKnownHoldoutRule.value(4)).to be <= 10
            expect(BoundsKnownHoldoutRule.value(4)).to be_even
          end
          it("third") do
            expect(BoundsKnownHoldoutRule.value(4)).to be > 0
            expect(BoundsKnownHoldoutRule.value(4)).to be <= 10
            expect(BoundsKnownHoldoutRule.value(4)).to be_even
          end
          it("fourth") do
            expect(BoundsKnownHoldoutRule.value(4)).to be > 0
            expect(BoundsKnownHoldoutRule.value(4)).to be <= 10
            expect(BoundsKnownHoldoutRule.value(4)).to be_even
          end
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end
      extracted = run_cli.call("extract", "--spec", spec, "--class", "BoundsKnownHoldoutRule", "--method", "value")
      assert_equal 12, extracted.dig("counts", "success")
      generated = run_cli.call("generalize", "--domain", "bounds", "--holdout-ratio", "0.25")
      assert_equal "matched_on_holdout", generated.dig("holdout_evaluation", "status"), generated.inspect
      assert generated.dig("holdout_evaluation", "candidate_results").all? { |candidate|
        candidate.fetch("status") == "matched_on_holdout"
      }
      asked = run_cli.call("ask", "--input", "[4]", "--question-kind", "point_observation")
      assert_nil asked["answer"]
      refute_equal "answerable_from_spec", asked["status"]

      forged = JSON.parse(File.read(state))
      stage = forged.dig("stages", "generalize")
      artifact = stage.fetch("artifact")
      artifact.fetch("holdout_partition")["eval_example_ids"] = []
      stage["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(artifact))
      forged_path = File.join(dir, "forged-holdout.json")
      File.write(forged_path, JSON.generate(forged))
      out, err, status = Open3.capture3("ruby", CLI, "ask", "--input", "[4]", "--question-kind", "point_observation",
                                        "--state", forged_path)
      assert status.success?, err
      forged_answer = JSON.parse(out)
      assert_nil forged_answer["answer"]
      refute_equal "answerable_from_spec", forged_answer["status"]

      forged_interval = JSON.parse(File.read(state))
      interval_stage = forged_interval.dig("stages", "generalize")
      interval_artifact = interval_stage.fetch("artifact")
      interval_artifact.fetch("intervals")[0]["lower"] = 3
      interval_stage["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(interval_artifact))
      interval_path = File.join(dir, "forged-holdout-interval.json")
      File.write(interval_path, JSON.generate(forged_interval))
      out, err, status = Open3.capture3("ruby", CLI, "ask", "--input", "[4]", "--question-kind", "point_observation",
                                        "--state", interval_path)
      assert status.success?, err
      forged_interval_answer = JSON.parse(out)
      assert_nil forged_interval_answer["answer"]
      refute_equal "answerable_from_spec", forged_interval_answer["status"]
    end
  end

  def test_have_attributes_candidate_rows_reject_forged_derived_fields
    Dir.mktmpdir("workflow-have-attributes-row-binding") do |dir|
      spec = File.join(dir, "have_attributes_spec.rb")
      state = File.join(dir, "state.json")
      File.write(spec, <<~'RUBY')
        PersonRecord = Struct.new(:age, :level)
        class AttributeEvidenceRule
          def self.value(_input) = PersonRecord.new(37, 2)
        end
        RSpec.describe AttributeEvidenceRule do
          it("checks first input") { expect(AttributeEvidenceRule.value(1)).to have_attributes(age: 37, level: 2) }
          it("checks second input") { expect(AttributeEvidenceRule.value(2)).to have_attributes(age: 37, level: 2) }
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end
      extracted = run_cli.call("extract", "--spec", spec, "--class", "AttributeEvidenceRule", "--method", "value")
      assert_equal 2, extracted.dig("counts", "success")
      generated = run_cli.call("generalize", "--domain", "have_attributes")
      assert_equal "candidates_generated", generated.fetch("status"), generated.inspect

      tampered_state = File.join(dir, "tampered.json")
      tampered = JSON.parse(File.read(state))
      stage = tampered.dig("stages", "generalize")
      artifact = stage.fetch("artifact")
      artifact.fetch("training_examples_checked").first["attributes"]["age"] = 99
      regenerated = RailsFormal::HaveAttributesRules.synthesize(artifact.fetch("training_examples_checked"), "have_attributes", artifact.fetch("target"))
      regenerated["domain"] = "have_attributes"
      stage["artifact"] = regenerated
      stage["status"] = regenerated.fetch("status")
      stage["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(regenerated))
      tampered["active_candidate_ids"] = Array(regenerated["surviving_candidate_ids"])
      File.write(tampered_state, JSON.generate(tampered))
      out, err, status = Open3.capture3("ruby", CLI, "ask", "--input", "[1]", "--question-kind", "point_observation",
                                        "--state", tampered_state)
      assert status.success?, err
      response = JSON.parse(out)
      refute_equal "observed_for_this_input_only", response.fetch("status")
      assert_nil response["answer"]
    end
  end

  def test_cover_and_respond_to_candidate_rows_reject_forged_fields
    scenarios = [
      ["cover", "CoverEvidenceRule", 'input == 1 ? (1..5) : (0..6)', 'cover(3)', RailsFormal::CoverRules],
      ["respond_to", "RespondEvidenceRule", 'input == 1 ? "alpha" : "beta"', 'respond_to(:upcase)', RailsFormal::RespondToRules]
    ]
    scenarios.each do |domain, klass, expression, matcher, family|
      Dir.mktmpdir("workflow-#{domain}-row-binding") do |dir|
        spec = File.join(dir, "#{domain}_spec.rb")
        state = File.join(dir, "state.json")
        File.write(spec, <<~RUBY)
          class #{klass}
            def self.value(input) = #{expression}
          end
          RSpec.describe #{klass} do
            it("checks input one") { expect(#{klass}.value(1)).to #{matcher} }
            it("checks input two") { expect(#{klass}.value(2)).to #{matcher} }
          end
        RUBY
        run_cli = lambda do |*args|
          out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
          assert status.success?, "#{domain}: #{err}"
          JSON.parse(out)
        end
        extracted = run_cli.call("extract", "--spec", spec, "--class", klass, "--method", "value")
        assert_equal 2, extracted.dig("counts", "success"), domain
        generated = run_cli.call("generalize", "--domain", domain)
        assert_equal "candidates_generated", generated.fetch("status"), domain
        tampered_state = File.join(dir, "tampered.json")
        tampered = JSON.parse(File.read(state))
        stage = tampered.dig("stages", "generalize")
        artifact = stage.fetch("artifact")
        first = artifact.fetch("training_examples_checked").first
        key = domain == "cover" ? "covered" : "method"
        first[key] = domain == "cover" ? 4 : "reverse"
        regenerated = family.synthesize(artifact.fetch("training_examples_checked"), domain, artifact.fetch("target"))
        regenerated["domain"] = domain
        stage["artifact"] = regenerated
        stage["status"] = regenerated.fetch("status")
        stage["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(regenerated))
        tampered["active_candidate_ids"] = Array(regenerated["surviving_candidate_ids"])
        File.write(tampered_state, JSON.generate(tampered))
        out, err, status = Open3.capture3("ruby", CLI, "ask", "--input", "[1]", "--question-kind", "point_observation",
                                          "--state", tampered_state)
        assert status.success?, "#{domain}: #{err}"
        response = JSON.parse(out)
        refute_equal "observed_for_this_input_only", response.fetch("status"), domain
        assert_nil response["answer"], domain
      end
    end
  end

  def test_minitest_generalize_uses_runtime_confirmed_holdout_groups
    Dir.mktmpdir("workflow-minitest-holdout") do |dir|
      test_path = File.join(dir, "holdout_policy_test.rb")
      state = File.join(dir, "state.json")
      File.write(test_path, <<~RUBY)
        class HoldoutMinitestPolicy
          def self.allowed?(value) = value >= 10
        end
        class HoldoutMinitestPolicyTest < Minitest::Test
          def test_allows_ten = assert_equal(true, HoldoutMinitestPolicy.allowed?(10))
          def test_allows_twenty = assert_equal(true, HoldoutMinitestPolicy.allowed?(20))
          def test_rejects_seven = assert_equal(false, HoldoutMinitestPolicy.allowed?(7))
          def test_rejects_three = assert_equal(false, HoldoutMinitestPolicy.allowed?(3))
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end

      extracted = run_cli.call("extract", "--minitest", test_path, "--class", "HoldoutMinitestPolicy",
                               "--method", "allowed?", "--domain", "amount")
      assert_equal "minitest", extracted.fetch("framework")
      assert_equal 4, extracted.dig("counts", "success")
      tampered = Marshal.load(Marshal.dump(extracted))
      tampered.dig("runtime_probe", "trace_payload")["tampered"] = true
      tampered_path = File.join(dir, "tampered_minitest_trace.json")
      File.write(tampered_path, JSON.generate(tampered))
      rejected_out, rejected_err, rejected_status = Open3.capture3(
        "ruby", CLI, "generalize", "--domain", "amount", "--input", tampered_path, "--state", state
      )
      assert rejected_status.success?, rejected_err
      rejected = JSON.parse(rejected_out)
      assert_equal "evidence_stale", rejected.fetch("status")
      assert_equal ["minitest_runtime_trace_payload_digest_mismatch"], rejected.fetch("stale_artifacts")

      [
        ["expected_value", ->(expectation) { expectation["expected_value"] = !expectation["expected_value"] }],
        ["operation_args", ->(expectation) { expectation.dig("operation", "args")[0] = 99 }]
      ].each do |label, mutate|
        forged = Marshal.load(Marshal.dump(extracted))
        mutate.call(forged.fetch("expectations").first)
        forged_path = File.join(dir, "tampered_minitest_#{label}.json")
        File.write(forged_path, JSON.generate(forged))
        forged_out, forged_err, forged_status = Open3.capture3(
          "ruby", CLI, "generalize", "--domain", "amount", "--input", forged_path, "--state", state
        )
        assert forged_status.success?, forged_err
        forged_result = JSON.parse(forged_out)
        assert_equal "evidence_stale", forged_result.fetch("status"), label
        assert_equal ["minitest_static_expectation_mismatch"], forged_result.fetch("stale_artifacts"), label
      end

      forged_observation = Marshal.load(Marshal.dump(extracted))
      forged_observation.fetch("expectations").first["observed_value"] = -99
      forged_observation_path = File.join(dir, "tampered_minitest_observation.json")
      File.write(forged_observation_path, JSON.generate(forged_observation))
      forged_observation_out, forged_observation_err, forged_observation_status = Open3.capture3(
        "ruby", CLI, "generalize", "--domain", "amount", "--input", forged_observation_path, "--state", state
      )
      assert forged_observation_status.success?, forged_observation_err
      forged_observation_result = JSON.parse(forged_observation_out)
      assert_equal "evidence_stale", forged_observation_result.fetch("status")
      assert_equal ["minitest_runtime_evidence_not_bound_to_trace"], forged_observation_result.fetch("stale_artifacts")

      generated = run_cli.call("generalize", "--domain", "amount", "--holdout-ratio", "0.25")

      assert_equal "candidates_generated", generated.fetch("status"), generated.inspect
      evaluation = generated.fetch("holdout_evaluation")
      assert_equal "finite_holdout_examples_only", evaluation.fetch("scope")
      candidate_statuses = evaluation.fetch("candidate_results").map { |candidate| candidate.fetch("status") }
      expected_status = candidate_statuses.all? { |status| status == "matched_on_holdout" } ?
        "matched_on_holdout" : "holdout_discriminated_candidates"
      assert_equal expected_status, evaluation.fetch("status")
      refute evaluation.fetch("normative_approved")
      partition = generated.fetch("holdout_partition")
      assert_equal 3, partition.fetch("train_example_ids").length
      assert_equal 1, partition.fetch("eval_example_ids").length
      assert_empty partition.fetch("train_example_ids") & partition.fetch("eval_example_ids")
    end
  end

  def test_generalize_routes_mixed_typed_boolean_inputs_to_predicate_holdout
    Dir.mktmpdir("workflow-predicate-holdout") do |dir|
      state = File.join(dir, "state.json")
      spec = File.join(dir, "predicate_spec.rb")
      File.write(spec, <<~RUBY)
        class HoldoutPredicate
          def self.allowed?(enabled, amount) = enabled && amount >= 10
        end
        RSpec.describe HoldoutPredicate do
          it("allows large enabled") { expect(HoldoutPredicate.allowed?(true, 20)).to eq(true) }
          it("allows threshold enabled") { expect(HoldoutPredicate.allowed?(true, 10)).to eq(true) }
          it("rejects small enabled") { expect(HoldoutPredicate.allowed?(true, 3)).to eq(false) }
          it("rejects disabled") { expect(HoldoutPredicate.allowed?(false, 20)).to eq(false) }
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end

      extracted = run_cli.call("extract", "--spec", spec, "--class", "HoldoutPredicate", "--method", "allowed?")
      assert_equal 4, extracted.dig("counts", "success")
      generated = run_cli.call("generalize", "--holdout-ratio", "0.25")

      assert_equal "predicate", generated.fetch("domain")
      assert_equal "candidates_generated", generated.fetch("status")
      assert_equal "finite_holdout_examples_only", generated.dig("holdout_evaluation", "scope")
      refute_equal "unknown", generated.dig("holdout_evaluation", "status")
      assert generated.fetch("candidates").all? { |candidate| candidate["normative_approved"] == false }

      assert SpecWorkflowCli.inferred_artifact(JSON.parse(File.read(state)))
      answer_out, answer_err, answer_status = Open3.capture3(
        "ruby", CLI, "ask", "--domain", "predicate", "--input", "[true,20]", "--question-kind", "business_norm", "--state", state
      )
      assert answer_status.success?, answer_err
      assert_equal "underspecified", JSON.parse(answer_out).fetch("status"), answer_out

      forged_state = File.join(dir, "forged-predicate-holdout-state.json")
      forged = JSON.parse(File.read(state))
      forged_artifact = forged.dig("stages", "generalize", "artifact")
      prediction = forged_artifact["holdout_evaluation"]["candidate_results"].first.dig("predictions", 0)
      prediction["predicted"] = !prediction.fetch("predicted")
      forged.dig("stages", "generalize")["status"] = "candidates_generated"
      forged.dig("stages", "generalize")["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(forged_artifact))
      File.write(forged_state, JSON.generate(forged))
      assert_nil SpecWorkflowCli.inferred_artifact(JSON.parse(File.read(forged_state)))
      forged_out, forged_err, forged_status = Open3.capture3(
        "ruby", CLI, "ask", "--domain", "predicate", "--input", "[true,20]", "--question-kind", "business_norm", "--state", forged_state
      )
      assert forged_status.success?, forged_err
      refute_equal "answerable_from_spec", JSON.parse(forged_out).fetch("status")
    end
  end

  def test_generalize_evaluates_affine_candidate_on_runtime_holdout
    Dir.mktmpdir("workflow-affine-holdout") do |dir|
      state = File.join(dir, "state.json")
      spec = File.join(dir, "affine_spec.rb")
      File.write(spec, <<~RUBY)
        class HoldoutAffine
          def self.total(quantity, fee) = 2 * quantity + fee + 1
        end
        RSpec.describe HoldoutAffine do
          it("first training point") { expect(HoldoutAffine.total(1, 2)).to eq(5) }
          it("second training point") { expect(HoldoutAffine.total(2, 1)).to eq(6) }
          it("third training point") { expect(HoldoutAffine.total(3, 2)).to eq(9) }
          it("held out point") { expect(HoldoutAffine.total(4, 3)).to eq(12) }
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end

      extracted = run_cli.call("extract", "--spec", spec, "--class", "HoldoutAffine", "--method", "total")
      assert_equal 4, extracted.dig("counts", "success")
      generated = run_cli.call("generalize", "--domain", "affine", "--holdout-ratio", "0.25")

      assert_equal "candidates_generated", generated.fetch("status")
      assert_equal "affine", generated.fetch("domain")
      assert_equal "finite_holdout_examples_only", generated.dig("holdout_evaluation", "scope")
      refute_equal "unknown", generated.dig("holdout_evaluation", "status")
      assert generated.fetch("candidates").all? { |candidate| candidate["normative_approved"] == false }
    end
  end

  def test_generalize_evaluates_truthy_return_predicate_on_runtime_holdout
    Dir.mktmpdir("workflow-truthy-holdout") do |dir|
      state = File.join(dir, "state.json")
      spec = File.join(dir, "truthy_spec.rb")
      File.write(spec, <<~RUBY)
        class HoldoutTruthy
          def self.lookup(key) = "value-\#{key}"
        end
        RSpec.describe HoldoutTruthy do
          it("one") { expect(HoldoutTruthy.lookup(1)).to be_truthy }
          it("two") { expect(HoldoutTruthy.lookup(2)).to be_truthy }
          it("three") { expect(HoldoutTruthy.lookup(3)).to be_truthy }
          it("four") { expect(HoldoutTruthy.lookup(4)).to be_truthy }
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end

      extracted = run_cli.call("extract", "--spec", spec, "--class", "HoldoutTruthy", "--method", "lookup")
      assert_equal 4, extracted.dig("counts", "success")
      generated = run_cli.call("generalize", "--domain", "truthy", "--holdout-ratio", "0.25")

      assert_equal "truthy", generated.fetch("domain")
      assert_equal "finite_holdout_examples_only", generated.dig("holdout_evaluation", "scope")
      assert_equal "matched_on_holdout", generated.dig("holdout_evaluation", "status")
      assert generated.fetch("candidates").all? { |candidate| candidate["normative_approved"] == false }
    end
  end

  def test_numeric_return_range_flows_through_generalize_and_subsumption
    Dir.mktmpdir("workflow-numeric-range") do |dir|
      state = File.join(dir, "state.json")
      spec = File.join(dir, "price_spec.rb")
      File.write(spec, <<~RUBY)
        class WorkflowFloatPrice
          def self.price(value) = value
        end
        RSpec.describe WorkflowFloatPrice do
          it "accepts a finite return inside the exclusive range" do
            expect(WorkflowFloatPrice.price(1.5)).to be_between(1.0, 2.0).exclusive
          end
          it "rejects the exclusive endpoint" do
            expect(WorkflowFloatPrice.price(2.0)).not_to be_between(1.0, 2.0).exclusive
          end
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end

      extracted = run_cli.call("extract", "--extended", "--spec", spec,
                               "--class", "WorkflowFloatPrice", "--method", "price")
      assert_equal 2, extracted.fetch("counts").fetch("extracted")
      assert_equal "unchanged", extracted.dig("runtime_probe", "runtime_environment_status"), extracted.inspect
      generated = run_cli.call("generalize")
      assert_equal "numeric_range", generated["domain"], generated.inspect
      assert_equal "rational_range_predicate", generated.fetch("candidate_family")
      assert_equal 2, generated.fetch("training_examples_checked").length
      assert_equal [1.5, 2.0], generated.fetch("training_examples_checked").map { |row| row.fetch("observed_return_value") }.sort
      proof = run_cli.call("subsumption", "--check")
      assert_equal "lean_checked", proof.fetch("status"), proof.fetch("stderr", "")
      assert_equal 2, proof.fetch("checked_assertions")
      assert_equal "training_example_consistency_only", proof.fetch("scope")
      observed_inside = run_cli.call("ask", "--question-kind", "point_observation",
                                     "--observed-target", "return_value_in_specified_range", "--input", "1.5")
      assert_equal "observed_for_this_input_only", observed_inside.fetch("status")
      assert_equal true, observed_inside.fetch("answer")
      assert_equal 1, observed_inside.fetch("evidence").length
      observed_exclusive_endpoint = run_cli.call("ask", "--question-kind", "point_observation",
                                                 "--observed-target", "return_value_in_specified_range", "--input", "2.0")
      assert_equal "observed_for_this_input_only", observed_exclusive_endpoint.fetch("status"), observed_exclusive_endpoint.inspect
      assert_equal false, observed_exclusive_endpoint.fetch("answer")
      unrecorded = run_cli.call("ask", "--question-kind", "point_observation",
                                "--observed-target", "return_value_in_specified_range", "--input", "1.7")
      assert_equal "unsupported", unrecorded.fetch("status")

      tampered = JSON.parse(File.read(state))
      artifact = tampered.dig("stages", "generalize", "artifact")
      artifact.fetch("candidates").first.fetch("range")["upper"] = [5, 2]
      tampered.dig("stages", "generalize")["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(artifact))
      File.write(state, JSON.generate(tampered))
      rejected = run_cli.call("subsumption", "--check")
      assert_equal "unsupported", rejected.fetch("status")
    end
  end

  def test_cli_help_lists_all_nine_resumable_stages_and_subcommands_execute
    out, err, st = Open3.capture3("ruby", CLI, "--help")
    assert st.success?, err
    %w[extract generalize subsumption distinguish correspond view ask diff reverify].each do |sub|
      assert_includes out, sub
    end

    %w[view subsumption distinguish diff reverify].each do |sub|
      so, se, sst = Open3.capture3("ruby", CLI, sub)
      assert sst.success?, "subcommand #{sub} failed: #{se}"
      parsed = JSON.parse(so)
      assert_kind_of Hash, parsed
      refute_equal "ready", parsed["status"], "subcommand #{sub} must not be a placeholder"
    end
  end

  def test_real_stages_and_resumable_state_via_state_path
    Dir.mktmpdir("spec-workflow-state") do |dir|
      state = File.join(dir, "workflow_state.json")

      out, err, st = Open3.capture3("ruby", CLI, "extract", "--domain", "discount", "--state", state)
      assert st.success?, err
      extract = JSON.parse(out)
      assert_equal "rails_formal_rspec_expectation_ir", extract["kind"]
      assert_operator extract.dig("counts", "success").to_i, :>=, 1
      assert File.file?(state), "extract must persist state"

      out, err, st = Open3.capture3("ruby", CLI, "generalize", "--domain", "discount", "--state", state)
      assert st.success?, err
      gen = JSON.parse(out)
      assert_equal "candidates_generated", gen["status"]
      assert_equal %w[discount_A_floor_after discount_B_floor_discount], gen["surviving_candidate_ids"].sort
      assert_empty gen["rejected_candidates"]

      out, err, st = Open3.capture3("ruby", CLI, "ask", "--domain", "discount", "--state", state, "--price", "101", "--rate", "10")
      assert st.success?, err
      ask = JSON.parse(out)
      assert_equal "underspecified", ask["status"]
      assert_equal [90, 91], ask["candidate_outputs"].map { |o| o["output"] }
      assert_includes ask["clarification_prompt_ja"], "90円と91円"

      # New process reloads saved generalize artifact from state for resumption.
      out, err, st = Open3.capture3("ruby", CLI, "ask", "--domain", "discount", "--state", state, "--price", "101", "--rate", "10")
      assert st.success?, err
      assert_equal "underspecified", JSON.parse(out)["status"]
      reloaded = JSON.parse(File.read(state, encoding: "utf-8"))
      assert_equal "discount", reloaded["domain"]
      assert reloaded["stages"].key?("extract")
      assert reloaded["stages"].key?("generalize")
      assert_operator reloaded["ask_history"].length, :>=, 2

      tampered_state = File.join(dir, "tampered-active-candidates.json")
      tampered_doc = JSON.parse(File.read(state, encoding: "utf-8"))
      tampered_doc["active_candidate_ids"] = ["discount_A_floor_after"]
      File.write(tampered_state, JSON.generate(tampered_doc))
      out, err, st = Open3.capture3("ruby", CLI, "ask", "--domain", "discount", "--state", tampered_state,
                                   "--price", "101", "--rate", "10")
      assert st.success?, err
      tampered_answer = JSON.parse(out)
      assert_equal "unsupported", tampered_answer.fetch("status")
      assert_empty Array(tampered_answer["candidate_outputs"])
      out, err, st = Open3.capture3("ruby", CLI, "distinguish", "--domain", "discount", "--state", tampered_state)
      assert st.success?, err
      assert_equal "no_candidates_to_distinguish", JSON.parse(out).fetch("status")

      # Re-verify from a stage invalidates downstream and re-run uses stored extract artifact.
      out, err, st = Open3.capture3("ruby", CLI, "reverify", "--state", state, "--from", "generalize")
      assert st.success?, err
      reverify = JSON.parse(out)
      assert_equal false, reverify["fresh"]
      assert_includes reverify["invalidated_stages"], "generalize"

      out, err, st = Open3.capture3("ruby", CLI, "generalize", "--domain", "discount", "--state", state)
      assert st.success?, err
      assert_equal "candidates_generated", JSON.parse(out)["status"]
      after_rerun = JSON.parse(File.read(state, encoding: "utf-8"))
      assert_equal "candidates_generated", after_rerun.dig("stages", "generalize", "status")
      refute_equal "invalidated", after_rerun.dig("stages", "generalize", "status")
    end
  end

  def test_subsumption_runs_lean_and_reports_theorems
    out, err, st = Open3.capture3(
      "ruby", CLI, "subsumption",
      "--file", "Rails/UnderspecifiedSemantics.lean",
      "--module", "Rails.UnderspecifiedSemantics",
      "--check"
    )
    assert st.success?, err
    parsed = JSON.parse(out)
    assert_equal "lean_checked", parsed["status"]
    assert_equal 0, parsed.dig("lean", "exit_code")
    assert_includes parsed["theorem_names"], "discount_candidates_differ_at_101_10"
    assert_includes parsed["theorem_names"], "discount_candidates_both_include_g1_training_example"
  end

  def test_pr_impact_requires_approval_for_spec_changes_and_blocks_auto_rewrite
    impl_only = S.analyze_pr_impact(impl_changed: true)
    assert_equal true, impl_only["allowed"]
    assert_equal "report_only_no_unilateral_merge_block", impl_only["ci_mode"]
    assert_includes impl_only["required_actions"], "reverify_impl_to_spec_correspondence_and_pbt"

    spec_no_approval = S.analyze_pr_impact(spec_changed: true)
    assert_equal false, spec_no_approval["allowed"]
    assert_includes spec_no_approval["blocked_reasons"], "spec_change_missing_independent_approval_history"

    spec_approved = S.analyze_pr_impact(
      spec_changed: true,
      spec_approval_record: { "approver" => "domain_owner", "approved_at" => "2026-12-17T00:00:00Z", "rationale" => "policy update" }
    )
    assert_equal true, spec_approved["allowed"]

    auto_rw = S.analyze_pr_impact(impl_changed: true, auto_rewrite_expectations_requested: true)
    assert_equal false, auto_rw["allowed"]
    assert_equal "rejected_auto_expectation_rewrite", auto_rw["status"]
  end

  def test_pure_consolidation_and_ci_integrity_rejects_forgery_empty_stale_and_unsupported
    cons = S.verify_pure_consolidation(
      before_controller_fn: ->(x) { x >= 0 && x <= 100_000 },
      before_model_fn: ->(x) { x >= 0 && x <= 100_000 },
      consolidated_pure_fn: ->(x) { NeutralAmountApprovalRule.approvable?(x) },
      upper_spec_fn: ->(x) { x >= 0 && x <= 100_000 },
      sample_inputs: [-1, 0, 1, 50_000, 100_000, 100_001],
      original_rspec_preserved: true
    )
    assert_equal true, cons["consolidation_verified"]

    bad_ci = S.audit_ci_integrity(
      "total_tests" => 0,
      "recorded_source_sha256" => "aaa",
      "current_source_sha256" => "bbb",
      "unsupported_count" => 2,
      "status" => "all_passed",
      "expected_evidence_sha256" => "111",
      "actual_evidence_sha256" => "222"
    )
    assert_equal false, bad_ci["integrity_ok"]
    assert_equal 4, bad_ci["violations"].length
  end

  def test_view_renders_unified_spec_deterministically_and_contract_graph_verified
    out1, err1, st1 = Open3.capture3("ruby", CLI, "view", "--domain", "discount")
    assert st1.success?, err1
    out2, err2, st2 = Open3.capture3("ruby", CLI, "view", "--domain", "discount")
    assert st2.success?, err2
    first = JSON.parse(out1)
    second = JSON.parse(out2)
    assert_equal first, second
    assert_equal 1, first["unified_spec_schema_version"]
    assert_equal "SPEC-DISCOUNT-FLOOR-01", first.dig("unified_spec", "spec_id")
    assert_equal "1.0.0", first.dig("unified_spec", "version")
    assert_equal [], first.dig("unified_spec", "db_changes")
    assert_equal [], first.dig("unified_spec", "external_side_effects")
    assert_includes first["human_short_text"], "SPEC-DISCOUNT-FLOOR-01 v1.0.0"
    assert_includes first["human_short_text"], "DB changes: none"
    assert_includes first.dig("state_transition", "markdown"), "evaluate_surviving_candidates"

    check = RailsFormal::SpecAnswerabilityGate.verify_unified_render(
      spec: first["unified_spec"],
      rendered: first["unified_render"]
    )
    assert_equal true, check["valid"], check["errors"].inspect
    assert_equal "verified", first.dig("contract_graph_report", "status")
    assert_equal true, first.dig("contract_graph_report", "valid")
    graph_edge = first.dig("contract_graph_report", "edges", 0)
    assert_equal "lean_checked", graph_edge.dig("implication_verification", "status")
    assert_equal 2, graph_edge.dig("implication_verification", "theorem_names").length
    assert_includes graph_edge.dig("implication_verification", "lean_source"), "theorem child_guarantee_implies_parent_conclusion"
    assert_includes first.dig("contract_graph_report", "contracts", 0, "guarantee"), " or "
    assert_equal Digest::SHA256.hexdigest(graph_edge.dig("implication_verification", "lean_source")),
                 graph_edge.dig("implication_verification", "source_sha256")
    assert_empty first.dig("contract_graph_report", "unlisted_side_effects")
    assert_includes first.dig("contract_graph_report", "reachable_paths"),
                    %w[discount_pricing_rule integer_floor_arithmetic_contract]
  end

  def test_replay_runs_a_validated_unified_spec_through_real_rails_and_records_freshness
    Dir.mktmpdir("spec-workflow-replay-") do |dir|
      rails_root = File.join(dir, "app")
      FileUtils.cp_r(File.join(REPO_ROOT, "test/fixtures/rails_demo/neutral_rails_consumer"), rails_root)
      impl_file = File.join(rails_root, "app/models/admin_policy.rb")
      File.write(impl_file, <<~RUBY)
        class AdminPolicy
          def self.allowed?(admin, _active)
            admin
          end
        end
      RUBY
      runtime_validation = {
        "kind" => "rails_formal_version_space_request",
        "expressions" => ["admin", "admin and active"],
        "rows" => [
          { "values" => { "admin" => false, "active" => true }, "result" => false },
          { "values" => { "admin" => true, "active" => true }, "result" => true }
        ],
        "runtime_arguments" => %w[admin active],
        "witness_adapter" => {
          "kind" => "active_record_create", "model" => "ApprovalRequest", "attribute_map" => {},
          "attributes" => { "tenant_key" => "one", "requester_id" => 1, "amount" => 10, "status" => "pending" }
        }
      }
      unified_spec = {
        "schema_version" => 1, "kind" => "rails_formal_unified_spec", "spec_id" => "SPEC-REPLAY-01",
        "version" => "1.0.0", "provenance" => { "kind" => "test_fixture", "source_id" => "approval-policy" },
        "applicability" => { "precondition" => "admin and active are Booleans" }, "exceptions" => [],
        "inputs" => { "admin" => { "type" => "boolean" }, "active" => { "type" => "boolean" } },
        "outputs" => { "allowed" => { "type" => "boolean" } }, "db_changes" => [],
        "external_side_effects" => [], "underspecified_regions" => [],
        "approval" => { "status" => "unapproved" }, "proof" => { "status" => "not_run", "scope" => [] },
        "execution" => { "status" => "not_run", "scope" => [] }, "runtime_validation" => runtime_validation
      }
      spec_path = File.join(dir, "spec.json")
      malformed_spec_path = File.join(dir, "malformed-spec.json")
      state_path = File.join(dir, "state.json")
      File.write(spec_path, JSON.generate(unified_spec))
      command = ["ruby", CLI, "replay", "--spec", spec_path, "--rails-root", rails_root,
        "--impl-file", impl_file, "--class", "AdminPolicy", "--method", "allowed?"]

      denied_out, denied_err, denied = Open3.capture3(*command)
      assert_equal 2, denied.exitstatus
      assert_empty denied_out
      assert_includes denied_err, "explicit --allow-execution"

      malformed_spec = Marshal.load(Marshal.dump(unified_spec))
      malformed_spec["runtime_validation"]["witness_adapter"]["attribute_map"] = { "amount" => "unknown" }
      File.write(malformed_spec_path, JSON.generate(malformed_spec))
      invalid_out, invalid_err, invalid = Open3.capture3(*command, "--allow-execution", "--spec", malformed_spec_path)
      assert_equal 2, invalid.exitstatus
      assert_empty invalid_out
      assert_includes invalid_err, "attribute_map"

      replay_env = {}
      z3 = portable_z3_executable
      replay_env["Z3_BIN"] = z3 if z3
      out, err, process = Open3.capture3(replay_env, *(command + ["--allow-execution", "--state", state_path]))
      report = JSON.parse(out)
      state = JSON.parse(File.read(state_path))

      assert_equal 0, process.exitstatus, err
      assert_equal "rails_formal_unified_spec_runtime_validation", report.fetch("kind")
      assert_equal "converged_for_supplied_candidates", report.fetch("status")
      assert_equal "observed", report.dig("runtime_report", "rounds", 0, "runtime_observation", "status")
      assert_equal "SPEC-REPLAY-01", report.fetch("spec_id")
      assert_match(/\A[0-9a-f]{64}\z/, report.fetch("unified_spec_sha256"))
      assert_equal "not_established", report.dig("semantic_binding", "status")
      assert_equal false, report.fetch("normative_approved")
      assert_equal "converged_for_supplied_candidates", state.dig("stages", "replay", "status")
      assert_equal File.realpath(impl_file), state.dig("digest_sources", "source_sha256")
      assert_equal File.realpath(spec_path), state.dig("digest_sources", "spec_sha256")
    end
  end

  def test_ask_proof_search_unknown_status_is_distinct_and_never_answerable
    out, err, st = Open3.capture3(
      "ruby", CLI, "ask", "--domain", "discount", "--price", "101", "--rate", "10",
      "--proof-search-status", "unknown"
    )
    assert st.success?, err
    parsed = JSON.parse(out)
    assert_equal "proof_search_unknown", parsed["status"]
    assert_equal "証明探索失敗(unknown)", parsed["status_label_ja"]
    assert_nil parsed["answer"]
    assert_empty parsed["candidate_outputs"]
    assert_equal false, RailsFormal::SpecAnswerabilityGate.answerable_response?(parsed)

    out, err, st = Open3.capture3(
      "ruby", CLI, "ask", "--domain", "discount", "--price", "101", "--rate", "10",
      "--proof-search-status", "proved"
    )
    assert st.success?, err
    assert_equal "underspecified", JSON.parse(out)["status"]
  end

  def test_ask_rejects_forged_correspondence_without_source_and_artifact_bindings
    Dir.mktmpdir("spec-workflow-freshness-unknown") do |dir|
      state = File.join(dir, "state.json")
      File.write(state, JSON.generate(
        "schema_version" => 1,
        "domain" => "discount",
        "active_candidate_ids" => ["discount_A_floor_after"],
        "stages" => {
          "correspond" => {
            "artifact" => { "diagnosis" => "correspondence_verified_within_declared_tcb" },
            "artifact_sha256" => "0" * 64
          }
        },
        "digests" => {}
      ))

      out, err, status = Open3.capture3(
        "ruby", CLI, "ask", "--state", state, "--domain", "discount",
        "--question-kind", "current_implementation", "--price", "101", "--rate", "10"
      )

      assert status.success?, err
      response = JSON.parse(out)
      assert_equal "unsupported", response.fetch("status")
      assert_nil response.fetch("answer")
      assert_empty response.fetch("candidate_outputs")
      refute response.key?("output_interval")
    end
  end

  def test_signed_approval_cli_accepts_ed25519_and_rejects_unsigned_forged_wrong_key_altered_and_stale
    Dir.mktmpdir("spec-workflow-signed-approval") do |dir|
      state = File.join(dir, "workflow_state.json")
      out, err, st = Open3.capture3("ruby", CLI, "extract", "--domain", "discount", "--state", state)
      assert st.success?, err
      out, err, st = Open3.capture3("ruby", CLI, "generalize", "--domain", "discount", "--state", state)
      assert st.success?, err
      assert_equal "candidates_generated", JSON.parse(out)["status"]

      state_doc = JSON.parse(File.read(state, encoding: "utf-8"))
      binding = RailsFormal::ApprovalCli.approval_binding(domain: "discount", state: state_doc)
      keypair = RailsFormal::ApprovalCli.generate_keypair
      other_keypair = RailsFormal::ApprovalCli.generate_keypair
      public_key_path = File.join(dir, "public.pem")
      wrong_public_key_path = File.join(dir, "wrong_public.pem")
      File.write(public_key_path, keypair["public_key_pem"], encoding: "utf-8")
      File.write(wrong_public_key_path, other_keypair["public_key_pem"], encoding: "utf-8")

      base_args = [
        "ask", "--domain", "discount", "--state", state,
        "--approve-example", '{"price":101,"rate":10}', "--approved-output", "90",
        "--decision-kind", "single_point_answer",
        "--approver", "domain_owner", "--approved-at", "2026-12-18T00:00:00Z",
        "--rationale", "Independent business approval"
      ]

      out, err, st = Open3.capture3("ruby", CLI, *base_args)
      assert st.success?, err
      unsigned = JSON.parse(out)
      assert_equal "approval_required", unsigned["status"]
      assert_equal false, unsigned["approval_verified"]

      record = RailsFormal::ApprovalCli.build_record(
        approver: "domain_owner",
        rationale: "Independent business approval",
        approved_at: "2026-12-18T00:00:00Z",
        decision_kind: "single_point_answer",
        domain: "discount",
        subject_binding: binding,
        approved_input: { "price" => 101, "rate" => 10 },
        approved_output: 90
      )
      signed = RailsFormal::ApprovalCli.sign_record(
        record, private_key: keypair["private_key"], key_id: "cli-test-key"
      )
      signed_path = File.join(dir, "signed.json")
      File.write(signed_path, JSON.generate(signed), encoding: "utf-8")

      # Forged signature.
      forged = JSON.parse(JSON.generate(signed))
      forged["signature"]["signature_hex"] = (forged["signature"]["signature_hex"].start_with?("0") ? "1" : "0") +
                                             forged["signature"]["signature_hex"][1..]
      forged_path = File.join(dir, "forged.json")
      File.write(forged_path, JSON.generate(forged), encoding: "utf-8")
      out, err, st = Open3.capture3("ruby", CLI, *base_args, "--approval-record", forged_path,
                                    "--approval-public-key", public_key_path)
      assert st.success?, err
      forged_result = JSON.parse(out)
      assert_equal "approval_rejected", forged_result["status"]
      assert_equal false, forged_result["approval_verified"]

      # Wrong key.
      out, err, st = Open3.capture3("ruby", CLI, *base_args, "--approval-record", signed_path,
                                    "--approval-public-key", wrong_public_key_path)
      assert st.success?, err
      wrong_key_result = JSON.parse(out)
      assert_equal "approval_rejected", wrong_key_result["status"]

      # Altered payload without re-signing.
      altered = JSON.parse(JSON.generate(signed))
      altered["approved_example"]["output"] = 91
      altered_path = File.join(dir, "altered.json")
      File.write(altered_path, JSON.generate(altered), encoding: "utf-8")
      out, err, st = Open3.capture3("ruby", CLI, *base_args, "--approval-record", altered_path,
                                    "--approval-public-key", public_key_path)
      assert st.success?, err
      assert_equal "approval_rejected", JSON.parse(out)["status"]

      # Stale evidence binding (signed for a different candidate set).
      stale_binding = binding.merge("active_candidate_ids" => ["discount_A_floor_after"])
      stale_record = RailsFormal::ApprovalCli.build_record(
        approver: "domain_owner",
        rationale: "Independent business approval",
        approved_at: "2026-12-18T00:00:00Z",
        decision_kind: "single_point_answer",
        domain: "discount",
        subject_binding: stale_binding,
        approved_input: { "price" => 101, "rate" => 10 },
        approved_output: 90
      )
      stale_signed = RailsFormal::ApprovalCli.sign_record(
        stale_record, private_key: keypair["private_key"], key_id: "cli-test-key"
      )
      stale_path = File.join(dir, "stale.json")
      File.write(stale_path, JSON.generate(stale_signed), encoding: "utf-8")
      out, err, st = Open3.capture3("ruby", CLI, *base_args, "--approval-record", stale_path,
                                    "--approval-public-key", public_key_path)
      assert st.success?, err
      stale_result = JSON.parse(out)
      assert_equal "approval_rejected", stale_result["status"]
      assert_includes stale_result["reason"], "stale or mismatched"

      # Valid externally signed approval.
      out, err, st = Open3.capture3("ruby", CLI, *base_args, "--approval-record", signed_path,
                                    "--approval-public-key", public_key_path)
      assert st.success?, err
      verified = JSON.parse(out)
      assert_equal "candidates_narrowed", verified["status"]
      assert_equal true, verified["approval_verified"]
      assert_equal ["discount_A_floor_after"], verified["surviving_candidate_ids"]
      assert_equal true, verified.dig("approval_record", "signature_verified")
      assert_equal "ed25519", verified.dig("approval_record", "external_signature", "scheme")
      assert_equal "cli-test-key", verified.dig("approval_record", "external_signature", "key_id")
      reloaded = JSON.parse(File.read(state, encoding: "utf-8"))
      assert_equal ["discount_A_floor_after"], reloaded["active_candidate_ids"]
      assert_equal 1, reloaded["approval_history"].length

      followup_out, followup_err, followup_status = Open3.capture3(
        "ruby", CLI, "ask", "--domain", "discount", "--state", state, "--question-kind", "business_norm",
        "--price", "101", "--rate", "10", "--approval-public-key", public_key_path
      )
      assert followup_status.success?, followup_err
      followup = JSON.parse(followup_out)
      assert_equal "underspecified", followup.fetch("status"), followup.inspect
      assert_equal ["discount_A_floor_after"], followup.fetch("candidate_outputs").map { |row| row.fetch("candidate_id") }

      distinguish_out, distinguish_err, distinguish_status = Open3.capture3(
        "ruby", CLI, "distinguish", "--domain", "discount", "--state", state,
        "--approval-public-key", public_key_path
      )
      assert distinguish_status.success?, distinguish_err
      assert_equal ["discount_A_floor_after"], JSON.parse(distinguish_out).fetch("surviving_candidate_ids")

      view_out, view_err, view_status = Open3.capture3(
        "ruby", CLI, "view", "--domain", "discount", "--state", state,
        "--approval-public-key", public_key_path
      )
      assert view_status.success?, view_err
      assert_equal ["discount_A_floor_after"], JSON.parse(view_out).fetch("surviving_candidate_ids")

      correspond_out, correspond_err, correspond_status = Open3.capture3(
        "ruby", CLI, "correspond", "--domain", "discount", "--state", state,
        "--approval-public-key", public_key_path, "--seed", "23", "--trials", "40"
      )
      assert correspond_status.success?, correspond_err
      correspondence = JSON.parse(correspond_out)
      assert_equal "correspondence_verified", correspondence.fetch("status"), correspondence.inspect
      assert_equal "discount_A_floor_after", correspondence.fetch("spec_candidate_id")

      forged_state = File.join(dir, "forged-narrowing.json")
      forged = JSON.parse(File.read(state, encoding: "utf-8"))
      forged["active_candidate_ids"] = ["discount_B_floor_discount"]
      forged.dig("narrowing")["surviving_candidate_ids"] = ["discount_B_floor_discount"]
      File.write(forged_state, JSON.generate(forged), encoding: "utf-8")
      forged_out, forged_err, forged_status = Open3.capture3(
        "ruby", CLI, "ask", "--domain", "discount", "--state", forged_state, "--question-kind", "business_norm",
        "--price", "101", "--rate", "10", "--approval-public-key", public_key_path
      )
      assert forged_status.success?, forged_err
      forged_answer = JSON.parse(forged_out)
      assert_equal "unsupported", forged_answer.fetch("status")
      assert_empty Array(forged_answer["candidate_outputs"])

      forged_correspond_out, forged_correspond_err, forged_correspond_status = Open3.capture3(
        "ruby", CLI, "correspond", "--domain", "discount", "--state", forged_state,
        "--approval-public-key", public_key_path
      )
      assert forged_correspond_status.success?, forged_correspond_err
      forged_correspondence = JSON.parse(forged_correspond_out)
      assert_equal "blocked_underspecified", forged_correspondence.fetch("status")
      assert_equal "specification_not_unique", forged_correspondence.fetch("diagnosis")
      assert_empty Array(forged_correspondence["surviving_candidate_ids"])
    end
  end

  def test_signed_general_rule_approval_reaches_business_norm_gate
    Dir.mktmpdir("spec-workflow-general-rule-approval") do |dir|
      state = File.join(dir, "workflow_state.json")
      _out, err, status = Open3.capture3("ruby", CLI, "extract", "--domain", "discount", "--state", state)
      assert status.success?, err
      _out, err, status = Open3.capture3("ruby", CLI, "generalize", "--domain", "discount", "--state", state)
      assert status.success?, err

      state_doc = JSON.parse(File.read(state, encoding: "utf-8"))
      binding = RailsFormal::ApprovalCli.approval_binding(domain: "discount", state: state_doc)
      keypair = RailsFormal::ApprovalCli.generate_keypair
      public_key_path = File.join(dir, "reviewer_public.pem")
      File.write(public_key_path, keypair.fetch("public_key_pem"), encoding: "utf-8")
      record = RailsFormal::ApprovalCli.build_record(
        approver: "domain_owner", rationale: "Approved general discount rounding rule",
        approved_at: "2026-12-18T00:00:00Z", decision_kind: "general_rule_approval",
        domain: "discount", subject_binding: binding,
        approved_rule_id: "discount_A_floor_after"
      )
      signed = RailsFormal::ApprovalCli.sign_record(record, private_key: keypair.fetch("private_key"), key_id: "general-rule-key")
      signed_path = File.join(dir, "general_rule_approval.json")
      File.write(signed_path, JSON.generate(signed), encoding: "utf-8")

      _out, err, status = Open3.capture3(
        "ruby", CLI, "ask", "--domain", "discount", "--state", state,
        "--decision-kind", "general_rule_approval", "--approved-rule-id", "discount_A_floor_after",
        "--approver", "domain_owner", "--rationale", "Approved general discount rounding rule",
        "--approval-record", signed_path, "--approval-public-key", public_key_path
      )
      assert status.success?, err

      output, err, status = Open3.capture3(
        "ruby", CLI, "ask", "--domain", "discount", "--state", state,
        "--question-kind", "business_norm", "--price", "101", "--rate", "10",
        "--approval-public-key", public_key_path
      )
      assert status.success?, err
      response = JSON.parse(output)
      assert_equal "answerable_from_spec", response.fetch("status"), response.inspect
      assert_equal 90, response.fetch("answer")
      assert_equal "discount_A_floor_after", response.fetch("surviving_candidate_ids").fetch(0)

      tampered_state = File.join(dir, "tampered_state.json")
      tampered_doc = JSON.parse(File.read(state, encoding: "utf-8"))
      tampered_doc.dig("stages", "generalize", "artifact", "candidates").first["formula"] = "price"
      File.write(tampered_state, JSON.generate(tampered_doc), encoding: "utf-8")
      output, err, status = Open3.capture3(
        "ruby", CLI, "ask", "--domain", "discount", "--state", tampered_state,
        "--question-kind", "business_norm", "--price", "101", "--rate", "10",
        "--approval-public-key", public_key_path
      )
      assert status.success?, err
      tampered_response = JSON.parse(output)
      assert_equal "underspecified", tampered_response.fetch("status"), tampered_response.inspect
      refute_equal "verified", tampered_response["normative_approval_status"]
    end
  end

  def test_minitest_assert_nil_workflow_generalizes_unapproved_nil_candidates
    Dir.mktmpdir("workflow-minitest-assert-nil") do |dir|
      state = File.join(dir, "state.json")
      test_path = File.join(dir, "nil_rule_test.rb")
      File.write(test_path, <<~RUBY)
        require "minitest/autorun"
        class NilMinitestRule
          def self.value(_input) = nil
        end
        class NilMinitestRuleTest < Minitest::Test
          def test_nil_one = assert_nil NilMinitestRule.value(1)
          def test_nil_two = assert_nil NilMinitestRule.value(2)
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end

      extracted = run_cli.call("extract", "--minitest", test_path, "--class", "NilMinitestRule",
                               "--method", "value", "--domain", "nil")
      assert_equal "minitest", extracted.fetch("framework")
      assert_equal 2, extracted.dig("counts", "success")
      assert_equal %w[assert_nil assert_nil],
                   extracted.fetch("expectations").map { |row| row.dig("matcher", "name") }

      generated = run_cli.call("generalize", "--domain", "nil")
      assert_equal "candidates_generated", generated.fetch("status"), generated.inspect
      assert_equal "nil", generated.fetch("domain")
      assert_equal false, generated.fetch("normative_approved")
      assert generated.fetch("candidates").all? { |candidate| candidate["normative_approved"] == false }

      asked = run_cli.call("ask", "--domain", "nil", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal "observed_for_this_input_only", asked.fetch("status"), asked.inspect
      assert_nil asked["answer"]
      refute_equal true, asked["normative_approved"]
    end
  end

  def test_minitest_assert_predicate_frozen_workflow_generalizes_unapproved_frozen_candidates
    Dir.mktmpdir("workflow-minitest-assert-frozen") do |dir|
      state = File.join(dir, "state.json")
      test_path = File.join(dir, "frozen_rule_test.rb")
      File.write(test_path, <<~RUBY)
        require "minitest/autorun"
        class FrozenMinitestRule
          def self.value(_input) = "ready".freeze
        end
        class FrozenMinitestRuleTest < Minitest::Test
          def test_frozen_one = assert_predicate FrozenMinitestRule.value(1), :frozen?
          def test_frozen_two = assert_predicate FrozenMinitestRule.value(2), :frozen?
        end
      RUBY
      run_cli = lambda do |*args|
        out, err, status = Open3.capture3("ruby", CLI, *args, "--state", state)
        assert status.success?, err
        JSON.parse(out)
      end

      extracted = run_cli.call("extract", "--minitest", test_path, "--class", "FrozenMinitestRule",
                               "--method", "value", "--domain", "frozen")
      assert_equal "minitest", extracted.fetch("framework")
      assert_equal 2, extracted.dig("counts", "success")
      assert extracted.fetch("expectations").all? do |row|
        row.dig("matcher", "name") == "assert_predicate" && row.dig("matcher", "operator") == "frozen?"
      end

      generated = run_cli.call("generalize", "--domain", "frozen")
      assert_equal "candidates_generated", generated.fetch("status"), generated.inspect
      assert_equal "frozen", generated.fetch("domain")
      assert_equal "frozen_predicate", generated.fetch("output_interpretation")
      assert_equal false, generated.fetch("normative_approved")
      assert generated.fetch("candidates").all? { |candidate| candidate["normative_approved"] == false }

      asked = run_cli.call("ask", "--domain", "frozen", "--input", "[1]", "--question-kind", "point_observation")
      assert_equal "observed_for_this_input_only", asked.fetch("status"), asked.inspect
      assert_equal true, asked["answer"]
      refute_equal true, asked["normative_approved"]
    end
  end

  def test_length_ambiguity_and_enum_ambiguity_distinguish_cli_expose_lean_checked_checks
    Dir.mktmpdir("workflow-descriptor-ambiguity") do |dir|
      state = File.join(dir, "state.json")
      length_candidates = File.join(dir, "length_candidates.json")
      File.write(length_candidates, JSON.pretty_generate([
        { "candidate_id" => "min2", "string_predicate" => { "op" => "minLength", "value" => 2 } },
        { "candidate_id" => "min1", "string_predicate" => { "op" => "minLength", "value" => 1 } }
      ]))
      out, err, status = Open3.capture3(
        "ruby", CLI, "distinguish", "--domain", "length", "--input", length_candidates,
        "--state", state
      )
      assert status.success?, err
      length_result = JSON.parse(out)
      assert_equal "ambiguous", length_result.fetch("status"), length_result.inspect
      assert_equal "all_strings_lean_checked", length_result.fetch("scope")
      assert_equal "a", length_result.fetch("witness_input")
      assert_equal "length", length_result.fetch("domain")
      assert_equal "string_predicate", length_result.fetch("check_family")
      assert_equal "lean_checked", length_result.dig("proof", "status")
      assert_empty length_result.dig("proof", "forbidden_axioms")

      enum_candidates = File.join(dir, "enum_candidates.json")
      File.write(enum_candidates, JSON.pretty_generate([
        { "candidate_id" => "enum_a",
          "enum_member" => { "op" => "enumMember", "values" => [1, 2, 2] } },
        { "candidate_id" => "enum_b",
          "enum_member" => { "op" => "enumMember", "values" => [2, 1] } }
      ]))
      out, err, status = Open3.capture3(
        "ruby", CLI, "distinguish", "--domain", "enum", "--input", enum_candidates,
        "--state", state
      )
      assert status.success?, err
      enum_result = JSON.parse(out)
      assert_equal "equivalent", enum_result.fetch("status"), enum_result.inspect
      assert_equal "all_values_lean_checked", enum_result.fetch("scope")
      assert_equal "enum", enum_result.fetch("domain")
      assert_equal "enum_members", enum_result.fetch("check_family")
      assert_equal "lean_checked", enum_result.dig("proof", "status")
      assert_equal ["enum_candidates_equivalent"], enum_result.dig("proof", "theorem_names")
      refute_includes enum_result.dig("proof", "axiom_dependencies").values.flatten, "sorryAx"

      malformed = File.join(dir, "malformed_candidates.json")
      File.write(malformed, JSON.pretty_generate([
        { "candidate_id" => "min2", "string_predicate" => { "op" => "minLength", "value" => 2 } },
        { "candidate_id" => "regex", "string_predicate" => { "op" => "matchesRegex", "arg" => ".*" } }
      ]))
      out, err, status = Open3.capture3(
        "ruby", CLI, "distinguish", "--domain", "length", "--input", malformed,
        "--state", state
      )
      assert status.success?, err
      unknown = JSON.parse(out)
      assert_equal "unknown", unknown.fetch("status"), unknown.inspect
      assert_equal "unsupported_or_unproved", unknown.fetch("scope")
      assert unknown.fetch("reason").is_a?(String) && !unknown.fetch("reason").empty?
    end
  end

  def test_or_not_string_ambiguity_distinguish_cli_exposes_lean_checked_results
    Dir.mktmpdir("workflow-or-not-ambiguity") do |dir|
      state = File.join(dir, "state.json")
      equivalent_path = File.join(dir, "equivalent_candidates.json")
      File.write(equivalent_path, JSON.pretty_generate([
        { "candidate_id" => "starts_a_or_contains_a",
          "op" => "or",
          "left" => { "op" => "startsWith", "arg" => "a" },
          "right" => { "op" => "contains", "arg" => "a" } },
        { "candidate_id" => "contains_a",
          "op" => "contains", "arg" => "a" }
      ]))
      out, err, status = Open3.capture3(
        "ruby", CLI, "distinguish", "--input", equivalent_path, "--state", state
      )
      assert status.success?, err
      equivalent = JSON.parse(out)
      assert_equal "equivalent", equivalent.fetch("status"), equivalent.inspect
      assert_equal "all_strings_lean_checked", equivalent.fetch("scope")
      assert_equal "string_predicate", equivalent.fetch("check_family")
      assert_equal "lean_checked", equivalent.dig("proof", "status")

      ambiguous_path = File.join(dir, "ambiguous_candidates.json")
      File.write(ambiguous_path, JSON.pretty_generate([
        { "candidate_id" => "not_starts_a",
          "string_predicate" => {
            "op" => "not",
            "arg" => { "op" => "startsWith", "arg" => "a" }
          } },
        { "candidate_id" => "starts_a",
          "string_predicate" => { "op" => "startsWith", "arg" => "a" } }
      ]))
      out, err, status = Open3.capture3(
        "ruby", CLI, "distinguish", "--input", ambiguous_path, "--state", state
      )
      assert status.success?, err
      ambiguous = JSON.parse(out)
      assert_equal "ambiguous", ambiguous.fetch("status"), ambiguous.inspect
      assert_equal "all_strings_lean_checked", ambiguous.fetch("scope")
      assert ambiguous.fetch("witness_input").is_a?(String)
      assert_equal "lean_checked", ambiguous.dig("proof", "status")

      malformed_path = File.join(dir, "malformed_or_candidates.json")
      File.write(malformed_path, JSON.pretty_generate([
        { "candidate_id" => "or_missing_right",
          "op" => "or",
          "left" => { "op" => "startsWith", "arg" => "a" } },
        { "candidate_id" => "starts_a",
          "string_predicate" => { "op" => "startsWith", "arg" => "a" } }
      ]))
      out, err, status = Open3.capture3(
        "ruby", CLI, "distinguish", "--input", malformed_path, "--state", state
      )
      assert status.success?, err
      unknown = JSON.parse(out)
      assert_equal "unknown", unknown.fetch("status"), unknown.inspect
      assert_equal "unsupported_or_unproved", unknown.fetch("scope")
    end
  end

  def test_ask_model_report_source_root_verifies_provenance_and_rejects_stale_or_tampered_evidence
    Dir.mktmpdir("workflow-model-provenance") do |dir|
      app = File.join(dir, "app")
      FileUtils.mkdir_p(File.join(app, "config"))
      example = File.join(REPO_ROOT, "rails_example")
      %w[Gemfile Gemfile.lock].each { |file| FileUtils.cp(File.join(example, file), app) }
      source_path = File.join(app, "config/environment.rb")
      File.write(source_path, "class Shipment; end\n")

      manifest = RailsFormal::RuntimeSourceManifest.build(app)
      tool = File.join(REPO_ROOT, "tools/replay_model_rules.rb")
      library = File.join(REPO_ROOT, "lib/rails_formal/active_record_rule_replay.rb")
      report = {
        "kind" => "active_record_application_replay",
        "status" => "matched_on_probes",
        "application_verification" => "incomplete",
        "models" => [{
          "model" => "Shipment",
          "kind" => "active_record_rule_replay",
          "status" => "matched_on_probes",
          "unsupported" => [],
          "baseline" => { "saved" => true, "rolled_back" => true },
          "column_types" => { "units" => "integer" },
          "rules" => [{ "attribute" => "units", "kind" => "numericality", "bounds" => { "greater_than" => 2 } }],
          "probes" => [{ "attribute" => "units", "input" => 3, "saved" => true, "rolled_back" => true }]
        }],
        "runtime_evidence_provenance" => {
          "tracked_source_scope" => ["Gemfile", "Gemfile.lock"] + RailsFormal::RuntimeSourceManifest::TRACKED_PATTERNS,
          "application_source_manifest" => manifest,
          "application_source_manifest_sha256" => Digest::SHA256.hexdigest(JSON.generate(manifest)),
          "runtime_dependency_manifest" => RailsFormal::RuntimeSourceManifest.dependency_manifest(app),
          "replay_tool_sha256" => Digest::SHA256.file(tool).hexdigest,
          "replay_library_sha256" => Digest::SHA256.file(library).hexdigest,
          "gemfile_lock_present" => true,
          "gemfile_lock_sha256" => Digest::SHA256.file(File.join(app, "Gemfile.lock")).hexdigest,
          "toolchain_reproducibility" => "lockfile_bound"
        }
      }
      report.fetch("runtime_evidence_provenance")["replay_report_payload_sha256"] =
        RailsFormal::RuntimeSourceManifest.report_payload_sha256(report)
      report_path = File.join(dir, "report.json")
      File.write(report_path, JSON.pretty_generate(report))

      ask = lambda do |path|
        Open3.capture3("ruby", CLI, "ask", "--model-report", path, "--model", "Shipment",
                       "--question-kind", "point_observation", "--input", '{"units":3}',
                       "--source-root", app)
      end

      out, err, status = ask.call(report_path)
      assert status.success?, err
      answer = JSON.parse(out)
      assert_equal "observed_for_this_input_only", answer.fetch("status"), answer.inspect
      assert_equal true, answer.fetch("answer")
      assert_equal "provenance_verified", answer.dig("provenance", "status")
      assert_equal "provenance_verified", answer.dig("source_provenance", "status")

      tampered = Marshal.load(Marshal.dump(report))
      tampered["status"] = "incomplete"
      tampered_path = File.join(dir, "tampered-report.json")
      File.write(tampered_path, JSON.pretty_generate(tampered))
      out, err, status = ask.call(tampered_path)
      refute status.success?, "tampered report must fail provenance verification"
      stale = JSON.parse(out)
      assert_equal "evidence_stale", stale.fetch("status")
      assert_nil stale["answer"]
      assert_includes stale.fetch("reason"), "model_report_provenance_stale"
      assert_equal "provenance_stale", stale.dig("provenance", "status")
      assert_includes stale.dig("provenance", "errors"), "replay report payload digest mismatch"

      File.write(source_path, "class Shipment; end # modified after replay\n")
      out, err, status = ask.call(report_path)
      refute status.success?, "modified tracked source must fail provenance verification"
      stale_source = JSON.parse(out)
      assert_equal "evidence_stale", stale_source.fetch("status")
      assert_nil stale_source["answer"]
      assert_includes stale_source.fetch("reason"), "model_report_provenance_stale"
      assert_includes stale_source.dig("provenance", "errors"), "application source manifest differs from current workspace"
    end
  end

  def test_review_bundle_cli_exports_unapproved_human_review_bundle
    Dir.mktmpdir("review-bundle-export") do |dir|
      report = {
        "kind" => "ruby_lemma_app_rule_recovery",
        "status" => "recovered_hypotheses",
        "normative_approved" => false,
        "capability_boundary_summary" => {
          "coverage_counts" => { "targets" => 2, "hypothesis_only_needs_review" => 1, "conflict_detected" => 1 },
          "unproved_boundaries" => ["runtime_equivalence_unproved", "human_review_required"]
        },
        "review_queue" => [
          { "target_id" => "spec/policy_spec.rb#Policy.allowed?", "status" => "hypothesis_only_needs_review",
            "reason" => "normative_approval_required", "witness_input" => [1] },
          { "target_id" => "spec/policy_spec.rb#Policy.denied?", "status" => "conflict_detected",
            "reason" => "conflict_detected" }
        ]
      }
      report_path = File.join(dir, "app_report.json")
      output_path = File.join(dir, "review_bundle.json")
      File.write(report_path, JSON.pretty_generate(report), encoding: "utf-8")

      out, err, status = Open3.capture3(
        "ruby", CLI, "review-bundle", "--app-report", report_path, "--output", output_path
      )
      assert status.success?, err
      bundle = JSON.parse(out)
      assert_equal bundle, JSON.parse(File.read(output_path, encoding: "utf-8"))
      assert_equal "specyomi_human_review_bundle", bundle.fetch("kind")
      assert_equal false, bundle.fetch("normative_approved")
      assert_equal true, bundle.fetch("requires_human_signature")
      parsed_report = JSON.parse(File.read(report_path, encoding: "utf-8"))
      assert_equal Digest::SHA256.hexdigest(JSON.generate(parsed_report)), bundle.fetch("report_sha256")
      assert_equal report["capability_boundary_summary"]["coverage_counts"], bundle.fetch("coverage_counts")
      assert_equal report["capability_boundary_summary"]["unproved_boundaries"], bundle.fetch("unproved_boundaries")
      items = bundle.fetch("review_items")
      assert_equal ["spec/policy_spec.rb#Policy.allowed?", "spec/policy_spec.rb#Policy.denied?"],
                   items.map { |item| item.fetch("target_id") }
      assert items.all? { |item| item.fetch("normative_approved") == false }
      assert_equal "requires_explicit_human_ed25519_approval", items.first.fetch("approval_cli_action")
      assert_equal [1], items.first.fetch("witness_input")
    end
  end

  def test_review_bundle_cli_verifies_signed_ed25519_human_approval
    Dir.mktmpdir("review-bundle-verify") do |dir|
      fixture = review_bundle_fixture(dir)
      out, err, status = Open3.capture3(
        "ruby", CLI, "review-bundle", "--verify",
        "--bundle", fixture.fetch(:bundle_path),
        "--approval", fixture.fetch(:approval_path),
        "--public-key", fixture.fetch(:public_key_path)
      )
      assert status.success?, err
      result = JSON.parse(out)
      assert_equal true, result.fetch("verified")
      assert_equal true, result.fetch("normative_approved")
      assert_equal "domain_owner", result.fetch("approver")
      assert_equal fixture.fetch(:target_id), result.fetch("target_id")
      assert_equal fixture.fetch(:bundle).fetch("report_sha256"), result.fetch("report_sha256")
    end
  end

  def test_review_bundle_cli_rejects_invalid_or_forged_approvals_with_exit_1
    Dir.mktmpdir("review-bundle-reject") do |dir|
      fixture = review_bundle_fixture(dir)
      verify = lambda do |bundle_path: fixture.fetch(:bundle_path), approval_path: fixture.fetch(:approval_path),
                           public_key_path: fixture.fetch(:public_key_path)|
        Open3.capture3(
          "ruby", CLI, "review-bundle", "--verify",
          "--bundle", bundle_path, "--approval", approval_path, "--public-key", public_key_path
        )
      end
      assert_rejected = lambda do |label, bundle_path: fixture.fetch(:bundle_path),
                                      approval_path: fixture.fetch(:approval_path),
                                      public_key_path: fixture.fetch(:public_key_path)|
        out, err, status = verify.call(
          bundle_path: bundle_path, approval_path: approval_path, public_key_path: public_key_path
        )
        assert_equal 1, status.exitstatus, "#{label}: stdout=#{out} stderr=#{err}"
        result = JSON.parse(out)
        assert_equal false, result.fetch("verified"), "#{label}: #{result.inspect}"
        assert_equal false, result.fetch("normative_approved"), "#{label}: #{result.inspect}"
        reason = result.fetch("reason")
        assert reason.is_a?(String) && !reason.empty?, "#{label}: #{result.inspect}"
        result
      end

      tampered_bundle = JSON.parse(JSON.generate(fixture.fetch(:bundle)))
      original_digest = tampered_bundle.fetch("report_sha256")
      tampered_bundle["report_sha256"] = (original_digest.start_with?("0") ? "1" : "0") + original_digest[1..]
      tampered_bundle_path = File.join(dir, "tampered_bundle.json")
      File.write(tampered_bundle_path, JSON.generate(tampered_bundle), encoding: "utf-8")
      assert_rejected.call("tampered report_sha256", bundle_path: tampered_bundle_path)

      assert_rejected.call("wrong public key", public_key_path: fixture.fetch(:wrong_public_key_path))

      %w[ci agent].each do |approver|
        approval_path = File.join(dir, "approval_#{approver}.json")
        File.write(approval_path, JSON.generate(fixture.fetch(:build_signed).call(approver: approver)),
                   encoding: "utf-8")
        result = assert_rejected.call("automated approver #{approver}", approval_path: approval_path)
        assert_includes result.fetch("reason"), "automated approver"
      end

      unknown_rule_path = File.join(dir, "approval_unknown_rule.json")
      File.write(
        unknown_rule_path,
        JSON.generate(fixture.fetch(:build_signed).call(approved_rule_id: "spec/policy_spec.rb#Policy.unknown?")),
        encoding: "utf-8"
      )
      result = assert_rejected.call("unknown approved_rule_id", approval_path: unknown_rule_path)
      assert_includes result.fetch("reason"), "approved_rule_id"

      unsigned = JSON.parse(JSON.generate(fixture.fetch(:approval)))
      unsigned.delete("signature")
      unsigned_path = File.join(dir, "approval_unsigned.json")
      File.write(unsigned_path, JSON.generate(unsigned), encoding: "utf-8")
      result = assert_rejected.call("unsigned approval", approval_path: unsigned_path)
      assert_includes result.fetch("reason"), "unsigned approval rejected"

      invalid_bundle_path = File.join(dir, "invalid_bundle.json")
      File.write(invalid_bundle_path, "{not valid json", encoding: "utf-8")
      result = assert_rejected.call("invalid JSON bundle", bundle_path: invalid_bundle_path)
      assert_includes result.fetch("reason"), "review bundle is not valid JSON"

      invalid_approval_path = File.join(dir, "invalid_approval.json")
      File.write(invalid_approval_path, "{not valid json", encoding: "utf-8")
      result = assert_rejected.call("invalid JSON approval", approval_path: invalid_approval_path)
      assert_includes result.fetch("reason"), "approval record is not valid JSON"
    end
  end

  def test_review_bundle_cli_rejects_invalid_arguments_with_exit_2
    Dir.mktmpdir("review-bundle-args") do |dir|
      report_path = File.join(dir, "app_report.json")
      File.write(report_path, JSON.generate("review_queue" => [], "capability_boundary_summary" => {}),
                 encoding: "utf-8")
      bundle_path = File.join(dir, "bundle.json")
      File.write(bundle_path, "{}", encoding: "utf-8")
      approval_path = File.join(dir, "approval.json")
      File.write(approval_path, "{}", encoding: "utf-8")
      public_key_path = File.join(dir, "public.pem")
      File.write(public_key_path, "not a key", encoding: "utf-8")

      cases = [
        ["missing --app-report", ["review-bundle"]],
        ["--verify with --app-report", ["review-bundle", "--verify", "--app-report", report_path,
                                        "--bundle", bundle_path, "--approval", approval_path,
                                        "--public-key", public_key_path]],
        ["export mode with --bundle", ["review-bundle", "--app-report", report_path, "--bundle", bundle_path]]
      ]
      cases.each do |label, args|
        out, err, status = Open3.capture3("ruby", CLI, *args)
        assert_equal 2, status.exitstatus, "#{label}: stdout=#{out} stderr=#{err}"
        assert_match(/spec_workflow:/, err, label)
      end
    end
  end

  def test_review_bundle_diff_cli_mode_and_invalid_inputs
    Dir.mktmpdir("review-bundle-diff-cli") do |dir|
      base_bundle = {
        "schema_version" => 1,
        "kind" => "specyomi_human_review_bundle",
        "normative_approved" => false,
        "requires_human_signature" => true,
        "report_sha256" => "a" * 64,
        "coverage_counts" => { "targets" => 1, "hypothesis_only_needs_review" => 1 },
        "unproved_boundaries" => ["human_review_required"],
        "review_items" => [
          { "target_id" => "spec/policy_spec.rb#Policy.allowed?",
            "status" => "hypothesis_only_needs_review",
            "reason" => "normative_approval_required",
            "normative_approved" => false }
        ]
      }
      previous_path = File.join(dir, "previous_bundle.json")
      current_path = File.join(dir, "current_bundle.json")
      File.write(previous_path, JSON.pretty_generate(base_bundle), encoding: "utf-8")
      File.write(current_path, JSON.pretty_generate(base_bundle), encoding: "utf-8")

      out, err, status = Open3.capture3(
        "ruby", CLI, "review-bundle", "--diff",
        "--previous-bundle", previous_path, "--bundle", current_path
      )
      assert status.success?, err
      identical = JSON.parse(out)
      assert_equal false, identical.fetch("prior_approvals_invalidated"), identical.inspect
      assert_equal false, identical.fetch("report_changed")
      assert_equal false, identical.fetch("normative_approved")
      assert_equal "specyomi_review_bundle_diff", identical.fetch("kind")

      changed_bundle = JSON.parse(JSON.generate(base_bundle))
      changed_bundle["report_sha256"] = "b" * 64
      changed_bundle.fetch("review_items") << {
        "target_id" => "spec/policy_spec.rb#Policy.denied?",
        "status" => "conflict_detected",
        "reason" => "conflict_detected",
        "normative_approved" => false
      }
      changed_path = File.join(dir, "changed_bundle.json")
      File.write(changed_path, JSON.pretty_generate(changed_bundle), encoding: "utf-8")
      out, err, status = Open3.capture3(
        "ruby", CLI, "review-bundle", "--diff",
        "--previous-bundle", previous_path, "--bundle", changed_path
      )
      assert status.success?, err
      changed = JSON.parse(out)
      assert_equal true, changed.fetch("prior_approvals_invalidated"), changed.inspect
      assert_equal true, changed.fetch("report_changed")
      assert_equal false, changed.fetch("normative_approved")
      assert_equal ["spec/policy_spec.rb#Policy.denied?"],
                   changed.fetch("added_items").map { |item| item.fetch("target_id") }

      invalid_json_path = File.join(dir, "invalid_bundle.json")
      File.write(invalid_json_path, "{not valid json", encoding: "utf-8")
      [[previous_path, invalid_json_path], [invalid_json_path, previous_path]].each do |previous, current|
        out, err, status = Open3.capture3(
          "ruby", CLI, "review-bundle", "--diff",
          "--previous-bundle", previous, "--bundle", current
        )
        assert_equal 1, status.exitstatus, "stdout=#{out} stderr=#{err}"
        rejected = JSON.parse(out)
        assert_equal false, rejected.fetch("valid")
        assert_equal false, rejected.fetch("normative_approved")
        assert rejected.fetch("reason").is_a?(String) && !rejected.fetch("reason").empty?
      end

      invalid_schema = JSON.parse(JSON.generate(base_bundle))
      invalid_schema["kind"] = "not_a_review_bundle"
      invalid_schema_path = File.join(dir, "invalid_schema_bundle.json")
      File.write(invalid_schema_path, JSON.pretty_generate(invalid_schema), encoding: "utf-8")
      out, err, status = Open3.capture3(
        "ruby", CLI, "review-bundle", "--diff",
        "--previous-bundle", previous_path, "--bundle", invalid_schema_path
      )
      assert_equal 1, status.exitstatus, "stdout=#{out} stderr=#{err}"
      rejected_schema = JSON.parse(out)
      assert_equal false, rejected_schema.fetch("valid")
      assert_equal false, rejected_schema.fetch("normative_approved")
      assert_includes rejected_schema.fetch("reason"), "kind or schema_version"

      report_path = File.join(dir, "app_report.json")
      File.write(report_path, JSON.generate("review_queue" => [], "capability_boundary_summary" => {}),
                 encoding: "utf-8")
      cases = [
        ["--diff with --verify", ["review-bundle", "--diff", "--verify",
                                  "--previous-bundle", previous_path, "--bundle", current_path]],
        ["--diff with --app-report", ["review-bundle", "--diff", "--app-report", report_path,
                                      "--previous-bundle", previous_path, "--bundle", current_path]],
        ["--diff missing --previous-bundle", ["review-bundle", "--diff", "--bundle", current_path]],
        ["--diff missing --bundle", ["review-bundle", "--diff", "--previous-bundle", previous_path]],
        ["--diff missing file", ["review-bundle", "--diff", "--previous-bundle",
                                 File.join(dir, "missing_bundle.json"), "--bundle", current_path]]
      ]
      cases.each do |label, args|
        out, err, status = Open3.capture3("ruby", CLI, *args)
        assert_equal 2, status.exitstatus, "#{label}: stdout=#{out} stderr=#{err}"
        assert_match(/spec_workflow:/, err, label)
      end
    end
  end

  def test_cross_capability_spec_workflow_end_to_end
    Dir.mktmpdir("cross-capability-e2e") do |dir|
      spec_path = File.join(dir, "vip_policy_spec.rb")
      workflow_state = File.join(dir, "workflow_state.json")
      File.write(spec_path, <<~RUBY)
        class CrossCapabilityVipPolicy
          def self.badge(code) = "VIP-\#{code}"
        end
        RSpec.describe CrossCapabilityVipPolicy do
          it("uses the VIP prefix for one") { expect(CrossCapabilityVipPolicy.badge(1)).to start_with("VIP-") }
          it("uses the VIP prefix for two") { expect(CrossCapabilityVipPolicy.badge(2)).to start_with("VIP-") }
        end
      RUBY
      out, err, status = Open3.capture3(
        "ruby", CLI, "extract", "--spec", spec_path,
        "--class", "CrossCapabilityVipPolicy", "--method", "badge", "--state", workflow_state
      )
      assert status.success?, err
      extracted = JSON.parse(out)
      assert_equal 2, extracted.dig("counts", "success")
      out, err, status = Open3.capture3(
        "ruby", CLI, "generalize", "--domain", "prefix", "--state", workflow_state
      )
      assert status.success?, err
      generated = JSON.parse(out)
      assert_equal "prefix", generated.fetch("domain")
      assert_equal "candidates_generated", generated.fetch("status"), generated.inspect

      ambiguity_path = File.join(dir, "vip_ambiguity_candidates.json")
      File.write(ambiguity_path, JSON.pretty_generate([
        { "candidate_id" => "eqConst_VIP_1",
          "string_predicate" => { "op" => "eqConst", "arg" => "VIP-1" } },
        { "candidate_id" => "and_eqConst_startsWith_VIP",
          "string_predicate" => {
            "op" => "and",
            "left" => { "op" => "eqConst", "arg" => "VIP-1" },
            "right" => { "op" => "startsWith", "arg" => "VIP-" }
          } }
      ]), encoding: "utf-8")
      out, err, status = Open3.capture3("ruby", CLI, "distinguish", "--input", ambiguity_path)
      assert status.success?, err
      ambiguity = JSON.parse(out)
      assert_equal "equivalent", ambiguity.fetch("status"), ambiguity.inspect
      assert_equal "all_strings_lean_checked", ambiguity.fetch("scope")
      assert_equal "lean_checked", ambiguity.dig("proof", "status")

      app = File.join(dir, "app")
      FileUtils.mkdir_p(File.join(app, "config"))
      example = File.join(REPO_ROOT, "rails_example")
      %w[Gemfile Gemfile.lock].each { |file| FileUtils.cp(File.join(example, file), app) }
      File.write(File.join(app, "config", "environment.rb"), "class Shipment; end\n", encoding: "utf-8")
      manifest = RailsFormal::RuntimeSourceManifest.build(app)
      replay_tool = File.join(REPO_ROOT, "tools", "replay_model_rules.rb")
      replay_library = File.join(REPO_ROOT, "lib", "rails_formal", "active_record_rule_replay.rb")
      replay_report = {
        "kind" => "active_record_application_replay",
        "status" => "matched_on_probes",
        "application_verification" => "incomplete",
        "models" => [],
        "runtime_evidence_provenance" => {
          "tracked_source_scope" => ["Gemfile", "Gemfile.lock"] + RailsFormal::RuntimeSourceManifest::TRACKED_PATTERNS,
          "application_source_manifest" => manifest,
          "application_source_manifest_sha256" => Digest::SHA256.hexdigest(JSON.generate(manifest)),
          "runtime_dependency_manifest" => RailsFormal::RuntimeSourceManifest.dependency_manifest(app),
          "replay_tool_sha256" => Digest::SHA256.file(replay_tool).hexdigest,
          "replay_library_sha256" => Digest::SHA256.file(replay_library).hexdigest,
          "gemfile_lock_present" => true,
          "gemfile_lock_sha256" => Digest::SHA256.file(File.join(app, "Gemfile.lock")).hexdigest,
          "toolchain_reproducibility" => "lockfile_bound"
        }
      }
      replay_report.fetch("runtime_evidence_provenance")["replay_report_payload_sha256"] =
        RailsFormal::RuntimeSourceManifest.report_payload_sha256(replay_report)
      replay_report_path = File.join(dir, "model_replay_report.json")
      File.write(replay_report_path, JSON.pretty_generate(replay_report), encoding: "utf-8")

      gate = RailsFormal::SpecAnswerabilityGate
      formula = { "ge" => [{ "var" => "x" }, { "int" => 0 }] }
      make_contract = lambda do |id|
        { "id" => id, "version" => "1.0.0", "precondition" => "(x >= 0)",
          "guarantee" => "(x >= 0)", "conclusion" => "(x >= 0)",
          "formal" => { "precondition" => formula, "guarantee" => formula, "conclusion" => formula },
          "db_changes" => [], "external_side_effects" => [] }
      end
      parent = make_contract.call("parent")
      child = make_contract.call("child")
      binding = {
        "evidence_path" => "model_replay_report.json",
        "evidence_sha256" => Digest::SHA256.file(replay_report_path).hexdigest,
        "framework" => "model_replay",
        "source_root" => "app",
        "source_sha256" => replay_report.dig("runtime_evidence_provenance", "application_source_manifest_sha256")
      }
      [parent, child].each { |contract| contract["evidence_binding"] = binding.dup }
      graph = {
        "schema_version" => gate::CONTRACT_GRAPH_SCHEMA_VERSION,
        "kind" => gate::CONTRACT_GRAPH_KIND,
        "root_id" => "parent",
        "formal_context" => { "variables" => { "x" => "Int" } },
        "contracts" => [parent, child],
        "edges" => [{ "parent" => "parent", "child" => "child",
                      "child_contract_sha256" => gate.contract_sha256(child),
                      "unresolved_dependencies" => [] }]
      }
      graph_path = File.join(dir, "contract_graph.json")
      File.write(graph_path, JSON.pretty_generate(graph), encoding: "utf-8")
      out, err, status = Open3.capture3(
        "ruby", CLI, "verify-contract-graph", "--input", graph_path,
        "--repo-root", dir, "--verify-evidence-integrity"
      )
      assert status.success?, err
      verified_graph = JSON.parse(out)
      assert_equal "verified", verified_graph.fetch("status"), verified_graph.inspect
      assert_equal true, verified_graph.fetch("valid")
      assert_equal "all_nodes_verifier_checked", verified_graph.fetch("evidence_binding_status")

      escaped_graph = JSON.parse(JSON.generate(graph))
      escaped_child = escaped_graph.fetch("contracts").find { |contract| contract["id"] == "child" }
      escaped_child.fetch("evidence_binding")["source_root"] = "../escape"
      escaped_graph.fetch("edges").first["child_contract_sha256"] = gate.contract_sha256(escaped_child)
      escaped_graph_path = File.join(dir, "escaped_contract_graph.json")
      File.write(escaped_graph_path, JSON.pretty_generate(escaped_graph), encoding: "utf-8")
      out, err, status = Open3.capture3(
        "ruby", CLI, "verify-contract-graph", "--input", escaped_graph_path,
        "--repo-root", dir, "--verify-evidence-integrity"
      )
      assert_equal 1, status.exitstatus, "stdout=#{out} stderr=#{err}"
      rejected_graph = JSON.parse(out)
      assert_equal "evidence_stale", rejected_graph.fetch("status"), rejected_graph.inspect
      assert_equal false, rejected_graph.fetch("valid")
      assert_includes rejected_graph.dig("evidence_verifier_results", "child", "errors"),
                      "source_root_outside_repo_root"
      assert_includes rejected_graph.fetch("stale_evidence_nodes"), "child"

      app_report = {
        "kind" => "ruby_lemma_app_rule_recovery",
        "status" => "recovered_hypotheses",
        "normative_approved" => false,
        "capability_boundary_summary" => {
          "coverage_counts" => { "targets" => 1, "hypothesis_only_needs_review" => 1 },
          "unproved_boundaries" => ["runtime_equivalence_unproved", "human_review_required"]
        },
        "review_queue" => [
          { "target_id" => "spec/vip_policy_spec.rb#CrossCapabilityVipPolicy.badge",
            "status" => "hypothesis_only_needs_review",
            "reason" => "normative_approval_required",
            "witness_input" => [1] }
        ]
      }
      app_report_path = File.join(dir, "app_report.json")
      bundle_path = File.join(dir, "review_bundle.json")
      File.write(app_report_path, JSON.pretty_generate(app_report), encoding: "utf-8")
      out, err, status = Open3.capture3(
        "ruby", CLI, "review-bundle", "--app-report", app_report_path, "--output", bundle_path
      )
      assert status.success?, err
      bundle = JSON.parse(out)
      assert_equal bundle, JSON.parse(File.read(bundle_path, encoding: "utf-8"))
      assert_equal false, bundle.fetch("normative_approved")
      assert_equal true, bundle.fetch("requires_human_signature")
      assert_equal "specyomi_human_review_bundle", bundle.fetch("kind")

      keypair = RailsFormal::ApprovalCli.generate_keypair
      public_key_path = File.join(dir, "reviewer_public.pem")
      File.write(public_key_path, keypair.fetch("public_key_pem"), encoding: "utf-8")
      target_id = bundle.fetch("review_items").first.fetch("target_id")
      record = RailsFormal::ApprovalCli.build_record(
        approver: "domain_owner",
        rationale: "Independent human review of recovered rule",
        approved_at: "2026-12-18T00:00:00Z",
        decision_kind: "general_rule_approval",
        domain: "discount",
        subject_binding: { "report_sha256" => bundle.fetch("report_sha256") },
        approved_rule_id: target_id
      )
      approval = RailsFormal::ApprovalCli.sign_record(
        record, private_key: keypair.fetch("private_key"), key_id: "review-bundle-key"
      )
      approval_path = File.join(dir, "approval.json")
      File.write(approval_path, JSON.generate(approval), encoding: "utf-8")
      out, err, status = Open3.capture3(
        "ruby", CLI, "review-bundle", "--verify",
        "--bundle", bundle_path, "--approval", approval_path, "--public-key", public_key_path
      )
      assert status.success?, err
      verified_bundle = JSON.parse(out)
      assert_equal true, verified_bundle.fetch("verified")
      assert_equal true, verified_bundle.fetch("normative_approved")
      assert_equal "domain_owner", verified_bundle.fetch("approver")
      assert_equal target_id, verified_bundle.fetch("target_id")
      assert_equal bundle.fetch("report_sha256"), verified_bundle.fetch("report_sha256")

      mutated_bundle = JSON.parse(JSON.generate(bundle))
      original_sha256 = mutated_bundle.fetch("report_sha256")
      mutated_bundle["report_sha256"] = Digest::SHA256.hexdigest("mutated:#{original_sha256}")
      added_target = "spec/vip_policy_spec.rb#CrossCapabilityVipPolicy.denied?"
      mutated_bundle.fetch("review_items") << {
        "target_id" => added_target,
        "status" => "hypothesis_only_needs_review",
        "reason" => "normative_approval_required",
        "normative_approved" => false,
        "approval_cli_action" => "requires_explicit_human_ed25519_approval"
      }
      mutated_bundle_path = File.join(dir, "mutated_review_bundle.json")
      File.write(mutated_bundle_path, JSON.pretty_generate(mutated_bundle), encoding: "utf-8")
      out, err, status = Open3.capture3(
        "ruby", CLI, "review-bundle", "--diff",
        "--previous-bundle", bundle_path, "--bundle", mutated_bundle_path
      )
      assert status.success?, err
      diff = JSON.parse(out)
      assert_equal true, diff.fetch("prior_approvals_invalidated"), diff.inspect
      assert_equal true, diff.fetch("report_changed")
      assert_equal false, diff.fetch("normative_approved")
      assert_equal [added_target], diff.fetch("added_items").map { |item| item.fetch("target_id") }

      out, err, status = Open3.capture3(
        "ruby", CLI, "review-bundle", "--verify",
        "--bundle", mutated_bundle_path, "--approval", approval_path, "--public-key", public_key_path
      )
      assert_equal 1, status.exitstatus, "stdout=#{out} stderr=#{err}"
      stale_approval = JSON.parse(out)
      assert_equal false, stale_approval.fetch("verified")
      assert_equal false, stale_approval.fetch("normative_approved")
      assert stale_approval.fetch("reason").is_a?(String) && !stale_approval.fetch("reason").empty?
    end
  end

  private

  def review_bundle_fixture(dir)
    report = {
      "kind" => "ruby_lemma_app_rule_recovery",
      "status" => "recovered_hypotheses",
      "normative_approved" => false,
      "capability_boundary_summary" => {
        "coverage_counts" => { "targets" => 1, "hypothesis_only_needs_review" => 1 },
        "unproved_boundaries" => ["human_review_required"]
      },
      "review_queue" => [
        { "target_id" => "spec/policy_spec.rb#Policy.allowed?", "status" => "hypothesis_only_needs_review",
          "reason" => "normative_approval_required", "witness_input" => [1] }
      ]
    }
    report_path = File.join(dir, "app_report.json")
    File.write(report_path, JSON.pretty_generate(report), encoding: "utf-8")
    bundle_path = File.join(dir, "review_bundle.json")
    _out, err, status = Open3.capture3(
      "ruby", CLI, "review-bundle", "--app-report", report_path, "--output", bundle_path
    )
    raise "failed to export review bundle: #{err}" unless status.success?

    bundle = JSON.parse(File.read(bundle_path, encoding: "utf-8"))
    keypair = RailsFormal::ApprovalCli.generate_keypair
    other_keypair = RailsFormal::ApprovalCli.generate_keypair
    public_key_path = File.join(dir, "reviewer_public.pem")
    wrong_public_key_path = File.join(dir, "wrong_public.pem")
    File.write(public_key_path, keypair.fetch("public_key_pem"), encoding: "utf-8")
    File.write(wrong_public_key_path, other_keypair.fetch("public_key_pem"), encoding: "utf-8")
    target_id = bundle.fetch("review_items").first.fetch("target_id")
    binding = { "report_sha256" => bundle.fetch("report_sha256") }
    build_signed = lambda do |approver: "domain_owner", approved_rule_id: target_id, subject_binding: binding|
      record = RailsFormal::ApprovalCli.build_record(
        approver: approver,
        rationale: "Independent human review of recovered rule",
        approved_at: "2026-12-18T00:00:00Z",
        decision_kind: "general_rule_approval",
        domain: "discount",
        subject_binding: subject_binding,
        approved_rule_id: approved_rule_id
      )
      RailsFormal::ApprovalCli.sign_record(
        record, private_key: keypair.fetch("private_key"), key_id: "review-bundle-key"
      )
    end
    approval = build_signed.call
    approval_path = File.join(dir, "approval.json")
    File.write(approval_path, JSON.generate(approval), encoding: "utf-8")
    {
      bundle: bundle, bundle_path: bundle_path, approval: approval, approval_path: approval_path,
      public_key_path: public_key_path, wrong_public_key_path: wrong_public_key_path,
      target_id: target_id, build_signed: build_signed
    }
  end

  def write_fake_command(dir, name, shell:, ruby:)
    if Gem.win_platform?
      script = File.join(dir, "#{name}_fake.rb")
      File.write(script, ruby)
      File.write(File.join(dir, "#{name}.cmd"),
        "@echo off\r\n\"#{RbConfig.ruby}\" \"#{script}\" %*\r\n")
    else
      path = File.join(dir, name)
      File.write(path, shell)
      FileUtils.chmod(0o755, path)
      path
    end
  end

  def portable_z3_executable
    configured = ENV["Z3_BIN"].to_s
    return configured unless configured.empty?
    return "z3" if system("z3", "--version", out: File::NULL, err: File::NULL)
    return nil unless Gem.win_platform?

    candidates = []
    ENV.fetch("PATH", "").split(File::PATH_SEPARATOR).each do |dir|
      %w[z3.exe z3].each do |name|
        path = File.join(dir, name)
        candidates << path if File.file?(path)
      end
    end
    home = ENV["USERPROFILE"] || ENV["HOME"]
    if home
      candidates.concat(Dir.glob(File.join(home, "tools", "z3", "*", "bin", "z3.exe").tr("\\", "/")).sort.reverse)
    end
    local = ENV["LOCALAPPDATA"]
    if local
      candidates.concat(Dir.glob(File.join(local, "Programs", "Python", "Python*", "bin", "z3.exe").tr("\\", "/")).sort.reverse)
      candidates.concat(Dir.glob(File.join(local, "Programs", "Python", "Python*", "Scripts", "z3.exe").tr("\\", "/")).sort.reverse)
    end
    candidates.uniq.find { |path| system(path, "--version", out: File::NULL, err: File::NULL) }
  end
end
