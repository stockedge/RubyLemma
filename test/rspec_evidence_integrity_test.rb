# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "tmpdir"
require_relative "../tools/verify_rspec_expectation_evidence"

class RspecEvidenceIntegrityTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  VALID_EVIDENCE = File.join(REPO_ROOT, "rails_formal", "evidence", "work1_rspec_expectation_ir.json")
  LEGACY_EVIDENCE = File.join(REPO_ROOT, "rails_formal", "evidence", "legacy", "work1_rspec_expectation_ir_pre_g0.json")
  MINITEST_EVIDENCE_PATH = File.join(REPO_ROOT, "test", "fixtures", "rspec_expectation_extractor", "ledger_account_minitest.rb")

  def verify_doc(doc)
    Dir.mktmpdir("g0-evidence-integrity") do |dir|
      path = File.join(dir, "evidence.json")
      File.write(path, JSON.pretty_generate(doc), encoding: "utf-8")
      return RSpecEvidenceVerifier.new(evidence_path: path, repo_root: REPO_ROOT).verify
    end
  end

  class << self
    def minitest_template
      @minitest_template ||= RailsFormal::RSpecExpectationExtractor.extract_minitest(
        test_path: MINITEST_EVIDENCE_PATH, repo_root: REPO_ROOT
      )
    end
  end

  def minitest_doc
    JSON.parse(JSON.generate(self.class.minitest_template))
  end

  def verify_minitest_doc(doc)
    Dir.mktmpdir("minitest-evidence-integrity") do |dir|
      path = File.join(dir, "evidence.json")
      File.write(path, JSON.pretty_generate(doc), encoding: "utf-8")
      return MinitestEvidenceVerifier.new(evidence_path: path, repo_root: REPO_ROOT).verify
    end
  end

  def recompute_minitest_trace_digest!(doc)
    trace_payload = doc.fetch("runtime_probe").fetch("trace_payload")
    digest = Digest::SHA256.hexdigest(JSON.pretty_generate(trace_payload))
    doc.fetch("runtime_probe")["trace_digest"] = digest
    doc.fetch("expectations").each do |exp|
      Array(exp["runtime_evidence"]).each do |ev|
        ev["trace_digest"] = digest if ev.is_a?(Hash)
      end
    end
    digest
  end

  def base_doc
    JSON.parse(File.read(VALID_EVIDENCE, encoding: "utf-8"))
  end

  def test_regenerated_work1_evidence_is_valid_and_legacy_is_rejected
    report = RSpecEvidenceVerifier.new(evidence_path: VALID_EVIDENCE, repo_root: REPO_ROOT).verify
    assert_equal true, report["valid"], "regenerated work1 evidence must validate: #{report['errors'].inspect}"
    assert_equal 7, report["checked_expectations"]

    out, _err, st = Open3.capture3("ruby", File.join(REPO_ROOT, "tools", "verify_rspec_expectation_evidence.rb"), "--evidence", VALID_EVIDENCE)
    assert st.success?, out

    legacy = RSpecEvidenceVerifier.new(evidence_path: LEGACY_EVIDENCE, repo_root: REPO_ROOT).verify
    assert_equal false, legacy["valid"], "pre-G0 evidence without runtime evidence fields must be isolated and rejected"
    assert_includes legacy["errors"].join(" "), "missing_runtime_evidence_field"
  end

  def test_rspec_verifier_requires_rspec_framework_discriminator
    missing_framework = base_doc.reject { |key, _value| key == "framework" }
    missing_report = verify_doc(missing_framework)
    assert_equal false, missing_report["valid"]
    assert_includes missing_report["errors"], "framework_mismatch"

    minitest_document = base_doc.merge("framework" => "minitest")
    minitest_report = verify_doc(minitest_document)
    assert_equal false, minitest_report["valid"]
    assert_includes minitest_report["errors"], "framework_mismatch"
  end

  def test_missing_runtime_events_for_success_are_rejected
    doc = base_doc
    target = doc.fetch("expectations").find { |e| e["execution_status"] == "passed" && e["extraction_status"] == "extracted" }
    target.delete("runtime_evidence")
    report = verify_doc(doc)
    assert_equal false, report["valid"]
    assert_includes report["errors"], "missing_runtime_evidence_field:#{target['expectation_id']}"
    assert_includes report["errors"], "success_without_runtime_evidence:#{target['expectation_id']}"
  end

  def test_tampered_expected_value_is_rejected_against_source_static_extraction
    doc = base_doc
    target = doc.fetch("expectations").find { |e| e["expected_value"] == true }
    target["expected_value"] = false
    report = verify_doc(doc)
    assert_equal false, report["valid"]
    assert_includes report["errors"], "tampered_expected_value:#{target['expectation_id']}"
  end

  def test_different_sha_and_tampered_trace_digest_are_rejected
    doc = base_doc
    doc["revision"] = "0" * 40
    report = verify_doc(doc)
    assert_equal false, report["valid"]
    assert_includes report["errors"], "revision_mismatch"
    assert_includes report["errors"].join(" "), "evidence_revision_mismatch"

    doc2 = base_doc
    doc2.fetch("expectations").first.fetch("runtime_evidence").first["trace_digest"] = "f" * 64
    report2 = verify_doc(doc2)
    assert_equal false, report2["valid"]
    assert_includes report2["errors"].join(" "), "evidence_trace_digest_mismatch"
  end

  def test_zero_item_evidence_and_count_tampering_are_rejected
    doc = base_doc
    doc["expectations"] = []
    doc["examples"] = []
    doc["counts"] = doc["counts"].transform_values { |_v| 0 }
    report = verify_doc(doc)
    assert_equal false, report["valid"]
    assert_includes report["errors"], "zero_expectations"
    assert_includes report["errors"], "zero_examples"

    doc2 = base_doc
    doc2["counts"]["success"] += 1
    report2 = verify_doc(doc2)
    assert_equal false, report2["valid"]
    assert_includes report2["errors"], "count_mismatch:success"
  end

  def test_runtime_call_aggregate_outcome_must_match_trace_ordinal
    verifier = RSpecEvidenceVerifier.new(evidence_path: VALID_EVIDENCE, repo_root: REPO_ROOT)
    call = {
      "call_site" => { "file" => "external/aggregate_spec.rb", "line" => 7 },
      "iteration" => 2,
      "verb" => "to",
      "matcher_class" => "RSpec::Matchers::BuiltIn::Eq",
      "outcome" => "failed",
      "aggregated_failure" => true,
      "returned" => nil,
      "exception" => nil
    }
    trace = { "observer_complete" => true, "examples" => [{ "expectation_calls" => [call] }] }
    evidence = {
      "call_site" => call["call_site"],
      "runtime_call_ordinal" => 2,
      "verb" => call["verb"],
      "matcher_class" => call["matcher_class"],
      "outcome" => call["outcome"],
      "aggregated_failure" => call["aggregated_failure"],
      "returned" => call["returned"],
      "exception" => call["exception"]
    }

    assert verifier.send(:runtime_call_event_in_trace?, trace, evidence, evidence["call_site"])
    tampered = evidence.merge("aggregated_failure" => false, "outcome" => "passed")
    refute verifier.send(:runtime_call_event_in_trace?, trace, tampered, tampered["call_site"])
  end

  def test_aggregate_failure_evidence_is_bound_to_saved_runtime_trace
    Dir.mktmpdir("aggregate-evidence") do |dir|
      spec_path = File.join(dir, "aggregate_spec.rb")
      File.write(spec_path, <<~RUBY, encoding: "utf-8")
        RSpec.describe "aggregate evidence" do
          it "retains individual outcomes" do
            aggregate_failures do
              expect(2).to eq(3)
              expect(4).to eq(5)
              expect(6).to eq(6)
            end
          end
        end
      RUBY
      result = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec_path, target_class: "", target_method: "", repo_root: REPO_ROOT
      )
      refute_includes JSON.generate(result.dig("runtime_probe", "trace_payload")), dir
      evidence_path = File.join(dir, "evidence.json")
      File.write(evidence_path, JSON.pretty_generate(result), encoding: "utf-8")
      verifier = RSpecEvidenceVerifier.new(evidence_path: evidence_path, repo_root: REPO_ROOT)
      valid = verifier.verify
      assert_equal true, valid["valid"], valid["errors"].inspect
      aggregate_flags = result.fetch("expectations").map do |expectation|
        expectation.dig("runtime_evidence", 0, "aggregated_failure")
      end
      assert_equal [true, true, false], aggregate_flags

      tampered = JSON.parse(JSON.generate(result))
      failed_event = tampered.fetch("expectations").first.fetch("runtime_evidence").first
      failed_event["aggregated_failure"] = false
      failed_event["outcome"] = "passed"
      File.write(evidence_path, JSON.pretty_generate(tampered), encoding: "utf-8")
      rejected = verifier.verify
      assert_equal false, rejected["valid"]
      assert rejected["errors"].any? { |error| error.start_with?("evidence_runtime_call_not_bound_to_trace:") }
    end
  end

  def with_fresh_rspec_evidence
    Dir.mktmpdir("rspec-trace-tamper") do |dir|
      spec_path = File.join(dir, "trace_tamper_spec.rb")
      File.write(spec_path, <<~RUBY, encoding: "utf-8")
        RSpec.describe "trace tamper" do
          it "passes" do
            expect(1).to eq(1)
          end
        end
      RUBY
      doc = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec_path, target_class: "", target_method: "", repo_root: REPO_ROOT
      )
      evidence_path = File.join(dir, "evidence.json")
      File.write(evidence_path, JSON.pretty_generate(doc), encoding: "utf-8")
      verifier = RSpecEvidenceVerifier.new(evidence_path: evidence_path, repo_root: REPO_ROOT)
      baseline = verifier.verify
      assert_equal true, baseline["valid"], baseline["errors"].inspect
      yield doc, verifier, evidence_path
    end
  end

  def test_rspec_verifier_rejects_tampered_outcome_even_with_untouched_trace_digest
    with_fresh_rspec_evidence do |doc, verifier, evidence_path|
      tampered = JSON.parse(JSON.generate(doc))
      target = tampered.fetch("expectations").first
      event = target.fetch("runtime_evidence").first
      assert_equal "passed", event["outcome"]
      assert_equal doc.dig("runtime_probe", "trace_digest"), event["trace_digest"]
      event["outcome"] = "failed"
      assert_equal doc.dig("runtime_probe", "trace_digest"), event["trace_digest"]
      File.write(evidence_path, JSON.pretty_generate(tampered), encoding: "utf-8")
      report = verifier.verify
      assert_equal false, report["valid"]
      assert_includes report["errors"], "evidence_runtime_call_not_bound_to_trace:#{target['expectation_id']}"
      refute_includes report["errors"], "runtime_trace_payload_digest_mismatch"
    end
  end

  def test_rspec_verifier_rejects_tampered_runtime_call_ordinal_even_with_untouched_trace_digest
    with_fresh_rspec_evidence do |doc, verifier, evidence_path|
      tampered = JSON.parse(JSON.generate(doc))
      target = tampered.fetch("expectations").first
      event = target.fetch("runtime_evidence").first
      assert_equal 1, event["runtime_call_ordinal"]
      assert_equal doc.dig("runtime_probe", "trace_digest"), event["trace_digest"]
      event["runtime_call_ordinal"] = 999
      assert_equal doc.dig("runtime_probe", "trace_digest"), event["trace_digest"]
      File.write(evidence_path, JSON.pretty_generate(tampered), encoding: "utf-8")
      report = verifier.verify
      assert_equal false, report["valid"]
      assert_includes report["errors"], "evidence_runtime_call_not_bound_to_trace:#{target['expectation_id']}"
      refute_includes report["errors"], "runtime_trace_payload_digest_mismatch"
    end
  end

  def test_rspec_verifier_rejects_tampered_matcher_class_even_with_untouched_trace_digest
    with_fresh_rspec_evidence do |doc, verifier, evidence_path|
      tampered = JSON.parse(JSON.generate(doc))
      target = tampered.fetch("expectations").first
      event = target.fetch("runtime_evidence").first
      assert_equal "RSpec::Matchers::BuiltIn::Eq", event["matcher_class"]
      assert_equal doc.dig("runtime_probe", "trace_digest"), event["trace_digest"]
      event["matcher_class"] = "RSpec::Matchers::BuiltIn::Be"
      assert_equal doc.dig("runtime_probe", "trace_digest"), event["trace_digest"]
      File.write(evidence_path, JSON.pretty_generate(tampered), encoding: "utf-8")
      report = verifier.verify
      assert_equal false, report["valid"]
      assert_includes report["errors"], "evidence_runtime_call_not_bound_to_trace:#{target['expectation_id']}"
      refute_includes report["errors"], "runtime_trace_payload_digest_mismatch"
    end
  end

  def test_minitest_verifier_accepts_fresh_extract_minitest_report
    report = verify_minitest_doc(minitest_doc)
    assert_equal true, report["valid"], report["errors"].inspect
    assert_equal 4, report["checked_expectations"]
  end

  def test_minitest_verifier_rejects_rspec_framework
    doc = minitest_doc
    doc["framework"] = "rspec"
    report = verify_minitest_doc(doc)
    assert_equal false, report["valid"]
    assert_includes report["errors"], "framework_mismatch"
  end

  def test_minitest_verifier_rejects_tampered_static_fields
    doc = minitest_doc
    target = doc.fetch("expectations").find do |exp|
      exp["extraction_status"] == "extracted" && exp["expected_value_source"] == "static_source"
    end
    refute_nil target
    target["expected_value"] = target["expected_value"].is_a?(Integer) ? target["expected_value"] + 1 : "tampered"
    report = verify_minitest_doc(doc)
    assert_equal false, report["valid"]
    assert_includes report["errors"], "tampered_expected_value:#{target['expectation_id']}"

    doc2 = minitest_doc
    matcher_target = doc2.fetch("expectations").first
    matcher_target.fetch("matcher")["name"] = "refute_equal"
    report2 = verify_minitest_doc(doc2)
    assert_equal false, report2["valid"]
    assert_includes report2["errors"], "tampered_matcher:#{matcher_target['expectation_id']}"

    doc3 = minitest_doc
    location_target = doc3.fetch("expectations").first
    location_target.fetch("source_location")["line"] += 1
    report3 = verify_minitest_doc(doc3)
    assert_equal false, report3["valid"]
    assert_includes report3["errors"], "tampered_source_location:#{location_target['expectation_id']}"
  end

  def test_minitest_verifier_requires_runtime_evidence_for_passed_claims
    doc = minitest_doc
    target = doc.fetch("expectations").find { |exp| exp["execution_status"] == "passed" }
    refute_nil target
    target.delete("runtime_evidence")
    report = verify_minitest_doc(doc)
    assert_equal false, report["valid"]
    assert_includes report["errors"], "missing_runtime_evidence_field:#{target['expectation_id']}"
    assert_includes report["errors"], "success_without_runtime_evidence:#{target['expectation_id']}"
  end

  def test_minitest_verifier_rejects_tampered_trace_digest_and_payload
    doc = minitest_doc
    doc.fetch("runtime_probe")["trace_digest"] = "f" * 64
    report = verify_minitest_doc(doc)
    assert_equal false, report["valid"]
    assert_includes report["errors"], "runtime_trace_payload_digest_mismatch"
    assert report["errors"].any? { |error| error.start_with?("evidence_trace_digest_mismatch:") }

    doc2 = minitest_doc
    doc2.dig("runtime_probe", "trace_payload", "assertions", 0)["outcome"] = "failed"
    report2 = verify_minitest_doc(doc2)
    assert_equal false, report2["valid"]
    assert_includes report2["errors"], "runtime_trace_payload_digest_mismatch"
  end

  def test_minitest_verifier_rejects_tampered_source_digest
    doc = minitest_doc
    doc["source_digest"] = "0" * 64
    report = verify_minitest_doc(doc)
    assert_equal false, report["valid"]
    assert_includes report["errors"], "source_digest_mismatch"
    assert_includes report["errors"], "source_digest_after_runtime_mismatch"
  end

  def test_minitest_verifier_rejects_count_mismatch
    doc = minitest_doc
    doc["counts"]["success"] += 1
    report = verify_minitest_doc(doc)
    assert_equal false, report["valid"]
    assert_includes report["errors"], "count_mismatch:success"
  end

  def test_minitest_verifier_requires_one_to_one_trace_rebinding
    doc = minitest_doc
    report = verify_minitest_doc(doc)
    assert_equal true, report["valid"], report["errors"].inspect
    refute report["errors"].any? { |error| error.include?("not_bound_to_trace") }
    assertions = doc.dig("runtime_probe", "trace_payload", "assertions")
    evidence_events = doc.fetch("expectations").flat_map { |exp| Array(exp["runtime_evidence"]) }
    assert_equal 4, assertions.length
    assert_equal assertions.length, evidence_events.length
    assert evidence_events.all? { |event| event["trace_digest"] == doc.dig("runtime_probe", "trace_digest") }
  end

  def test_minitest_verifier_rejects_tampered_observed_value_event
    doc = minitest_doc
    target = doc.fetch("expectations").find { |exp| exp["execution_status"] == "passed" && exp["extraction_status"] == "extracted" }
    refute_nil target
    event = target.fetch("runtime_evidence").first
    assert_equal true, event["target_serializable"]
    event["observed_value"] = 999_999
    report = verify_minitest_doc(doc)
    assert_equal false, report["valid"]
    assert_includes report["errors"], "evidence_runtime_event_not_bound_to_trace:#{target['expectation_id']}"
  end

  def test_minitest_verifier_rejects_tampered_outcome_event
    doc = minitest_doc
    target = doc.fetch("expectations").find { |exp| exp["execution_status"] == "passed" && exp["extraction_status"] == "extracted" }
    refute_nil target
    event = target.fetch("runtime_evidence").first
    event["outcome"] = event["outcome"] == "passed" ? "failed" : "passed"
    report = verify_minitest_doc(doc)
    assert_equal false, report["valid"]
    assert_includes report["errors"], "evidence_runtime_event_not_bound_to_trace:#{target['expectation_id']}"
  end

  def test_minitest_verifier_rejects_duplicate_trace_claim
    doc = minitest_doc
    exps = doc.fetch("expectations").select do |exp|
      exp["execution_status"] == "passed" && exp["extraction_status"] == "extracted" && exp["hypothesis_only"] != true
    end
    first = exps[0]
    second = exps[1]
    refute_nil first
    refute_nil second
    first_event = first.fetch("runtime_evidence").first
    duplicate_event = JSON.parse(JSON.generate(first_event))
    duplicate_event["execution_id"] = "#{second['expectation_id']}:duplicate-claim"
    duplicate_event["expectation_id"] = second["expectation_id"]
    duplicate_event["syntax_node"] = {
      "id" => second["expectation_id"],
      "location" => second["source_location"]
    }
    second["runtime_evidence"] = [duplicate_event]
    second["observed_value"] = first_event["observed_value"]
    second["runtime_expected_value"] = first_event["expected_argument"]
    second["runtime_expected_value_status"] = "observed"
    recompute_minitest_trace_digest!(doc)

    report = verify_minitest_doc(doc)
    assert_equal false, report["valid"]
    assert_includes report["errors"], "evidence_runtime_event_not_bound_to_trace:#{second['expectation_id']}"
  end

  def test_minitest_verifier_rejects_stripped_trace_payload_for_passed_expectation
    doc = minitest_doc
    target = doc.fetch("expectations").find do |exp|
      exp["execution_status"] == "passed" && exp["extraction_status"] == "extracted" && exp["hypothesis_only"] != true
    end
    refute_nil target
    doc.fetch("runtime_probe").delete("trace_payload")
    report = verify_minitest_doc(doc)
    assert_equal false, report["valid"]
    assert_includes report["errors"], "missing_trace_payload_for_passed_expectation:#{target['expectation_id']}"
  end

  def test_minitest_verifier_rejects_incomplete_trace_payload_observer
    doc = minitest_doc
    trace_payload = doc.dig("runtime_probe", "trace_payload")
    trace_payload["observer_complete"] = false
    recompute_minitest_trace_digest!(doc)
    report = verify_minitest_doc(doc)
    assert_equal false, report["valid"]
    assert_includes report["errors"], "trace_payload_observer_incomplete"
    refute_includes report["errors"], "runtime_trace_payload_digest_mismatch"
  end

  def test_minitest_verifier_cli_supports_framework_selection_and_rejects_tampering
    Dir.mktmpdir("minitest-cli-evidence") do |dir|
      script = File.join(REPO_ROOT, "tools", "verify_rspec_expectation_evidence.rb")
      valid_path = File.join(dir, "valid.json")
      File.write(valid_path, JSON.pretty_generate(minitest_doc), encoding: "utf-8")
      out, err, st = Open3.capture3("ruby", script, "--evidence", valid_path, "--framework", "minitest")
      assert st.success?, "#{out}\n#{err}"

      tampered = minitest_doc
      target = tampered.fetch("expectations").first
      target["expected_value"] = 999_999
      tampered_path = File.join(dir, "tampered.json")
      File.write(tampered_path, JSON.pretty_generate(tampered), encoding: "utf-8")
      out2, _err2, st2 = Open3.capture3("ruby", script, "--evidence", tampered_path, "--framework", "minitest")
      refute st2.success?
      assert_equal 1, st2.exitstatus
      parsed = JSON.parse(out2)
      assert_includes parsed["errors"], "tampered_expected_value:#{target['expectation_id']}"

      _out3, _err3, st3 = Open3.capture3("ruby", script, "--evidence", valid_path, "--framework", "unknown")
      assert_equal 1, st3.exitstatus
    end
  end

  def test_restricted_prism_static_extraction_differential_model
    Dir.mktmpdir("w164-prism-static") do |dir|
      spec_path = File.join(dir, "restricted_static_spec.rb")
      File.write(spec_path, <<~RUBY, encoding: "utf-8")
        RSpec.describe "W164 restricted static subset" do
          it "extracts supported literal nodes" do
            expect(Foo.bar(1)).to eq(2)
            expect(Foo.bar(1)).not_to eq(3)
          end

          it "keeps unsupported nodes unextracted" do
            expect(Foo.bar(1)).to custom_matcher
            expect(Foo.bar(x)).to eq(2)
          end
        end
      RUBY
      rspec_static = RailsFormal::RSpecExpectationExtractor.extract_static(
        spec_path: spec_path, revision: "W164-test"
      )
      assert_equal true, rspec_static["parse_ok"]
      rspec_expectations = rspec_static.fetch("examples").flat_map { |example| example.fetch("expects") }
      assert_equal 4, rspec_expectations.length

      positive_eq, negative_eq, unknown_matcher, dynamic_subject = rspec_expectations
      [positive_eq, negative_eq].each do |expectation|
        assert_equal "extracted", expectation["extraction_status"]
        assert_equal "eq", expectation.dig("matcher", "name")
        assert_equal "Foo", expectation.dig("operation", "receiver")
        assert_equal "bar", expectation.dig("operation", "method")
      end
      assert_equal "to", positive_eq.dig("matcher", "polarity")
      assert_equal 2, positive_eq["expected_value"]
      assert_equal "not_to", negative_eq.dig("matcher", "polarity")
      assert_equal 3, negative_eq["expected_value"]

      [unknown_matcher, dynamic_subject].each do |expectation|
        refute_equal "extracted", expectation["extraction_status"]
        assert_equal "Foo", expectation.dig("operation", "receiver")
        assert_equal "bar", expectation.dig("operation", "method")
      end

      minitest_path = File.join(dir, "restricted_static_minitest.rb")
      File.write(minitest_path, <<~RUBY, encoding: "utf-8")
        assert_nil Foo.bar(1)
        refute_nil Foo.bar(2)
        assert_predicate Foo.bar(1), :frozen?
        assert_predicate Foo.bar(1), :custom?
      RUBY
      minitest_expectations = RailsFormal::RSpecExpectationExtractor.extract_minitest_static(
        test_path: minitest_path, revision: "W164-test"
      )
      assert_equal 4, minitest_expectations.length

      assert_nil_exp, refute_nil_exp, frozen_predicate_exp, custom_predicate_exp = minitest_expectations
      [assert_nil_exp, refute_nil_exp, frozen_predicate_exp].each do |expectation|
        assert_equal "extracted", expectation["extraction_status"]
        assert_equal "Foo", expectation.dig("operation", "receiver")
        assert_equal "bar", expectation.dig("operation", "method")
      end
      assert_equal "assert_nil", assert_nil_exp.dig("matcher", "name")
      assert_equal "to", assert_nil_exp.dig("matcher", "polarity")
      assert_nil assert_nil_exp["expected_value"]
      assert_equal "refute_nil", refute_nil_exp.dig("matcher", "name")
      assert_equal "not_to", refute_nil_exp.dig("matcher", "polarity")
      assert_nil refute_nil_exp["expected_value"]
      assert_equal "assert_predicate", frozen_predicate_exp.dig("matcher", "name")
      assert_equal "to", frozen_predicate_exp.dig("matcher", "polarity")
      assert_equal "frozen?", frozen_predicate_exp.dig("matcher", "operator")
      assert_equal true, frozen_predicate_exp["expected_value"]
      refute_equal "extracted", custom_predicate_exp["extraction_status"]
      assert_equal "custom?", custom_predicate_exp.dig("matcher", "operator")
    end
  end

  def test_w168b_extended_prism_extraction_soundness_and_axioms
    theorems = %w[
      extract_rspec_between_semantics_preserved
      extract_rspec_include_int_semantics_preserved
      extract_rspec_truthy_semantics_preserved
      extract_minitest_equal_int_semantics_preserved
      extract_minitest_includes_int_semantics_preserved
      dynamic_node_never_extracted_even_with_supported_matcher
    ]
    lean_source = "import Rails.ExtractionFaithfulness\n" +
                  theorems.map { |name| "#print axioms Rails.ExtractionFaithfulness.#{name}" }.join("\n") +
                  "\n"
    output, error, status = Open3.capture3(
      "lake", "env", "lean", "--stdin",
      stdin_data: lean_source, chdir: REPO_ROOT
    )
    assert status.success?, "#{error}\n#{output}"
    refute_includes output, "sorryAx"
    theorems.each do |theorem|
      start = output.index(theorem)
      refute_nil start, "missing #print axioms output for #{theorem}:\n#{output}"
      match = output[start..].match(/depends on axioms:\s*\[([^\]]*)\]/m)
      refute_nil match, "unexpected #print axioms output for #{theorem}:\n#{output}"
      axioms = match[1].split(/[,\s]+/).reject(&:empty?)
      assert_empty axioms - %w[propext Classical.choice Quot.sound],
                   "unexpected axioms for #{theorem}: #{axioms.inspect}"
    end

    Dir.mktmpdir("w168b-prism-static") do |dir|
      spec_path = File.join(dir, "extended_static_spec.rb")
      File.write(spec_path, <<~RUBY, encoding: "utf-8")
        RSpec.describe "W168b extended static subset" do
          it "extracts extended literal matchers" do
            expect(5).to be_between(1, 10)
            expect([1, 2]).to include(2)
            expect(true).to be_truthy
          end

          it "keeps dynamic expressions unextracted" do
            expect(Foo.bar(x)).to eq(2)
            expect(Foo.bar(1)).to be_between(1, x)
          end
        end
      RUBY
      rspec_static = RailsFormal::RSpecExpectationExtractor.extract_static(
        spec_path: spec_path, revision: "W168b-test"
      )
      assert_equal true, rspec_static["parse_ok"]
      rspec_expectations = rspec_static.fetch("examples").flat_map { |example| example.fetch("expects") }
      assert_equal 5, rspec_expectations.length

      between_exp, include_exp, truthy_exp, dynamic_subject_exp, dynamic_expected_exp = rspec_expectations
      assert_equal "extracted", between_exp["extraction_status"]
      assert_equal "be_between", between_exp.dig("matcher", "name")
      assert_equal({ "min" => 1, "max" => 10, "exclusive" => false }, between_exp["expected_value"])
      assert_equal "extracted", include_exp["extraction_status"]
      assert_equal "include", include_exp.dig("matcher", "name")
      assert_equal 2, include_exp["expected_value"]
      assert_equal "extracted", truthy_exp["extraction_status"]
      assert_equal "be_truthy", truthy_exp.dig("matcher", "name")
      assert_equal true, truthy_exp["expected_value"]
      assert_equal "unsupported_input", dynamic_subject_exp["extraction_status"]
      assert_equal "Foo", dynamic_subject_exp.dig("operation", "receiver")
      assert_equal "bar", dynamic_subject_exp.dig("operation", "method")
      assert_equal "unsupported_expected_expression", dynamic_expected_exp["extraction_status"]

      minitest_path = File.join(dir, "extended_static_minitest.rb")
      File.write(minitest_path, <<~RUBY, encoding: "utf-8")
        assert_equal 2, Foo.bar(1)
        assert_includes [1, 2], 2
        assert_includes [1, 2], x
      RUBY
      minitest_expectations = RailsFormal::RSpecExpectationExtractor.extract_minitest_static(
        test_path: minitest_path, revision: "W168b-test"
      )
      assert_equal 3, minitest_expectations.length

      equal_exp, includes_exp, dynamic_includes_exp = minitest_expectations
      assert_equal "extracted", equal_exp["extraction_status"]
      assert_equal "assert_equal", equal_exp.dig("matcher", "name")
      assert_equal 2, equal_exp["expected_value"]
      assert_equal "Foo", equal_exp.dig("operation", "receiver")
      assert_equal "bar", equal_exp.dig("operation", "method")
      assert_equal "extracted", includes_exp["extraction_status"]
      assert_equal "assert_includes", includes_exp.dig("matcher", "name")
      assert_equal 2, includes_exp["expected_value"]
      assert_equal [2], includes_exp["expected_members"]
      refute_equal "extracted", dynamic_includes_exp["extraction_status"]
      assert_equal "unsupported_expected_expression", dynamic_includes_exp["extraction_status"]
    end
  end

  def test_rspec_verifier_rejects_duplicate_trace_claim_across_expectations
    Dir.mktmpdir("rspec-duplicate-trace-claim") do |dir|
      spec_path = File.join(dir, "duplicate_claim_spec.rb")
      File.write(spec_path, <<~RUBY, encoding: "utf-8")
        RSpec.describe "duplicate trace claim" do
          it "has two same-line expectations" do
            expect(1).to eq(1); expect(2).to eq(2)
          end
        end
      RUBY
      doc = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec_path, target_class: "", target_method: "", repo_root: REPO_ROOT
      )
      assert_equal 2, doc.fetch("expectations").length
      assert_equal 2, doc.fetch("expectations").map { |exp| exp.fetch("runtime_evidence").first["runtime_call_ordinal"] }.uniq.length
      evidence_path = File.join(dir, "evidence.json")
      File.write(evidence_path, JSON.pretty_generate(doc), encoding: "utf-8")
      verifier = RSpecEvidenceVerifier.new(evidence_path: evidence_path, repo_root: REPO_ROOT)
      baseline = verifier.verify
      assert_equal true, baseline["valid"], baseline["errors"].inspect
      refute_includes baseline["errors"].join(" "), "duplicate_trace_claim"

      tampered = JSON.parse(JSON.generate(doc))
      first_exp, second_exp = tampered.fetch("expectations")
      first_event = first_exp.fetch("runtime_evidence").first
      second_event = second_exp.fetch("runtime_evidence").first
      refute_equal first_event["execution_id"], second_event["execution_id"]
      assert_equal first_event["runtime_example_id"], second_event["runtime_example_id"]
      assert_equal first_event.dig("call_site", "file"), second_event.dig("call_site", "file")
      assert_equal first_event.dig("call_site", "line"), second_event.dig("call_site", "line")
      second_event["runtime_call_ordinal"] = first_event["runtime_call_ordinal"]
      File.write(evidence_path, JSON.pretty_generate(tampered), encoding: "utf-8")
      report = verifier.verify
      assert_equal false, report["valid"]
      assert_includes report["errors"], "duplicate_trace_claim:#{second_exp['expectation_id']}"
      refute_includes report["errors"], "duplicate_trace_claim:#{first_exp['expectation_id']}"
    end
  end
end
