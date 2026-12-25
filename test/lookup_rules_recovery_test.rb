# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "../lib/rails_formal/lookup_rules"
require_relative "../lib/rails_formal/rspec_expectation_extractor"

class LookupRulesRecoveryTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  CLI = File.join(ROOT, "tools", "recover_app_rules.rb")
  EXAMPLE = File.join(ROOT, "rails_example")
  LEAVE_TEST = File.join(EXAMPLE, "test", "leave_effects_test.rb")

  def test_array_literal_extraction_matches_runtime_and_rejects_a_mutated_expected_value
    extracted = RailsFormal::RSpecExpectationExtractor.extract_minitest(
      test_path: LEAVE_TEST, target_class: "LeaveEffects", target_method: "classify", repo_root: ROOT
    )
    row = extracted.fetch("expectations").find { |exp| exp.dig("operation", "args") == ["BEGIN"] }
    refute_nil row, extracted.inspect
    assert_equal ["transaction_begin", nil, "begin"], row["expected_value"]
    assert_equal ["transaction_begin", nil, "begin"], row["observed_value"]
    assert_equal "passed", row["execution_status"]
    refute row["observation_differs_from_expectation"]

    Dir.mktmpdir do |dir|
      path = File.join(dir, "mutated_classify_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        require #{File.join(EXAMPLE, "app/effects/leave_effects").inspect}
        class MutatedClassifyTest < Minitest::Test
          def test_begin
            assert_equal ["transaction_begin", nil, "commit"], LeaveEffects.classify("BEGIN")
          end
        end
      RUBY
      mutated = RailsFormal::RSpecExpectationExtractor.extract_minitest(
        test_path: path, target_class: "LeaveEffects", target_method: "classify", repo_root: ROOT
      )
      bad = mutated.fetch("expectations").find { |exp| exp.dig("matcher", "name") == "assert_equal" }
      refute_nil bad, mutated.inspect
      assert_equal ["transaction_begin", nil, "commit"], bad["expected_value"]
      assert_equal ["transaction_begin", nil, "begin"], bad["observed_value"]
      assert_equal "failed", bad["execution_status"]
      assert bad["observation_differs_from_expectation"]
    end
  end

  def test_lookup_table_is_unique_on_observed_inputs_and_rejects_conflicts
    rows = [
      { "input" => ["BEGIN"], "output" => ["transaction_begin", nil, "begin"], "polarity" => "to", "evidence_id" => "e1" },
      { "input" => ["COMMIT"], "output" => ["transaction_commit", nil, "commit"], "polarity" => "to", "evidence_id" => "e2" }
    ]
    artifact = RailsFormal::LookupRules.synthesize(rows, "lookup", { "class" => "LeaveEffects", "method" => "classify" })
    assert_equal "candidates_generated", artifact["status"]
    assert_equal false, artifact["normative_approved"]
    assert_equal ["transaction_begin", nil, "begin"], RailsFormal::LookupRules.evaluate(artifact["candidates"].first, ["BEGIN"])
    assert_nil RailsFormal::LookupRules.evaluate(artifact["candidates"].first, ["ROLLBACK"])
    distinction = RailsFormal::LookupRules.distinguish(artifact)
    assert_equal "ambiguity_witness_found", distinction["status"]
    assert_equal "unknown", distinction["unobserved_inputs"]
    assert_equal false, distinction["candidate_space_complete"]
    assert_equal "lean_checked", distinction.dig("proof", "status")
    assert_equal "unknown_outside_observed_table", distinction.dig("candidate_outputs", 0, "status")
    assert_equal "hypothetical_completion", distinction.dig("candidate_outputs", 1, "status")
    refute_includes artifact.fetch("table").map { |row| row.fetch("input") }, distinction.fetch("distinguishing_input")

    conflict = RailsFormal::LookupRules.synthesize(
      rows + [{ "input" => ["BEGIN"], "output" => ["transaction_commit", nil, "commit"], "polarity" => "to", "evidence_id" => "e3" }],
      "lookup", { "class" => "LeaveEffects", "method" => "classify" }
    )
    assert_equal "contradictory_expectations", conflict["status"]
    refute_equal "candidates_generated", conflict["status"]

    source = RailsFormal::LookupRules.lean_source(artifact)
    _out, err, status = Open3.capture3("lean", "--stdin", stdin_data: source)
    assert status.success?, err
  end

  def test_large_lookup_proof_uses_balanced_digest_index_and_checks_every_training_row
    rows = 40.times.map do |index|
      { "input" => [{ "tenant" => "tenant-#{index % 7}", "actor_id" => index }],
        "output" => index.even?, "polarity" => "to", "evidence_id" => "large-#{index}" }
    end
    artifact = RailsFormal::LookupRules.synthesize(rows, "lookup", { "class" => "LargePolicy", "method" => "allowed?" })
    assert_equal "candidates_generated", artifact.fetch("status")
    assert_equal "sha256_json_nat", artifact.fetch("lean_key_encoding")
    assert_equal "recorded_lookup_rows_only", artifact.fetch("lean_proof_scope")
    assert_equal 40, artifact.fetch("table").length
    distinction = RailsFormal::LookupRules.distinguish(artifact)
    assert_equal "ambiguity_witness_found", distinction.fetch("status")
    assert_equal "lean_checked", distinction.dig("proof", "status")
    assert_equal 4, distinction.dig("proof", "theorem_names").length
    source = RailsFormal::LookupRules.lean_source(artifact)
    assert_includes source, "-- Lean keys are SHA-256(JSON input)"
    assert_includes source, "theorem lookup_rows_hold_2"
    refute_includes source, "table.find?"
    out, err, status = Open3.capture3("lean", "--stdin", stdin_data: source)
    assert status.success?, err
    assert_equal 5, out.scan(/(?:does not depend on any axioms|depends on axioms:)/).length
    assert_equal true, RailsFormal::LookupRules.evaluate(artifact.fetch("candidates").first, rows.fetch(0).fetch("input"))
  end

  def test_bundled_classify_recovers_a_lookup_hypothesis_without_normative_approval
    out, err, status = Open3.capture3(RbConfig.ruby, CLI, "--allow-execution", "--root", EXAMPLE)
    refute_empty out, err
    report = JSON.parse(out)
    targets = report.fetch("tests").flat_map { |row| row.fetch("targets") }
    classify = targets.find { |row| row["method"] == "classify" }
    validate = targets.find { |row| row["method"] == "validate!" }
    refute_nil classify, report.inspect
    assert_equal "lookup", classify["domain"]
    assert_equal "candidates_generated", classify["status"]
    assert_equal "lean_checked", classify["lean_status"]
    assert_equal false, classify["normative_approved"]
    refute_empty classify["training_examples"]
    refute_nil validate, report.inspect
    assert_equal "lookup", validate["domain"]
    assert_equal "candidates_generated", validate["status"]
    assert_equal "lean_checked", validate["lean_status"]
    refute_empty validate["training_examples"]
    assert_equal false, validate["normative_approved"]
    assert_equal 0, status.exitstatus
    assert_equal "recovered_hypotheses", report["status"]
    assert_equal false, report["normative_approved"]
  end

  def test_independent_string_array_app_recovers_lookup_and_mutated_table_is_not_success
    Dir.mktmpdir do |dir|
      %w[Gemfile Gemfile.lock].each { |file| FileUtils.cp(File.join(EXAMPLE, file), dir) }
      %w[config db spec].each { |folder| FileUtils.mkdir_p(File.join(dir, folder)) }
      File.write(File.join(dir, "config/environment.rb"), <<~'APP')
        require "active_record"
        ActiveRecord::Base.establish_connection(ENV.fetch("DATABASE_URL"))
        class Item < ActiveRecord::Base
          validates :sku, uniqueness: true
        end
        class Label
          def self.pair(code) = code == "ok" ? ["accepted", "ok"] : ["rejected", code]
        end
      APP
      File.write(File.join(dir, "db/schema.rb"), <<~'SCHEMA')
        ActiveRecord::Schema.define { create_table(:items) { |t| t.string :sku, null: false } }
      SCHEMA
      File.write(File.join(dir, "spec/label_spec.rb"), <<~'SPEC')
        class Label
          def self.pair(code) = code == "ok" ? ["accepted", "ok"] : ["rejected", code]
        end
        RSpec.describe Label do
          it "labels codes" do
            expect(Label.pair("ok")).to eq(["accepted", "ok"])
            expect(Label.pair("no")).to eq(["rejected", "no"])
          end
        end
      SPEC
      out, err, status = Open3.capture3(RbConfig.ruby, CLI, "--allow-execution", "--root", dir)
      refute_empty out, err
      report = JSON.parse(out)
      target = report.fetch("tests").flat_map { |row| row.fetch("targets") }.find { |row| row["method"] == "pair" }
      refute_nil target, report.inspect
      assert_equal "lookup", target["domain"]
      assert_equal "candidates_generated", target["status"]
      assert_equal "lean_checked", target["lean_status"]
      assert_equal "recovered_hypotheses", report["status"]
      assert_equal 0, status.exitstatus
      assert_equal false, report["normative_approved"]

      File.write(File.join(dir, "spec/label_spec.rb"), <<~'SPEC')
        class Label
          def self.pair(code) = code == "ok" ? ["accepted", "ok"] : ["rejected", code]
        end
        RSpec.describe Label do
          it "labels codes" do
            expect(Label.pair("ok")).to eq(["accepted", "ok"])
            expect(Label.pair("ok")).to eq(["rejected", "ok"])
          end
        end
      SPEC
      bad_out, _bad_err, bad_status = Open3.capture3(RbConfig.ruby, CLI, "--allow-execution", "--root", dir)
      bad = JSON.parse(bad_out)
      assert_equal 1, bad_status.exitstatus
      assert_equal "incomplete", bad["status"]
      refute_equal "recovered_hypotheses", bad["status"]
    end
  end
end
