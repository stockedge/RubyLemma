# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "stringio"
require "tmpdir"
require_relative "../lib/rails_formal/app_rule_recovery"
require_relative "../lib/rails_formal/rspec_expectation_extractor"

class AppRuleRecoveryTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  CLI = File.join(ROOT, "tools", "recover_app_rules.rb")
  EXAMPLE = File.join(ROOT, "rails_example")

  def recover(root, allow: true)
    args = [RbConfig.ruby, CLI, "--root", root]
    args << "--allow-execution" if allow
    Open3.capture3(*args)
  end

  def test_refuses_execution_without_opt_in
    _out, err, status = recover(EXAMPLE, allow: false)
    assert_equal 2, status.exitstatus
    assert_includes err, "--allow-execution"
  end

  def test_inventory_requires_digest_bound_runtime_evidence
    expectation = {
      "expectation_id" => "expectation-1", "extraction_status" => "extracted",
      "execution_status" => "passed", "observation_status" => "observed",
      "runtime_match_status" => "matched", "source_digest" => Digest::SHA256.hexdigest("source"),
      "runtime_trace_digest" => Digest::SHA256.hexdigest("trace"), "runtime_evidence" => [
        { "expectation_id" => "expectation-1", "source_digest" => Digest::SHA256.hexdigest("source"),
          "trace_digest" => Digest::SHA256.hexdigest("trace") }
      ], "matcher" => { "name" => "eq" }
    }

    assert_nil RailsFormal::AppRuleRecovery.inventory_diagnostic(expectation)
    assert_equal "runtime evidence is missing or not bound to the extracted source and trace",
                 RailsFormal::AppRuleRecovery.inventory_diagnostic(expectation.merge("runtime_evidence" => []))["reason"]
    assert_equal "runtime evidence is missing or not bound to the extracted source and trace",
                 RailsFormal::AppRuleRecovery.inventory_diagnostic(
                   expectation.merge("runtime_evidence" => [expectation.fetch("runtime_evidence").first.merge("trace_digest" => "stale")])
                 )["reason"]
    assert_equal "runtime evidence is missing or not bound to the extracted source and trace",
                 RailsFormal::AppRuleRecovery.inventory_diagnostic(expectation.merge("source_digest" => "source-digest"))["reason"]
  end

  def test_model_replay_requires_explicit_complete_application_verification
    verified = { "status" => "matched_on_probes", "application_verification" => "matched_on_probes" }
    missing = { "status" => "matched_on_probes" }
    unknown = { "status" => "matched_on_probes", "application_verification" => "unknown" }
    incomplete = { "status" => "matched_on_probes", "application_verification" => "incomplete" }

    assert_equal true, RailsFormal::AppRuleRecovery.model_replay_verified?(verified)
    assert_equal false, RailsFormal::AppRuleRecovery.model_replay_verified?(missing)
    assert_equal false, RailsFormal::AppRuleRecovery.model_replay_verified?(unknown)
    assert_equal false, RailsFormal::AppRuleRecovery.model_replay_verified?(incomplete)
    assert_equal true, RailsFormal::AppRuleRecovery.model_replay_verified?(incomplete, standalone_model_replay: true)
    assert_equal false, RailsFormal::AppRuleRecovery.model_replay_verified?(incomplete, standalone_model_replay: "true")
  end

  def test_standalone_model_replay_rejects_finite_callback_observations
    model = { "status" => "matched_on_probes", "unsupported" => [], "runtime_observed_callbacks" => [] }
    replay = { "boot_mode" => "active_record_environment", "models" => [model], "unmapped_tables" => [] }

    assert RailsFormal::AppRuleRecovery.standalone_model_replay_verified?(replay)
    model["runtime_observed_callbacks"] = [{ "chain" => "update", "probe_count" => 7 }]
    refute RailsFormal::AppRuleRecovery.standalone_model_replay_verified?(replay)
    model["runtime_observed_callbacks"] = []
    model["unsupported"] = [{ "kind" => "validator" }]
    refute RailsFormal::AppRuleRecovery.standalone_model_replay_verified?(replay)
    model["unsupported"] = []
    model["callback_transforms"] = [{ "kind" => "default_if_nil", "attribute" => "label", "value" => "x" }]
    model["callback_probe_coverage"] = [{ "attribute" => "label", "raw_input_domain_exhaustive" => false }]
    refute RailsFormal::AppRuleRecovery.standalone_model_replay_verified?(replay)
    model["callback_probe_coverage"][0]["raw_input_domain_exhaustive"] = true
    refute RailsFormal::AppRuleRecovery.standalone_model_replay_verified?(replay)
    model["callback_transforms"] = [{ "kind" => "default_if_falsey", "attribute" => "enabled", "value" => true }]
    model["callback_probe_coverage"] = [{
      "attribute" => "enabled", "kind" => "default_if_falsey", "raw_input_domain_exhaustive" => false,
      "typed_state_domain_exhaustive" => true, "typed_state_domain" => %w[false true],
      "typed_state_values_observed" => %w[false true]
    }]
    model["callback_probes"] = [
      { "attribute" => "enabled", "input" => nil, "saved" => true, "rolled_back" => true,
        "callback_transforms_match" => true, "callback_transforms" => { "enabled" => true },
        "predicted_callback_value" => true },
      { "attribute" => "enabled", "input" => false, "saved" => true, "rolled_back" => true,
        "callback_transforms_match" => true, "callback_transforms" => { "enabled" => true },
        "predicted_callback_value" => true },
      { "attribute" => "enabled", "input" => true, "saved" => true, "rolled_back" => true,
        "callback_transforms_match" => true, "callback_transforms" => { "enabled" => true },
        "predicted_callback_value" => true }
    ]
    assert RailsFormal::AppRuleRecovery.standalone_model_replay_verified?(replay)
    model["callback_probes"][0]["callback_transforms"]["enabled"] = false
    refute RailsFormal::AppRuleRecovery.standalone_model_replay_verified?(replay)
    model["callback_probes"][0]["callback_transforms"]["enabled"] = true
    model["callback_probe_coverage"][0]["typed_state_values_observed"] = ["false"]
    refute RailsFormal::AppRuleRecovery.standalone_model_replay_verified?(replay)
    model["callback_probe_coverage"][0]["typed_state_values_observed"] = %w[false true]
    model["callback_probe_coverage"][0]["typed_state_domain"] = %w[false unknown]
    refute RailsFormal::AppRuleRecovery.standalone_model_replay_verified?(replay)
  end

  def test_recover_test_batches_runtime_observation_for_multiple_targets
    Dir.mktmpdir("rails-recovery-batch-") do |dir|
      path = File.join(dir, "policy_spec.rb")
      File.write(path, <<~'SPEC')
        class BatchPolicy
          def self.allowed?(role) = role == :admin
          def self.fee(amount) = amount / 10
        end
        RSpec.describe BatchPolicy do
          it("checks authorization") { expect(BatchPolicy.allowed?(:admin)).to be(true) }
          it("checks fee") { expect(BatchPolicy.fee(40)).to eq(4) }
        end
      SPEC

      recovered = RailsFormal::AppRuleRecovery.recover_test(dir, path)
      targets = recovered.fetch("targets").to_h { |target| [target.fetch("method"), target] }
      assert_equal "inventoried", recovered.fetch("status")
      assert_equal %w[allowed? fee], targets.keys.sort
      assert_equal "candidates_generated", targets.fetch("allowed?").fetch("status")
      assert_equal "candidates_generated", targets.fetch("fee").fetch("status")
      assert_equal [[{ "type" => "symbol", "name" => "admin" }]],
                   targets.fetch("allowed?").fetch("training_examples").map { |row| row.fetch("input") }
      assert_equal [[40]], targets.fetch("fee").fetch("training_examples").map { |row| row.fetch("input") }
    end
  end

  def test_passing_file_with_unsupported_matcher_is_not_fully_inventoried
    Dir.mktmpdir("rails-recovery-partial-inventory-") do |dir|
      path = File.join(dir, "policy_spec.rb")
      File.write(path, <<~'SPEC')
        class PartialPolicy
          def self.allowed?(role) = role == :admin
        end
        RSpec.describe PartialPolicy do
          it "contains one supported and one unsupported expectation" do
            expect(PartialPolicy.allowed?(:admin)).to eq(true)
            expect(PartialPolicy.allowed?(:member)).to satisfy { |value| value.to_s == "false" }
          end
        end
      SPEC

      recovered = RailsFormal::AppRuleRecovery.recover_test(dir, path)
      assert_equal "incomplete", recovered.fetch("status")
      diagnostics = recovered.fetch("inventory_diagnostics")
      assert_equal 1, diagnostics.length
      assert_equal "unsupported_matcher", diagnostics.first.fetch("extraction_status")
      assert_equal "passed", diagnostics.first.fetch("execution_status")
      assert_equal "satisfy", diagnostics.first.fetch("matcher")
      target = recovered.fetch("targets").find { |row| row["method"] == "allowed?" }
      refute_nil target
      assert_equal "candidates_generated", target.fetch("status")
    end
  end

  def test_conditionally_unreached_extracted_expectation_is_not_fully_inventoried
    Dir.mktmpdir("rails-recovery-unreached-inventory-") do |dir|
      path = File.join(dir, "policy_spec.rb")
      File.write(path, <<~'SPEC')
        class ConditionalPolicy
          def self.allowed?(role) = role == :admin
        end
        RSpec.describe ConditionalPolicy do
          it "contains a conditionally unreached expectation" do
            expect(ConditionalPolicy.allowed?(:admin)).to eq(true)
            if ENV["RUN_UNREACHED_EXPECTATION"] == "1"
              expect(ConditionalPolicy.allowed?(:member)).to eq(false)
            end
          end
        end
      SPEC

      recovered = RailsFormal::AppRuleRecovery.recover_test(dir, path)
      assert_equal "incomplete", recovered.fetch("status"), recovered.inspect
      assert_equal 1, recovered.fetch("inventory_diagnostics").length
      diagnostic = recovered.fetch("inventory_diagnostics").first
      assert_equal "extracted", diagnostic.fetch("extraction_status")
      assert_equal "not_reached", diagnostic.fetch("execution_status")
      assert_equal 1, recovered.fetch("counts").fetch("passed")
    end
  end

  def test_script_unless_observer_classifies_an_untraced_conditional_line_as_not_reached
    Dir.mktmpdir("rails-recovery-script-unreached-") do |dir|
      path = File.join(dir, "flag_test.rb")
      File.write(path, <<~'SPEC')
        class ScriptFlag
          def self.ok?(value) = value == 1
        end
        raise "positive check failed" unless ScriptFlag.ok?(1) == true
        if ENV["RUN_UNREACHED_EXPECTATION"] == "1"
          raise "negative check failed" unless ScriptFlag.ok?(2) == false
        end
      SPEC

      recovered = RailsFormal::AppRuleRecovery.recover_test(dir, path)
      assert_equal "incomplete", recovered.fetch("status"), recovered.inspect
      diagnostics = recovered.fetch("inventory_diagnostics")
      assert_equal 1, diagnostics.length
      assert_equal "not_reached", diagnostics.first.fetch("execution_status")
      assert_equal 1, recovered.fetch("counts").fetch("passed")
      assert_equal 1, recovered.fetch("counts").fetch("not_reached")
    end
  end

  def test_recovers_literal_boolean_equality_inside_satisfy_matcher
    Dir.mktmpdir("rails-recovery-satisfy-boolean-") do |dir|
      path = File.join(dir, "policy_spec.rb")
      File.write(path, <<~'SPEC')
        class SatisfyPolicy
          def self.allowed?(role) = role == :admin
        end
        RSpec.describe SatisfyPolicy do
          it "uses literal boolean satisfy predicates" do
            expect(SatisfyPolicy.allowed?(:admin)).to satisfy { |value| value == true }
            expect(SatisfyPolicy.allowed?(:member)).to satisfy { |value| false == value }
            expect(SatisfyPolicy.allowed?(:guest)).to satisfy { |value| value != true }
            expect(SatisfyPolicy.allowed?(:admin)).to satisfy { |value| value != false }
          end
        end
      SPEC

      recovered = RailsFormal::AppRuleRecovery.recover_test(dir, path)
      assert_equal "inventoried", recovered.fetch("status"), recovered.inspect
      assert_empty recovered.fetch("inventory_diagnostics")
      target = recovered.fetch("targets").find { |row| row["method"] == "allowed?" }
      assert_equal "candidates_generated", target.fetch("status"), target.inspect
      rows = target.fetch("training_examples")
      assert_equal [true, false, false, true], rows.map { |row| row.fetch("output") }
      extracted = RailsFormal::AppRuleRecovery.static_expectations(path, "rspec")
      assert_equal %w[eq eq eq eq], extracted.map { |row| row.dig("matcher", "name") }
      assert_equal ["satisfy"] * 4, extracted.map { |row| row.dig("matcher", "source_name") }
    end
  end

  def test_recover_minitest_batches_runtime_observation_for_multiple_targets
    Dir.mktmpdir("rails-recovery-batch-") do |dir|
      path = File.join(dir, "policy_test.rb")
      File.write(path, <<~'SPEC')
        require "minitest/autorun"
        class BatchPolicy
          def self.allowed?(role) = role == :admin
          def self.fee(amount) = amount / 10
        end
        class BatchPolicyTest < Minitest::Test
          def test_authorization
            assert BatchPolicy.allowed?(:admin)
          end
          def test_fee
            assert_equal 4, BatchPolicy.fee(40)
          end
        end
      SPEC

      recovered = RailsFormal::AppRuleRecovery.recover_test(dir, path)
      targets = recovered.fetch("targets").to_h { |target| [target.fetch("method"), target] }
      assert_equal "inventoried", recovered.fetch("status")
      assert_equal %w[allowed? fee], targets.keys.sort
      assert_equal "candidates_generated", targets.fetch("allowed?").fetch("status")
      assert_equal "candidates_generated", targets.fetch("fee").fetch("status")
      assert_equal [[{ "type" => "symbol", "name" => "admin" }]],
                   targets.fetch("allowed?").fetch("training_examples").map { |row| row.fetch("input") }
      assert_equal [[40]], targets.fetch("fee").fetch("training_examples").map { |row| row.fetch("input") }
    end
  end

  def test_failed_target_retains_observer_and_expectation_evidence
    Dir.mktmpdir("rails-recovery-failed-evidence-") do |dir|
      path = File.join(dir, "tags_spec.rb")
      File.write(path, <<~'SPEC')
        class EvidenceTags
          def self.for(code) = [2, 1]
        end
        RSpec.describe EvidenceTags do
          it("requires a missing member") { expect(EvidenceTags.for(1)).to contain_exactly(1, 2, 3) }
        end
      SPEC

      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, path, "rspec", "EvidenceTags", "for")
      assert_equal "test_failed", recovered.fetch("status")
      assert_equal "target_expectation_failed", recovered.fetch("reason")
      assert_equal true, recovered.dig("runtime_probe", "observer_complete")
      failure = recovered.fetch("execution_failures").fetch(0)
      assert_equal "failed", failure.fetch("execution_status")
      assert_equal "matched", failure.fetch("runtime_match_status")
      refute_empty failure.fetch("runtime_evidence")
      assert_empty recovered.fetch("training_examples")
      assert_equal false, recovered.fetch("normative_approved")
    end
  end

  def test_generated_lean_gate_records_theorems_and_rejects_unapproved_axioms
    checked = RailsFormal::AppRuleRecovery.check_lean_source(<<~LEAN)
      theorem recovery_positive_example : True := by decide
      #print axioms recovery_positive_example
    LEAN
    assert_equal "lean_checked", checked.fetch("status")
    assert_equal ["recovery_positive_example"], checked.fetch("theorem_names")
    assert_equal({ "name" => "recovery_positive_example", "axioms" => [], "status" => "checked" }, checked.fetch("theorems").first)

    namespaced = RailsFormal::AppRuleRecovery.check_lean_source(<<~LEAN)
      namespace RecoveryComponent
      theorem recovery_namespaced_example : True := by decide
      #print axioms recovery_namespaced_example
      end RecoveryComponent
    LEAN
    assert_equal "lean_checked", namespaced.fetch("status")
    assert_equal({ "name" => "recovery_namespaced_example", "axioms" => [], "status" => "checked" },
      namespaced.fetch("theorems").first)

    unsafe = RailsFormal::AppRuleRecovery.check_lean_source(<<~LEAN)
      axiom recovery_unapproved_assumption : True
      theorem recovery_unsafe_example : True := recovery_unapproved_assumption
      #print axioms recovery_unsafe_example
    LEAN
    assert_equal "lean_check_failed", unsafe.fetch("status")
    assert_equal ["recovery_unapproved_assumption"], unsafe.fetch("disallowed_axioms")
    assert_equal ["recovery_unapproved_assumption"], unsafe.dig("theorems", 0, "axioms")

    namespaced_unsafe = RailsFormal::AppRuleRecovery.check_lean_source(<<~LEAN)
      axiom recovery_namespaced_unapproved : True
      namespace RecoveryComponent
      theorem recovery_namespaced_unsafe : True := recovery_namespaced_unapproved
      #print axioms recovery_namespaced_unsafe
      end RecoveryComponent
    LEAN
    assert_equal "lean_check_failed", namespaced_unsafe.fetch("status")
    assert_equal ["recovery_namespaced_unapproved"], namespaced_unsafe.fetch("disallowed_axioms")

    unbound = RailsFormal::AppRuleRecovery.check_lean_source("theorem recovery_without_audit : True := by decide\n")
    assert_equal "unknown", unbound.fetch("status")
    assert_equal "generated Lean source has no #print axioms obligations", unbound.fetch("reason")
  end

  def test_bundled_app_inventories_the_rescue_branch_with_live_runtime_evidence
    out, err, status = recover(EXAMPLE)
    refute_empty out, err
    report = JSON.parse(out)
    assert_equal 0, status.exitstatus
    assert_equal "recovered_hypotheses", report["status"]
    assert_equal false, report["normative_approved"]
    assert_equal "matched_on_probes", report.dig("model_replay", "status")
    assert_equal "matched_on_probes", report.dig("model_replay", "application_verification")
    refute_empty report["tests"]
    action_pack = report.fetch("tests").find { |row| row["path"] == "test/action_pack_test.rb" }
    refute_nil action_pack
    assert_equal "inventoried", action_pack["status"]
    refute_equal "incomplete", action_pack["status"]
    expect_response = action_pack.fetch("targets").find { |row| row["helper"] == "expect_response" }
    refute_nil expect_response
    assert_equal "candidates_generated", expect_response["status"]
    assert_equal "lean_checked", expect_response["lean_status"]
    assert_equal false, expect_response["normative_approved"]
    assert_includes expect_response.fetch("training_examples").map { |row| row["output"] }, 401
    refute_includes expect_response.fetch("training_examples").map { |row| row["output"] }, 404
    request_test = report.fetch("tests").find { |row| row["path"] == "test/active_record_request_test.rb" }
    refute_nil request_test
    assert_equal "inventoried", request_test.fetch("status")
    assert_empty request_test.fetch("inventory_diagnostics")
  end

  def test_recovers_integer_hypotheses_from_an_independent_app_and_checks_lean
    Dir.mktmpdir do |dir|
      %w[Gemfile Gemfile.lock].each { |file| FileUtils.cp(File.join(EXAMPLE, file), dir) }
      %w[config db spec].each { |folder| FileUtils.mkdir_p(File.join(dir, folder)) }
      File.write(File.join(dir, "config/environment.rb"), <<~'APP')
        require "active_record"
        ActiveRecord::Base.establish_connection(ENV.fetch("DATABASE_URL"))
        class Item < ActiveRecord::Base
          validates :sku, uniqueness: true
        end
        class Price
          def self.cents(units) = units * 4 - 3
        end
      APP
      File.write(File.join(dir, "db/schema.rb"), <<~'SCHEMA')
        ActiveRecord::Schema.define { create_table(:items) { |t| t.string :sku, null: false } }
      SCHEMA
      File.write(File.join(dir, "spec/price_spec.rb"), <<~'SPEC')
        class Price
          def self.cents(units) = units * 4 - 3
        end
        RSpec.describe Price do
          it "prices units" do
            expect(Price.cents(0)).to eq(-3)
            expect(Price.cents(1)).to eq(1)
            expect(Price.cents(3)).to eq(9)
          end
        end
      SPEC
      out, err, status = recover(dir)
      refute_empty out, err
      report = JSON.parse(out)
      target = report.fetch("tests").flat_map { |row| row.fetch("targets") }.find { |row| row["method"] == "cents" }
      refute_nil target, report.inspect
      assert_equal "candidates_generated", target["status"]
      assert_equal "lean_checked", target["lean_status"]
      assert_equal false, target["normative_approved"]
      item = report.dig("model_replay", "models").find { |row| row["model"] == "Item" }
      assert_equal "matched_on_probes", item["status"], item.inspect
      assert_equal "active_record_environment", report.dig("model_replay", "boot_mode")
      assert_equal "incomplete", report.dig("model_replay", "application_verification")
      assert report.fetch("limitations").any? { |item| item.include?("Rails controllers, routes, jobs and application behavior remain unverified") }
      assert_equal "recovered_hypotheses", report["status"]
      assert_equal 0, status.exitstatus
    end
  end

  def test_finite_runtime_callback_keeps_standalone_recovery_incomplete
    Dir.mktmpdir do |dir|
      %w[Gemfile Gemfile.lock].each { |file| FileUtils.cp(File.join(EXAMPLE, file), dir) }
      %w[config db spec].each { |folder| FileUtils.mkdir_p(File.join(dir, folder)) }
      File.write(File.join(dir, "config/environment.rb"), <<~'APP')
        require "active_record"
        ActiveRecord::Base.establish_connection(ENV.fetch("DATABASE_URL"))
        class Item < ActiveRecord::Base
          validates :sku, uniqueness: true
          after_update { self.sku = "callback-observed" }
        end
        class Price
          def self.cents(units) = units * 4 - 3
        end
      APP
      File.write(File.join(dir, "db/schema.rb"), <<~'SCHEMA')
        ActiveRecord::Schema.define { create_table(:items) { |t| t.string :sku, null: false } }
      SCHEMA
      File.write(File.join(dir, "spec/price_spec.rb"), <<~'SPEC')
        class Price
          def self.cents(units) = units * 4 - 3
        end
        RSpec.describe Price do
          it "prices units" do
            expect(Price.cents(0)).to eq(-3)
            expect(Price.cents(1)).to eq(1)
            expect(Price.cents(3)).to eq(9)
          end
        end
      SPEC

      out, err, status = recover(dir)
      refute_empty out, err
      report = JSON.parse(out)
      item = report.dig("model_replay", "models").find { |model| model["model"] == "Item" }

      assert_equal "matched_on_probes", item.fetch("status"), item.inspect
      refute_empty item.fetch("runtime_observed_callbacks")
      assert_equal "incomplete", report.dig("model_replay", "application_verification")
      assert_equal "incomplete", report.fetch("status")
      assert_equal 1, status.exitstatus
    end
  end

  def test_non_exhaustive_extracted_callback_keeps_standalone_recovery_incomplete
    Dir.mktmpdir do |dir|
      %w[Gemfile Gemfile.lock].each { |file| FileUtils.cp(File.join(EXAMPLE, file), dir) }
      %w[config db spec].each { |folder| FileUtils.mkdir_p(File.join(dir, folder)) }
      File.write(File.join(dir, "config/environment.rb"), <<~'APP')
        require "active_record"
        ActiveRecord::Base.establish_connection(ENV.fetch("DATABASE_URL"))
        class Item < ActiveRecord::Base
          validates :sku, presence: true
          before_validation { self.sku ||= "unlabeled" }
        end
        class Price
          def self.cents(units) = units * 4 - 3
        end
      APP
      File.write(File.join(dir, "db/schema.rb"), <<~'SCHEMA')
        ActiveRecord::Schema.define { create_table(:items) { |t| t.string :sku, null: false } }
      SCHEMA
      File.write(File.join(dir, "spec/price_spec.rb"), <<~'SPEC')
        class Price
          def self.cents(units) = units * 4 - 3
        end
        RSpec.describe Price do
          it "prices units" do
            expect(Price.cents(0)).to eq(-3)
            expect(Price.cents(1)).to eq(1)
            expect(Price.cents(3)).to eq(9)
          end
        end
      SPEC

      out, err, status = recover(dir)
      refute_empty out, err
      report = JSON.parse(out)
      item = report.dig("model_replay", "models").find { |model| model["model"] == "Item" }

      assert_equal "matched_on_probes", item.fetch("status"), item.inspect
      assert_empty item.fetch("runtime_observed_callbacks")
      assert_equal false, item.dig("callback_probe_coverage", 0, "raw_input_domain_exhaustive")
      assert_equal "incomplete", report.dig("model_replay", "application_verification")
      assert_equal "incomplete", report.fetch("status")
      assert_equal 1, status.exitstatus
    end
  end

  def test_mutated_uniqueness_callback_is_not_recovered_as_success
    Dir.mktmpdir do |dir|
      %w[Gemfile Gemfile.lock].each { |file| FileUtils.cp(File.join(EXAMPLE, file), dir) }
      %w[config db spec].each { |folder| FileUtils.mkdir_p(File.join(dir, folder)) }
      File.write(File.join(dir, "config/environment.rb"), <<~'APP')
        require "active_record"
        ActiveRecord::Base.establish_connection(ENV.fetch("DATABASE_URL"))
        class Item < ActiveRecord::Base
          validates :sku, uniqueness: true
          before_save { self.sku = "forced" }
        end
      APP
      File.write(File.join(dir, "db/schema.rb"), <<~'SCHEMA')
        ActiveRecord::Schema.define { create_table(:items) { |t| t.string :sku, null: false } }
      SCHEMA
      File.write(File.join(dir, "spec/ok_spec.rb"), "RSpec.describe('ok') { it { expect(true).to eq(true) } }\n")
      out, _err, status = recover(dir)
      report = JSON.parse(out)
      assert_equal 1, status.exitstatus
      assert_equal "incomplete", report["status"]
      item = report.dig("model_replay", "models").find { |row| row["model"] == "Item" }
      refute_equal "matched_on_probes", item["status"]
    end
  end

  def test_minitest_equality_recovery_checks_lean_and_keeps_failed_examples_out
    Dir.mktmpdir do |dir|
      path = File.join(dir, "policy_test.rb")
      File.write(path, <<~'RUBY')
        require "minitest/autorun"
        class RecoveryPolicy
          def self.allowed?(value) = value.positive?
        end
        class RecoveryPolicyTest < Minitest::Test
          def test_policy
            assert_equal true, RecoveryPolicy.allowed?(2)
            assert_equal false, RecoveryPolicy.allowed?(0)
            refute_equal false, RecoveryPolicy.allowed?(2)
          end
        end
      RUBY

      extracted = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
      target = RailsFormal::AppRuleRecovery.recover_target(dir, path, "minitest", "RecoveryPolicy", "allowed?")

      assert_equal 3, extracted.dig("counts", "passed")
      assert_equal "candidates_generated", target["status"]
      assert_equal "predicate", target["domain"]
      assert_equal "lean_checked", target["lean_status"]
      assert_equal [true, false, true], target.fetch("training_examples").map { |row| row["output"] }
      assert_equal false, target["normative_approved"]

      File.write(path, File.read(path).sub("value.positive?", "value >= 0"))
      failed = RailsFormal::AppRuleRecovery.recover_target(dir, path, "minitest", "RecoveryPolicy", "allowed?")
      assert_equal "test_failed", failed["status"]
      assert_empty failed["training_examples"]
    end
  end

  def test_minitest_predicate_assertions_feed_runtime_observations_into_lean_checked_recovery
    Dir.mktmpdir do |dir|
      path = File.join(dir, "predicate_policy_test.rb")
      File.write(path, <<~'RUBY')
        require "minitest/autorun"
        class PredicatePolicy
          def self.score(value) = value
        end
        class PredicatePolicyTest < Minitest::Test
          def test_policy
            assert_predicate PredicatePolicy.score(2), :positive?
            refute_predicate PredicatePolicy.score(-2), :positive?
            assert_predicate PredicatePolicy.score("dynamic"), :application_defined?
          end
        end
        class String
          def application_defined? = true
        end
      RUBY

      extracted = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, path, "minitest", "PredicatePolicy", "score")

      assert_equal ["extracted", "extracted", "unsupported_matcher"],
        extracted.fetch("expectations").map { |row| row.fetch("extraction_status") }
      assert_equal [true, false, true], extracted.fetch("expectations").map { |row| row["observed_value"] }
      assert_equal "candidates_generated", recovered.fetch("status")
      assert_equal "predicate", recovered.fetch("domain")
      assert_equal "lean_checked", recovered.fetch("lean_status")
      assert_equal false, recovered.fetch("normative_approved")
      assert_equal [true, false], recovered.fetch("training_examples").map { |row| row.fetch("output") }
      assert_equal 2, recovered.fetch("training_examples").length
    end
  end

  def test_minitest_literal_match_assertions_feed_only_bounded_substring_hypotheses
    assert_equal "approved", RailsFormal::AppRuleRecovery.literal_match_substring("/approved/")
    assert_nil RailsFormal::AppRuleRecovery.literal_match_substring("/appro.*/")
    assert_nil RailsFormal::AppRuleRecovery.literal_match_substring("/approved/i")
    assert_nil RailsFormal::AppRuleRecovery.literal_match_substring("/approved\\/later/")

    Dir.mktmpdir do |dir|
      path = File.join(dir, "label_test.rb")
      File.write(path, <<~'RUBY')
        require "minitest/autorun"
        class LabelPolicy
          def self.label(code) = { 1 => "approved", 2 => "pre-approved", 3 => "approved later" }.fetch(code)
          def self.blocked_label(code) = "blocked-#{code}"
        end
        class LabelPolicyTest < Minitest::Test
          def test_matchers
            assert_match(/approved/, LabelPolicy.label(1))
            assert_match(/approved/, LabelPolicy.label(2))
            pattern = /approved/
            assert_match(pattern, LabelPolicy.label(3))
            refute_match(/approved/, LabelPolicy.blocked_label(0))
          end
        end
      RUBY

      extracted = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
      positive = RailsFormal::AppRuleRecovery.recover_target(dir, path, "minitest", "LabelPolicy", "label")
      negative = RailsFormal::AppRuleRecovery.recover_target(dir, path, "minitest", "LabelPolicy", "blocked_label")

      assert_equal ["extracted", "extracted", "unsupported_matcher", "extracted"],
        extracted.fetch("expectations").map { |row| row.fetch("extraction_status") }
      assert_equal ["passed"] * 4, extracted.fetch("expectations").map { |row| row.fetch("execution_status") }
      assert_equal "candidates_generated", positive.fetch("status")
      assert_equal "substring", positive.fetch("domain")
      assert_equal ["approved", "pre-approved"], positive.fetch("training_examples").map { |row| row.fetch("observed") }
      assert_equal "candidates_generated", negative.fetch("status")
      assert_equal "exclude_substring", negative.fetch("domain")
      assert_equal true, negative.fetch("training_examples").first.fetch("exclude_substring")
    end
  end

  def test_minitest_assert_nil_and_refute_nil_feed_distinct_hypotheses
    Dir.mktmpdir do |dir|
      path = File.join(dir, "nil_policy_test.rb")
      File.write(path, <<~'RUBY')
        require "minitest/autorun"
        class NilPolicy
          def self.lookup(key) = key.zero? ? nil : "present"
          def self.lookup_non_nil(key) = key.zero? ? "present" : nil
        end
        class NilPolicyTest < Minitest::Test
          def test_nil_contracts
            assert_nil NilPolicy.lookup(0)
            refute_nil NilPolicy.lookup_non_nil(0)
          end
        end
      RUBY

      extracted = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
      nil_rule = RailsFormal::AppRuleRecovery.recover_target(dir, path, "minitest", "NilPolicy", "lookup")
      non_nil_rule = RailsFormal::AppRuleRecovery.recover_target(dir, path, "minitest", "NilPolicy", "lookup_non_nil")

      assert_equal ["extracted", "extracted"], extracted.fetch("expectations").map { |row| row.fetch("extraction_status") }
      assert_equal ["passed", "passed"], extracted.fetch("expectations").map { |row| row.fetch("execution_status") }
      assert_equal "candidates_generated", nil_rule.fetch("status")
      assert_equal "nil", nil_rule.fetch("domain")
      assert_equal [nil], nil_rule.fetch("training_examples").map { |row| row.fetch("observed") }
      assert_equal "candidates_generated", non_nil_rule.fetch("status")
      assert_equal "non_nil", non_nil_rule.fetch("domain")
      assert_equal "non_nil_predicate", non_nil_rule.fetch("output_interpretation")
      assert_equal [true], non_nil_rule.dig("candidates", 0, "outputs")
      assert_equal ["present"], non_nil_rule.fetch("training_examples").map { |row| row.fetch("observed") }
      assert_equal "lean_checked", non_nil_rule.fetch("lean_status")
      assert_equal false, non_nil_rule.fetch("normative_approved")
      refute_equal ["present"], non_nil_rule.dig("candidates", 0, "outputs")
    end
  end

  def test_minitest_multiple_assert_raises_classes_feed_recovery_observation
    Dir.mktmpdir do |dir|
      path = File.join(dir, "multiple_exception_test.rb")
      File.write(path, <<~'RUBY')
        require "minitest/autorun"
        class MultipleExceptionPolicy
          def self.parse(_value) = raise RuntimeError, "parse failed"
        end
        class MultipleExceptionPolicyTest < Minitest::Test
          def test_expected_exception
            assert_raises(ArgumentError, RuntimeError) do
              MultipleExceptionPolicy.parse(:input)
            end
          end
        end
      RUBY

      extracted = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
      row = extracted.fetch("expectations").fetch(0)
      observations = RailsFormal::AppRuleRecovery.recover_observations(extracted)

      assert_equal "extracted", row.fetch("extraction_status")
      assert_equal "passed", row.fetch("execution_status")
      assert_equal ["ArgumentError", "RuntimeError"], row.fetch("expected_value")
      assert_equal "RuntimeError", row.fetch("observed_value")
      assert_equal "candidates_generated", observations.fetch(0).fetch("status")
      assert_equal [["ArgumentError", "RuntimeError"]], observations.fetch(0).fetch("training_examples").map { |example| example.fetch("output") }
    end
  end

  def test_custom_assert_raises_message_pattern_is_preserved_in_recovery
    Dir.mktmpdir do |dir|
      path = File.join(dir, "custom_assert_raises.rb")
      File.write(path, <<~'RUBY')
        require "minitest/autorun"
        def assert_raises(error_class, message_pattern, description)
          yield
        rescue Exception => error
          raise unless error.is_a?(error_class)
          return if message_pattern.match?(error.message)
          raise "unexpected exception message for #{description}"
        else
          raise "expected #{error_class} for #{description}"
        end

        pattern = /expected failure/
        assert_raises(RuntimeError, pattern, "case #{1 + 1}") do
          raise RuntimeError, "expected failure from runtime"
        end
        begin
          assert_raises(RuntimeError, pattern, "negative message") do
            raise RuntimeError, "different failure from runtime"
          end
        rescue RuntimeError => error
          raise unless error.message.include?("unexpected exception message for negative message")
        end
      RUBY

      extracted = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
      rows = extracted.fetch("expectations").select { |expectation| expectation.dig("matcher", "name") == "assert_raises" }
      assert_equal 2, rows.length
      row = rows.find { |expectation| expectation.fetch("execution_status") == "passed" }
      negative = rows.find { |expectation| expectation.fetch("execution_status") == "failed" }
      refute_nil row
      refute_nil negative
      observations = RailsFormal::AppRuleRecovery.recover_observations(extracted)

      assert_equal "unsupported_expected_expression", row.fetch("extraction_status")
      assert_equal "passed", row.fetch("execution_status")
      assert_nil row.fetch("expected_value")
      assert_equal "RuntimeError", row.fetch("runtime_expected_value")
      assert_equal "observed", row.fetch("runtime_expected_value_status")
      assert_equal "/expected failure/", row.fetch("runtime_expected_exception_message_pattern")
      assert_equal "unsupported_expected_expression", negative.fetch("extraction_status")
      assert_equal "failed", negative.fetch("execution_status")
      assert_equal "/expected failure/", negative.fetch("runtime_expected_exception_message_pattern")
      assert_equal "test_failed", observations.fetch(0).fetch("status")
      assert_empty observations.fetch(0).fetch("training_examples")
    end
  end

  def test_dynamic_assert_raises_uses_the_observed_target_invocation_as_input
    Dir.mktmpdir do |dir|
      path = File.join(dir, "dynamic_assert_raises.rb")
      File.write(path, <<~'RUBY')
        class ParseFailure
          def self.parse(value)
            raise RuntimeError, "invalid #{value}"
          end
        end

        class ParseFailureTest < Minitest::Test
          def test_parse_raises
            assert_raises(RuntimeError) do
              ParseFailure.parse("bad-input")
            end
          end
        end
      RUBY

      extracted = RailsFormal::RSpecExpectationExtractor.extract_minitest(
        test_path: path, repo_root: ROOT, target_targets: [{ "class" => "ParseFailure", "method" => "parse" }]
      )
      row = extracted.fetch("expectations").fetch(0)
      observations = RailsFormal::AppRuleRecovery.recover_observations(extracted)
      example = observations.fetch(0).fetch("training_examples").fetch(0)

      assert_equal "extracted", row.fetch("extraction_status")
      assert_equal({ "class" => "ParseFailure", "method" => "parse", "args" => ["bad-input"],
                     "raised" => "RuntimeError: invalid bad-input" }, row.fetch("observed_invocation"))
      assert_equal ["bad-input"], example.fetch("input")
      assert_equal "RuntimeError", example.fetch("output")
      assert_equal "static_extraction", example.fetch("expectation_value_source")
    end
  end

  def test_output_assertion_generates_a_stream_candidate_without_using_method_return
    Dir.mktmpdir do |dir|
      path = File.join(dir, "output_policy_test.rb")
      File.write(path, <<~'RUBY')
        require "minitest/autorun"
        class OutputPolicy
          def self.emit(value) = puts(value)
        end
        class OutputPolicyTest < Minitest::Test
          def test_emits_value
            assert_output("ready\n") { OutputPolicy.emit("ready") }
          end
        end
      RUBY

      extracted = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
      expectation = extracted.fetch("expectations").fetch(0)
      recovery = RailsFormal::AppRuleRecovery.recover_target(dir, path, "minitest", "OutputPolicy", "emit")

      assert_equal "assert_output", expectation.dig("matcher", "name")
      assert_equal "extracted", expectation.fetch("extraction_status")
      assert_equal "passed", expectation.fetch("execution_status")
      assert_equal({ "stdout" => "ready\n", "stderr" => "" }, expectation.fetch("observed_value"))
      assert_equal "candidates_generated", recovery.fetch("status")
      assert_equal "lookup", recovery.fetch("domain")
      assert_equal "stdout_stderr_side_effect", recovery.fetch("output_interpretation")
      assert_equal [["ready"]], recovery.fetch("training_examples").map { |row| row.fetch("input") }
      assert_equal({ "stdout" => "ready\n", "stderr" => "" }, recovery.dig("candidates", 0, "table", 0, "output"))
      assert_equal "stdout_stderr_side_effect", recovery.dig("candidates", 0, "output_interpretation")
      assert_equal "lean_checked", recovery.fetch("lean_status")
      assert_equal "ready\n", recovery.dig("candidates", 0, "table", 0, "output", "stdout")
      assert_equal false, recovery.fetch("normative_approved")
    end
  end

  def test_output_assertion_fails_closed_for_multiple_target_calls
    ["OutputPolicy.emit(\"a\"); OutputPolicy.emit(\"b\")"].each do |body|
      Dir.mktmpdir do |dir|
        path = File.join(dir, "output_policy_test.rb")
        File.write(path, <<~RUBY)
          require "minitest/autorun"
          class OutputPolicy
            def self.emit(value) = puts(value)
          end
          class OutputPolicyTest < Minitest::Test
            def test_emits_value(value = "ready")
              assert_output("ready\\n") { #{body} }
            end
          end
        RUBY
        recovery = RailsFormal::AppRuleRecovery.recover_target(dir, path, "minitest", "OutputPolicy", "emit")

        assert_equal "missing_example", recovery.fetch("status")
        assert_equal [], recovery.fetch("training_examples")
        assert_equal false, recovery.fetch("normative_approved")
      end
    end
  end

  def test_output_assertion_samples_a_dynamic_argument_from_one_observed_target_call
    Dir.mktmpdir do |dir|
      path = File.join(dir, "dynamic_output_policy_test.rb")
      File.write(path, <<~'RUBY')
        require "minitest/autorun"
        class OutputPolicy
          def self.emit(value) = puts(value)
        end
        class OutputPolicyTest < Minitest::Test
          def test_emits_value
            value = "runtime value"
            assert_output("runtime value\n") { OutputPolicy.emit(value) }
          end
        end
      RUBY
      extracted = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path, repo_root: ROOT)
      expectation = extracted.fetch("expectations").fetch(0)
      recovery = RailsFormal::AppRuleRecovery.recover_target(dir, path, "minitest", "OutputPolicy", "emit")

      assert_equal false, expectation.dig("block_target", "all_args_literal")
      assert_equal "passed", expectation.fetch("execution_status")
      assert_equal "candidates_generated", recovery.fetch("status")
      assert_equal [["runtime value"]], recovery.fetch("training_examples").map { |row| row.fetch("input") }
      assert_equal "stdout_stderr_side_effect", recovery.fetch("output_interpretation")
      assert_equal({ "stdout" => "runtime value\n", "stderr" => "" }, recovery.dig("candidates", 0, "table", 0, "output"))
      assert_equal "lean_checked", recovery.fetch("lean_status")
      assert_equal false, recovery.fetch("normative_approved")
    end
  end

  def test_output_assertion_rejects_a_non_serializable_dynamic_argument
    Dir.mktmpdir do |dir|
      path = File.join(dir, "opaque_output_policy_test.rb")
      File.write(path, <<~'RUBY')
        require "minitest/autorun"
        class OutputPolicy
          def self.emit(value) = puts(value)
        end
        class OutputPolicyTest < Minitest::Test
          def test_emits_value
            value = Object.new
            assert_output(/#<Object/) { OutputPolicy.emit(value) }
          end
        end
      RUBY
      recovery = RailsFormal::AppRuleRecovery.recover_target(dir, path, "minitest", "OutputPolicy", "emit")

      assert_equal "missing_example", recovery.fetch("status")
      assert_equal [], recovery.fetch("training_examples")
      assert_equal false, recovery.fetch("normative_approved")
    end
  end

  def test_output_assertions_with_same_input_and_different_streams_are_contradictory
    Dir.mktmpdir do |dir|
      path = File.join(dir, "stateful_output_policy_test.rb")
      File.write(path, <<~'RUBY')
        require "minitest/autorun"
        class OutputPolicy
          @calls = 0
          def self.emit(value)
            @calls += 1
            puts(@calls == 1 ? "first" : "second")
          end
        end
        class OutputPolicyTest < Minitest::Test
          def test_emits_stateful_value
            assert_output("first\n") { OutputPolicy.emit("same input") }
            assert_output("second\n") { OutputPolicy.emit("same input") }
          end
        end
      RUBY
      recovery = RailsFormal::AppRuleRecovery.recover_target(dir, path, "minitest", "OutputPolicy", "emit")

      assert_equal "contradictory_expectations", recovery.fetch("status")
      assert_equal "stdout_stderr_side_effect", recovery.fetch("output_interpretation")
      assert_equal [["same input"], ["same input"]], recovery.fetch("training_examples").map { |row| row.fetch("input") }
      assert_equal ["first\n", "second\n"], recovery.fetch("training_examples").map { |row| row.dig("output", "stdout") }
      assert_equal false, recovery.fetch("normative_approved")
    end
  end

  def test_have_attributes_recovery_does_not_treat_observed_object_as_specified
    Dir.mktmpdir do |dir|
      impl = File.join(dir, "attr_policy.rb")
      spec = File.join(dir, "attr_policy_spec.rb")
      File.write(impl, "class AttrPolicy; Point = Struct.new(:n, :m); def self.lookup(key) = Point.new(1, 9); end")
      File.write(spec, <<~SPEC)
        require_relative "attr_policy"
        RSpec.describe AttrPolicy do
          it "asserts attributes" do
            expect(AttrPolicy.lookup(1)).to have_attributes(n: 1)
          end
        end
      SPEC
      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "AttrPolicy", "lookup")
      assert_equal "candidates_generated", recovered.fetch("status")
      assert_equal "have_attributes", recovered.fetch("domain")
      assert_equal [{ "n" => 1 }], recovered.dig("candidates", 0, "outputs")
      refute_equal [recovered.fetch("training_examples").first.fetch("observed")], recovered.dig("candidates", 0, "outputs")
      assert_equal "lean_checked", recovered.fetch("lean_status")
      assert_equal false, recovered.fetch("normative_approved")
    end
  end

  def test_include_odd_positive_zero_recovery_does_not_treat_observed_array_as_specified
    Dir.mktmpdir do |dir|
      impl = File.join(dir, "flags.rb")
      spec = File.join(dir, "flags_spec.rb")
      File.write(impl, "class Flags; def self.ok?(code) = [1, 0]; end")
      File.write(spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes an odd member, a positive member, and a zero member" do
            expect(Flags.ok?(1)).to include(be_odd, be_positive, be_zero)
          end
        end
      SPEC
      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", recovered.fetch("status")
      assert_equal "include_odd_positive_zero", recovered.fetch("domain")
      refute_equal "include_odd_zero", recovered.fetch("domain")
      refute_equal [1, 0], recovered.dig("training_examples", 0, "output")
      assert_equal ["odd_positive_zero"], recovered.fetch("training_examples").map { |row| row["parity"] }
      assert_equal "lean_checked", recovered.fetch("lean_status")
      assert_equal false, recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [1]; end")
      failed = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Flags", "ok?")
      assert_equal "test_failed", failed.fetch("status")
      refute_equal "candidates_generated", failed.fetch("status")
      assert_equal false, failed.fetch("normative_approved")

      pair_spec = File.join(dir, "pair_spec.rb")
      File.write(impl, "class Flags; def self.ok?(code) = [1]; end")
      File.write(pair_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes an odd member and a positive member" do
            expect(Flags.ok?(1)).to include(be_odd, be_positive)
          end
        end
      SPEC
      pair = RailsFormal::AppRuleRecovery.recover_target(dir, pair_spec, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", pair.fetch("status")
      refute_equal "include_odd_positive_zero", pair["domain"]
      assert_equal "missing_example", pair.fetch("status")
      assert_equal false, pair.fetch("normative_approved")
    end
  end

  def test_include_odd_negative_zero_recovery_does_not_treat_observed_array_as_specified
    Dir.mktmpdir do |dir|
      impl = File.join(dir, "flags.rb")
      spec = File.join(dir, "flags_spec.rb")
      File.write(impl, "class Flags; def self.ok?(code) = [-1, 0]; end")
      File.write(spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes an odd member, a negative member, and a zero member" do
            expect(Flags.ok?(1)).to include(be_odd, be_negative, be_zero)
          end
        end
      SPEC
      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", recovered.fetch("status")
      assert_equal "include_odd_negative_zero", recovered.fetch("domain")
      refute_equal "include_odd_zero", recovered.fetch("domain")
      refute_equal [-1, 0], recovered.dig("training_examples", 0, "output")
      assert_equal ["odd_negative_zero"], recovered.fetch("training_examples").map { |row| row["parity"] }
      assert_equal "lean_checked", recovered.fetch("lean_status")
      assert_equal false, recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [-1]; end")
      failed = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Flags", "ok?")
      assert_equal "test_failed", failed.fetch("status")
      refute_equal "candidates_generated", failed.fetch("status")
      assert_equal false, failed.fetch("normative_approved")

      pair_spec = File.join(dir, "pair_spec.rb")
      File.write(pair_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes an odd member and a negative member" do
            expect(Flags.ok?(1)).to include(be_odd, be_negative)
          end
        end
      SPEC
      pair = RailsFormal::AppRuleRecovery.recover_target(dir, pair_spec, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", pair.fetch("status")
      refute_equal "include_odd_negative_zero", pair["domain"]
      assert_equal "missing_example", pair.fetch("status")
      assert_equal false, pair.fetch("normative_approved")
    end
  end

  def test_include_even_positive_zero_recovery_does_not_treat_observed_array_as_specified
    Dir.mktmpdir do |dir|
      impl = File.join(dir, "flags.rb")
      spec = File.join(dir, "flags_spec.rb")
      File.write(impl, "class Flags; def self.ok?(code) = [1, 0]; end")
      File.write(spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes an even member, a positive member, and a zero member" do
            expect(Flags.ok?(1)).to include(be_even, be_positive, be_zero)
          end
        end
      SPEC
      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", recovered.fetch("status")
      assert_equal "include_even_positive_zero", recovered.fetch("domain")
      refute_equal "include_positive_zero", recovered.fetch("domain")
      refute_equal [1, 0], recovered.dig("training_examples", 0, "output")
      assert_equal ["even_positive_zero"], recovered.fetch("training_examples").map { |row| row["parity"] }
      assert_equal "lean_checked", recovered.fetch("lean_status")
      assert_equal false, recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [1]; end")
      failed = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Flags", "ok?")
      assert_equal "test_failed", failed.fetch("status")
      refute_equal "candidates_generated", failed.fetch("status")
      assert_equal false, failed.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [2]; end")
      pair_spec = File.join(dir, "pair_spec.rb")
      File.write(pair_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes an even member and a positive member" do
            expect(Flags.ok?(1)).to include(be_even, be_positive)
          end
        end
      SPEC
      pair = RailsFormal::AppRuleRecovery.recover_target(dir, pair_spec, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", pair.fetch("status")
      refute_equal "include_even_positive_zero", pair["domain"]
      assert_equal "missing_example", pair.fetch("status")
      assert_equal false, pair.fetch("normative_approved")
    end
  end

  def test_include_even_negative_zero_recovery_does_not_treat_observed_array_as_specified
    Dir.mktmpdir do |dir|
      impl = File.join(dir, "flags.rb")
      spec = File.join(dir, "flags_spec.rb")
      File.write(impl, "class Flags; def self.ok?(code) = [-1, 0]; end")
      File.write(spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes an even member, a negative member, and a zero member" do
            expect(Flags.ok?(1)).to include(be_even, be_negative, be_zero)
          end
        end
      SPEC
      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", recovered.fetch("status")
      assert_equal "include_even_negative_zero", recovered.fetch("domain")
      refute_equal "include_negative_zero", recovered.fetch("domain")
      refute_equal [-1, 0], recovered.dig("training_examples", 0, "output")
      assert_equal ["even_negative_zero"], recovered.fetch("training_examples").map { |row| row["parity"] }
      assert_equal "lean_checked", recovered.fetch("lean_status")
      assert_equal false, recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [-1]; end")
      failed = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Flags", "ok?")
      assert_equal "test_failed", failed.fetch("status")
      refute_equal "candidates_generated", failed.fetch("status")
      assert_equal false, failed.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [-2]; end")
      pair_spec = File.join(dir, "pair_spec.rb")
      File.write(pair_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes an even member and a negative member" do
            expect(Flags.ok?(1)).to include(be_even, be_negative)
          end
        end
      SPEC
      pair = RailsFormal::AppRuleRecovery.recover_target(dir, pair_spec, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", pair.fetch("status")
      refute_equal "include_even_negative_zero", pair["domain"]
      assert_equal "missing_example", pair.fetch("status")
      assert_equal false, pair.fetch("normative_approved")
    end
  end

  def test_include_odd_even_positive_recovery_does_not_treat_observed_array_as_specified
    Dir.mktmpdir do |dir|
      impl = File.join(dir, "flags.rb")
      spec = File.join(dir, "flags_spec.rb")
      File.write(impl, "class Flags; def self.ok?(code) = [1, 2]; end")
      File.write(spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes an odd member, an even member, and a positive member" do
            expect(Flags.ok?(1)).to include(be_odd, be_even, be_positive)
          end
        end
      SPEC
      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", recovered.fetch("status")
      assert_equal "include_odd_even_positive", recovered.fetch("domain")
      refute_equal "include_odd_even", recovered.fetch("domain")
      refute_equal [1, 2], recovered.dig("training_examples", 0, "output")
      assert_equal ["odd_even_positive"], recovered.fetch("training_examples").map { |row| row["parity"] }
      assert_equal "lean_checked", recovered.fetch("lean_status")
      assert_equal false, recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [1]; end")
      failed = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Flags", "ok?")
      assert_equal "test_failed", failed.fetch("status")
      refute_equal "candidates_generated", failed.fetch("status")
      assert_equal false, failed.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [1]; end")
      pair_spec = File.join(dir, "pair_spec.rb")
      File.write(pair_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes an odd member and a positive member" do
            expect(Flags.ok?(1)).to include(be_odd, be_positive)
          end
        end
      SPEC
      pair = RailsFormal::AppRuleRecovery.recover_target(dir, pair_spec, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", pair.fetch("status")
      refute_equal "include_odd_even_positive", pair["domain"]
      assert_equal "missing_example", pair.fetch("status")
      assert_equal false, pair.fetch("normative_approved")
    end
  end

  def test_include_odd_even_negative_recovery_does_not_treat_observed_array_as_specified
    Dir.mktmpdir do |dir|
      impl = File.join(dir, "flags.rb")
      spec = File.join(dir, "flags_spec.rb")
      File.write(impl, "class Flags; def self.ok?(code) = [1, -2]; end")
      File.write(spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes an odd member, an even member, and a negative member" do
            expect(Flags.ok?(1)).to include(be_odd, be_even, be_negative)
          end
        end
      SPEC
      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", recovered.fetch("status")
      assert_equal "include_odd_even_negative", recovered.fetch("domain")
      refute_equal "include_odd_even", recovered.fetch("domain")
      refute_equal [1, -2], recovered.dig("training_examples", 0, "output")
      assert_equal ["odd_even_negative"], recovered.fetch("training_examples").map { |row| row["parity"] }
      assert_equal "lean_checked", recovered.fetch("lean_status")
      assert_equal false, recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [1]; end")
      failed = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Flags", "ok?")
      assert_equal "test_failed", failed.fetch("status")
      refute_equal "candidates_generated", failed.fetch("status")
      assert_equal false, failed.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [-1]; end")
      pair_spec = File.join(dir, "pair_spec.rb")
      File.write(pair_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes an odd member and a negative member" do
            expect(Flags.ok?(1)).to include(be_odd, be_negative)
          end
        end
      SPEC
      pair = RailsFormal::AppRuleRecovery.recover_target(dir, pair_spec, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", pair.fetch("status")
      refute_equal "include_odd_even_negative", pair["domain"]
      assert_equal "missing_example", pair.fetch("status")
      assert_equal false, pair.fetch("normative_approved")
    end
  end

  def test_include_odd_positive_negative_recovery_does_not_treat_observed_array_as_specified
    Dir.mktmpdir do |dir|
      impl = File.join(dir, "flags.rb")
      spec = File.join(dir, "flags_spec.rb")
      File.write(impl, "class Flags; def self.ok?(code) = [1, -1]; end")
      File.write(spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes an odd member, a positive member, and a negative member" do
            expect(Flags.ok?(1)).to include(be_odd, be_positive, be_negative)
          end
        end
      SPEC
      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", recovered.fetch("status")
      assert_equal "include_odd_positive_negative", recovered.fetch("domain")
      refute_equal "include_positive_negative", recovered.fetch("domain")
      refute_equal [1, -1], recovered.dig("training_examples", 0, "output")
      assert_equal ["odd_positive_negative"], recovered.fetch("training_examples").map { |row| row["parity"] }
      assert_equal "lean_checked", recovered.fetch("lean_status")
      assert_equal false, recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [1]; end")
      failed = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Flags", "ok?")
      assert_equal "test_failed", failed.fetch("status")
      refute_equal "candidates_generated", failed.fetch("status")
      assert_equal false, failed.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [1]; end")
      pair_spec = File.join(dir, "pair_spec.rb")
      File.write(pair_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes an odd member and a positive member" do
            expect(Flags.ok?(1)).to include(be_odd, be_positive)
          end
        end
      SPEC
      pair = RailsFormal::AppRuleRecovery.recover_target(dir, pair_spec, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", pair.fetch("status")
      refute_equal "include_odd_positive_negative", pair["domain"]
      assert_equal "missing_example", pair.fetch("status")
      assert_equal false, pair.fetch("normative_approved")
    end
  end

  def test_include_even_positive_negative_recovery_does_not_treat_observed_array_as_specified
    Dir.mktmpdir do |dir|
      impl = File.join(dir, "flags.rb")
      spec = File.join(dir, "flags_spec.rb")
      File.write(impl, "class Flags; def self.ok?(code) = [2, -2]; end")
      File.write(spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes an even member, a positive member, and a negative member" do
            expect(Flags.ok?(1)).to include(be_even, be_positive, be_negative)
          end
        end
      SPEC
      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", recovered.fetch("status")
      assert_equal "include_even_positive_negative", recovered.fetch("domain")
      refute_equal "include_positive_negative", recovered.fetch("domain")
      refute_equal [2, -2], recovered.dig("training_examples", 0, "output")
      assert_equal ["even_positive_negative"], recovered.fetch("training_examples").map { |row| row["parity"] }
      assert_equal "lean_checked", recovered.fetch("lean_status")
      assert_equal false, recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [1, -1]; end")
      failed = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Flags", "ok?")
      assert_equal "test_failed", failed.fetch("status")
      refute_equal "candidates_generated", failed.fetch("status")
      assert_equal false, failed.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [2]; end")
      pair_spec = File.join(dir, "pair_spec.rb")
      File.write(pair_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes an even member and a positive member" do
            expect(Flags.ok?(1)).to include(be_even, be_positive)
          end
        end
      SPEC
      pair = RailsFormal::AppRuleRecovery.recover_target(dir, pair_spec, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", pair.fetch("status")
      refute_equal "include_even_positive_negative", pair["domain"]
      assert_equal "missing_example", pair.fetch("status")
      assert_equal false, pair.fetch("normative_approved")
    end
  end

  def test_cover_recovery_does_not_treat_observed_range_as_specified
    Dir.mktmpdir do |dir|
      impl = File.join(dir, "ranges.rb")
      spec = File.join(dir, "ranges_spec.rb")
      File.write(impl, "class Ranges; def self.span(code) = (1..3); end")
      File.write(spec, <<~SPEC)
        require_relative "ranges"
        RSpec.describe Ranges do
          it "covers two" do
            expect(Ranges.span(1)).to cover(2)
          end
        end
      SPEC
      observed = { "type" => "range", "begin" => 1, "end" => 3, "exclusive" => false }
      assert_equal true, (1..3).cover?(2)
      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Ranges", "span")
      assert_equal "candidates_generated", recovered.fetch("status")
      assert_equal "cover", recovered.fetch("domain")
      refute_equal "lookup", recovered.fetch("domain")
      refute_equal observed, recovered.dig("training_examples", 0, "output")
      assert_equal [2], recovered.fetch("training_examples").map { |row| row["output"] }
      assert_equal [observed], recovered.fetch("training_examples").map { |row| row["observed"] }
      assert_equal "lean_checked", recovered.fetch("lean_status")
      assert_equal false, recovered.fetch("normative_approved")

      File.write(impl, "class Ranges; def self.span(code) = (5..7); end")
      failed = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Ranges", "span")
      assert_equal "test_failed", failed.fetch("status")
      refute_equal "candidates_generated", failed.fetch("status")
      assert_equal false, failed.fetch("normative_approved")

      File.write(impl, "class Ranges; def self.span(code) = (1.0..3.0); end")
      float_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Ranges", "span")
      refute_equal "candidates_generated", float_recovered.fetch("status")
      refute_equal "cover", float_recovered["domain"]
      assert_equal false, float_recovered.fetch("normative_approved")

      File.write(impl, "class Ranges; def self.span(code) = (1..3); end")
      not_cover_spec = File.join(dir, "not_cover_spec.rb")
      File.write(not_cover_spec, <<~SPEC)
        require_relative "ranges"
        RSpec.describe Ranges do
          it "does not cover four" do
            expect(Ranges.span(1)).not_to cover(4)
          end
        end
      SPEC
      not_cover = RailsFormal::AppRuleRecovery.recover_target(dir, not_cover_spec, "rspec", "Ranges", "span")
      refute_equal "candidates_generated", not_cover.fetch("status")
      refute_equal "cover", not_cover["domain"]
      assert_equal "missing_example", not_cover.fetch("status")
      assert_equal false, not_cover.fetch("normative_approved")
    end
  end

  def test_respond_to_recovery_does_not_treat_observed_return_as_specified
    Dir.mktmpdir do |dir|
      impl = File.join(dir, "words.rb")
      spec = File.join(dir, "words_spec.rb")
      File.write(impl, "class Words; def self.word(code) = \"alpha\"; end")
      File.write(spec, <<~SPEC)
        require_relative "words"
        RSpec.describe Words do
          it "responds to upcase" do
            expect(Words.word(1)).to respond_to(:upcase)
          end
        end
      SPEC
      assert_equal true, "alpha".respond_to?(:upcase)
      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Words", "word")
      assert_equal "candidates_generated", recovered.fetch("status")
      assert_equal "respond_to", recovered.fetch("domain")
      refute_equal "lookup", recovered.fetch("domain")
      refute_equal "alpha", recovered.dig("training_examples", 0, "output")
      assert_equal ["upcase"], recovered.fetch("training_examples").map { |row| row["output"] }
      assert_equal ["alpha"], recovered.fetch("training_examples").map { |row| row["observed"] }
      assert_equal "lean_checked", recovered.fetch("lean_status")
      assert_equal false, recovered.fetch("normative_approved")

      File.write(impl, "class Words; def self.word(code) = 1; end")
      failed = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Words", "word")
      assert_equal "test_failed", failed.fetch("status")
      refute_equal "candidates_generated", failed.fetch("status")
      assert_equal false, failed.fetch("normative_approved")

      File.write(impl, "class Words; def self.word(code) = /zz/; end")
      regexp_spec = File.join(dir, "regexp_spec.rb")
      File.write(regexp_spec, <<~SPEC)
        require_relative "words"
        RSpec.describe Words do
          it "regexp responds to source" do
            expect(Words.word(1)).to respond_to(:source)
          end
        end
      SPEC
      regexp_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, regexp_spec, "rspec", "Words", "word")
      refute_equal "candidates_generated", regexp_recovered.fetch("status")
      refute_equal "respond_to", regexp_recovered["domain"]
      assert_equal false, regexp_recovered.fetch("normative_approved")

      File.write(impl, "class Words; def self.word(code) = \"alpha\"; end")
      not_spec = File.join(dir, "not_respond_to_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "words"
        RSpec.describe Words do
          it "does not respond to missing" do
            expect(Words.word(1)).not_to respond_to(:missing_method_xyz)
          end
        end
      SPEC
      not_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, not_spec, "rspec", "Words", "word")
      refute_equal "candidates_generated", not_recovered.fetch("status")
      refute_equal "respond_to", not_recovered["domain"]
      assert_equal "missing_example", not_recovered.fetch("status")
      assert_equal false, not_recovered.fetch("normative_approved")
    end
  end

  def test_empty_recovery_does_not_treat_observed_return_as_specified
    Dir.mktmpdir do |dir|
      impl = File.join(dir, "bags.rb")
      spec = File.join(dir, "bags_spec.rb")
      File.write(impl, "class Bags; def self.items(code) = []; end")
      File.write(spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "is empty" do
            expect(Bags.items(1)).to be_empty
          end
        end
      SPEC
      assert_equal true, [].empty?
      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Bags", "items")
      assert_equal "candidates_generated", recovered.fetch("status")
      assert_equal "empty", recovered.fetch("domain")
      refute_equal "lookup", recovered.fetch("domain")
      refute_equal [], recovered.dig("training_examples", 0, "output")
      assert_equal ["empty"], recovered.fetch("training_examples").map { |row| row["output"] }
      assert_equal [[]], recovered.fetch("training_examples").map { |row| row["observed"] }
      assert_equal "lean_checked", recovered.fetch("lean_status")
      assert_equal false, recovered.fetch("normative_approved")

      File.write(impl, "class Bags; def self.items(code) = [1]; end")
      failed = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Bags", "items")
      assert_equal "test_failed", failed.fetch("status")
      refute_equal "candidates_generated", failed.fetch("status")
      assert_equal false, failed.fetch("normative_approved")

      File.write(impl, "class Bags; def self.items(code) = [1]; end")
      not_spec = File.join(dir, "not_empty_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "is not empty" do
            expect(Bags.items(1)).not_to be_empty
          end
        end
      SPEC
      not_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, not_spec, "rspec", "Bags", "items")
      refute_equal "candidates_generated", not_recovered.fetch("status")
      refute_equal "empty", not_recovered["domain"]
      assert_equal "missing_example", not_recovered.fetch("status")
      assert_equal false, not_recovered.fetch("normative_approved")
    end
  end

  def test_frozen_recovery_does_not_treat_observed_return_as_specified
    Dir.mktmpdir do |dir|
      impl = File.join(dir, "bags.rb")
      spec = File.join(dir, "bags_spec.rb")
      File.write(impl, 'class Bags; def self.items(code) = "x".freeze; end')
      File.write(spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "is frozen" do
            expect(Bags.items(1)).to be_frozen
          end
        end
      SPEC
      assert_equal true, "x".freeze.frozen?
      refute_equal true, (+"x").frozen?
      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Bags", "items")
      assert_equal "candidates_generated", recovered.fetch("status")
      assert_equal "frozen", recovered.fetch("domain")
      refute_equal "lookup", recovered.fetch("domain")
      refute_equal "x", recovered.dig("training_examples", 0, "output")
      assert_equal ["frozen"], recovered.fetch("training_examples").map { |row| row["output"] }
      assert_equal ["x"], recovered.fetch("training_examples").map { |row| row["observed"] }
      assert_equal [true], recovered.fetch("training_examples").map { |row| row["observed_frozen"] }
      assert_equal "lean_checked", recovered.fetch("lean_status")
      assert_equal false, recovered.fetch("normative_approved")

      File.write(impl, 'class Bags; def self.items(code) = +"x"; end')
      failed = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Bags", "items")
      assert_equal "test_failed", failed.fetch("status")
      refute_equal "candidates_generated", failed.fetch("status")
      assert_equal false, failed.fetch("normative_approved")

      not_spec = File.join(dir, "not_frozen_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "is not frozen" do
            expect(Bags.items(1)).not_to be_frozen
          end
        end
      SPEC
      not_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, not_spec, "rspec", "Bags", "items")
      refute_equal "candidates_generated", not_recovered.fetch("status")
      refute_equal "frozen", not_recovered["domain"]
      assert_equal "missing_example", not_recovered.fetch("status")
      assert_equal false, not_recovered.fetch("normative_approved")
    end
  end

  def test_exist_recovery_does_not_treat_observed_return_as_specified
    require "pathname"
    Dir.mktmpdir do |dir|
      present = File.join(dir, "present.txt")
      missing = File.join(dir, "missing.txt")
      File.write(present, "x")
      impl = File.join(dir, "bags.rb")
      spec = File.join(dir, "bags_spec.rb")
      File.write(impl, "require 'pathname'\nclass Bags; def self.items(code) = Pathname.new(#{present.inspect}); end")
      File.write(spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "exists" do
            expect(Bags.items(1)).to exist
          end
        end
      SPEC
      assert_equal true, Pathname.new(present).exist?
      assert_equal false, Pathname.new(missing).exist?
      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Bags", "items")
      assert_equal "candidates_generated", recovered.fetch("status")
      assert_equal "exist", recovered.fetch("domain")
      refute_equal "lookup", recovered.fetch("domain")
      refute_equal present, recovered.dig("training_examples", 0, "output")
      assert_equal ["exist"], recovered.fetch("training_examples").map { |row| row["output"] }
      assert_nil recovered.dig("training_examples", 0, "observed")
      assert_equal [true], recovered.fetch("training_examples").map { |row| row["observed_exist"] }
      assert_equal "lean_checked", recovered.fetch("lean_status")
      assert_equal false, recovered.fetch("normative_approved")

      File.write(impl, "require 'pathname'\nclass Bags; def self.items(code) = Pathname.new(#{missing.inspect}); end")
      failed = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Bags", "items")
      assert_equal "test_failed", failed.fetch("status")
      refute_equal "candidates_generated", failed.fetch("status")
      assert_equal false, failed.fetch("normative_approved")

      not_spec = File.join(dir, "not_exist_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "does not exist" do
            expect(Bags.items(1)).not_to exist
          end
        end
      SPEC
      not_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, not_spec, "rspec", "Bags", "items")
      refute_equal "candidates_generated", not_recovered.fetch("status")
      refute_equal "exist", not_recovered["domain"]
      assert_equal "missing_example", not_recovered.fetch("status")
      assert_equal false, not_recovered.fetch("normative_approved")
    end
  end

  def test_instance_and_kind_recovery_uses_the_live_class_without_pinning_the_serialized_return
    Dir.mktmpdir do |dir|
      impl = File.join(dir, "bags.rb")
      spec = File.join(dir, "bags_spec.rb")
      File.write(impl, 'class Bags; def self.items(code) = "x"; end')
      File.write(spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "is a string instance" do
            expect(Bags.items(1)).to be_an_instance_of(String)
          end
        end
      SPEC
      token = Class.new(String).new("x")
      assert_equal true, "x".instance_of?(String)
      refute_equal true, token.instance_of?(String)
      assert_equal true, token.is_a?(String)
      assert_equal "x", JSON.parse(JSON.generate(token))
      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Bags", "items")
      assert_equal "candidates_generated", recovered.fetch("status")
      assert_equal "instance_of", recovered.fetch("domain")
      refute_equal "lookup", recovered.fetch("domain")
      refute_equal "x", recovered.dig("training_examples", 0, "output")
      assert_equal ["instance_of"], recovered.fetch("training_examples").map { |row| row["output"] }
      assert_equal ["String"], recovered.fetch("training_examples").map { |row| row["observed_class"] }
      assert_equal "lean_checked", recovered.fetch("lean_status")
      assert_equal false, recovered.fetch("normative_approved")

      File.write(impl, <<~RUBY)
        class Token < String; end
        class Bags; def self.items(code) = Token.new("x"); end
      RUBY
      token_spec = File.join(dir, "token_spec.rb")
      File.write(token_spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "is a Token instance" do
            expect(Bags.items(1)).to be_an_instance_of(Token)
          end
        end
      SPEC
      token_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, token_spec, "rspec", "Bags", "items")
      assert_equal "candidates_generated", token_recovered.fetch("status")
      assert_equal "instance_of", token_recovered.fetch("domain")
      assert_equal ["Token"], token_recovered.fetch("training_examples").map { |row| row["observed_class"] }
      refute_equal ["String"], token_recovered.fetch("training_examples").map { |row| row["observed_class"] }
      assert_equal "x", token_recovered.dig("training_examples", 0, "observed")
      assert_equal false, token_recovered.fetch("normative_approved")

      kind_spec = File.join(dir, "kind_spec.rb")
      File.write(kind_spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "is a kind of String" do
            expect(Bags.items(1)).to be_a_kind_of(String)
          end
        end
      SPEC
      kind_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, kind_spec, "rspec", "Bags", "items")
      assert_equal "candidates_generated", kind_recovered.fetch("status")
      assert_equal "kind_of", kind_recovered.fetch("domain")
      assert_equal ["Token"], kind_recovered.fetch("training_examples").map { |row| row["observed_class"] }
      assert_includes kind_recovered.dig("training_examples", 0, "observed_ancestors"), "String"
      assert_equal "lean_checked", kind_recovered.fetch("lean_status")
      assert_equal false, kind_recovered.fetch("normative_approved")

      File.write(impl, 'class Bags; def self.items(code) = "x"; end')
      failed_spec = File.join(dir, "failed_spec.rb")
      File.write(failed_spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "claims integer instance" do
            expect(Bags.items(1)).to be_an_instance_of(Integer)
          end
        end
      SPEC
      failed = RailsFormal::AppRuleRecovery.recover_target(dir, failed_spec, "rspec", "Bags", "items")
      assert_equal "test_failed", failed.fetch("status")
      refute_equal "candidates_generated", failed.fetch("status")
      assert_equal false, failed.fetch("normative_approved")

      not_spec = File.join(dir, "not_spec.rb")
      File.write(not_spec, <<~SPEC)
        require_relative "bags"
        RSpec.describe Bags do
          it "is not an integer" do
            expect(Bags.items(1)).not_to be_an_instance_of(Integer)
          end
        end
      SPEC
      not_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, not_spec, "rspec", "Bags", "items")
      refute_equal "candidates_generated", not_recovered.fetch("status")
      refute_equal "instance_of", not_recovered["domain"]
      assert_equal "missing_example", not_recovered.fetch("status")
      assert_equal false, not_recovered.fetch("normative_approved")
    end
  end

  def test_consumer_recovers_approval_policy_hypotheses_without_normative_approval
    consumer = File.join(ROOT, "test/fixtures/rails_demo/neutral_rails_consumer")
    out, err, status = recover(consumer)
    refute_empty out, err
    report = JSON.parse(out)
    targets = report.fetch("tests").flat_map { |row| row.fetch("targets") }
    methods = targets.map { |row| row["method"] }
    assert_includes methods, "can_request?"
    assert_includes methods, "can_approve?"
    assert_includes methods, "can_sync?"
    authorization = targets.find { |row| row["class"] == "ApprovalAuthorization" && row["method"] == "can_approve?" }
    refute_nil authorization
    assert_operator authorization.fetch("training_examples").length, :>, 32
    assert_equal "ambiguity_witness_found", authorization.dig("distinction", "status")
    assert_equal "lean_checked", authorization.dig("distinction", "proof", "status")
    assert_equal %w[base_unobserved alternative_records_witness alternative_preserves_observations completions_differ],
                 authorization.dig("distinction", "proof", "theorem_names")
    targets.select { |row| row["class"] == "ApprovalPolicy" }.each do |target|
      assert_equal "candidates_generated", target["status"]
      assert_equal "lean_checked", target["lean_status"]
      assert_equal false, target["normative_approved"]
      refute_empty target["training_examples"]
    end
    assert_equal 0, status.exitstatus
    assert_equal "recovered_hypotheses", report["status"]
    assert_equal false, report["normative_approved"]
    refute_equal true, report["normative_approved"]

    Dir.mktmpdir do |dir|
      FileUtils.cp_r(Dir.glob(File.join(consumer, "*")), dir)
      path = File.join(dir, "app/policies/approval_policy.rb")
      File.write(path, File.read(path).sub(
        '!actor.nil? && actor.role == "member" && actor.tenant_key == tenant_key',
        "true"
      ))
      mutated_out, _mutated_err, mutated_status = recover(dir)
      mutated = JSON.parse(mutated_out)
      assert_equal 1, mutated_status.exitstatus
      assert_equal "incomplete", mutated["status"]
      refute_equal "recovered_hypotheses", mutated["status"]
      assert_equal false, mutated["normative_approved"]
    end

    Dir.mktmpdir do |dir|
      FileUtils.cp_r(Dir.glob(File.join(consumer, "*")), dir)
      File.write(File.join(dir, "test/approval_test.rb"), <<~'RUBY')
        class ApprovalTest
          def test_neutral_consumer_is_inventoried
            assert true
          end
        end
      RUBY
      stub_out, _stub_err, stub_status = recover(dir)
      stub = JSON.parse(stub_out)
      minitest = stub.fetch("tests").find { |row| row["path"] == "test/approval_test.rb" }
      assert_empty minitest.fetch("targets")
      assert_equal 1, stub_status.exitstatus
      assert_equal "incomplete", stub["status"]
      refute_equal "recovered_hypotheses", stub["status"]
    end
  end

  def test_contain_exactly_recovery_does_not_treat_unsupported_or_observed_order_as_success
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "tags_spec.rb")
      File.write(spec, <<~'SPEC')
        class Tags
          def self.for(code) = code == 1 ? [2, 1] : [9]
        end
        RSpec.describe Tags do
          it "returns known members" do
            expect(Tags.for(1)).to contain_exactly(1, 2)
            expect(Tags.for(0)).to contain_exactly(9)
          end
        end
      SPEC
      work1 = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "Tags", target_method: "for", repo_root: ROOT
      )
      work1_row = work1.fetch("expectations").find { |row| row.dig("operation", "args") == [1] }
      independent = [2, 1]
      assert_equal "extracted", work1_row["extraction_status"]
      assert_equal [1, 2], work1_row["expected_value"]
      assert_equal [2, 1], work1_row["observed_value"]
      refute_equal [1, 2], work1_row["observed_value"]
      assert_equal true, independent.tally == [1, 2].tally
      refute_equal [1, 2], independent

      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Tags", "for")
      assert_equal "candidates_generated", recovered["status"]
      assert_equal "collection", recovered["domain"]
      refute_equal "lookup", recovered["domain"]
      assert_equal false, recovered["normative_approved"]
      assert_operator Array(recovered["surviving_candidate_ids"]).size, :>=, 2
      refute_equal [2, 1], recovered.dig("training_examples", 0, "members")
      assert_equal [1, 2], recovered.dig("training_examples", 0, "members")
      assert_equal [2, 1], recovered.dig("training_examples", 0, "output")
      assert_equal "order_underspecified", recovered.dig("distinction", "status")
    end
  end

  def test_unsupported_satisfy_and_failed_collection_are_not_recovered_as_success
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "flag_spec.rb")
      File.write(spec, <<~'SPEC')
        class Flag
          def self.ok?(n) = n.positive?
        end
        RSpec.describe Flag do
          it "uses an unsupported matcher" do
            expect(Flag.ok?(1)).to satisfy { |value| value.to_s == "true" }
          end
        end
      SPEC
      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Flag", "ok?")
      refute_equal "candidates_generated", recovered["status"]
      assert_equal "missing_example", recovered["status"]
      assert_empty recovered["training_examples"]
      assert_equal "no_supported_runtime_confirmed_expectation", recovered.fetch("reason")
      assert_equal 0, recovered.dig("runtime_probe", "exit_code")
      assert_equal true, recovered.dig("runtime_probe", "observer_complete")
      assert_equal 1, recovered.fetch("expectation_diagnostics").length
      assert_equal "unsupported_matcher", recovered.dig("expectation_diagnostics", 0, "extraction_status")
      assert_equal false, recovered["normative_approved"]
    end

    Dir.mktmpdir do |dir|
      spec = File.join(dir, "bad_tags_spec.rb")
      File.write(spec, <<~'SPEC')
        class Tags
          def self.for(code) = [2, 1]
        end
        RSpec.describe Tags do
          it "asks for an extra member" do
            expect(Tags.for(1)).to contain_exactly(1, 2, 3)
          end
        end
      SPEC
      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Tags", "for")
      independent = [2, 1]
      refute_equal true, independent.tally == [1, 2, 3].tally
      assert_equal "test_failed", recovered["status"]
      refute_equal "candidates_generated", recovered["status"]
      assert_empty recovered["training_examples"]
    end
  end

  def test_include_literal_string_recovery_does_not_treat_observed_array_as_specified
    Dir.mktmpdir do |dir|
      impl = File.join(dir, "flags.rb")
      spec = File.join(dir, "flags_spec.rb")
      File.write(impl, "class Flags; def self.ok?(code) = [\"tag\"]; end")
      File.write(spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes one string literal" do
            expect(Flags.ok?(1)).to include("tag")
          end
        end
      SPEC
      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", recovered.fetch("status")
      refute_equal "missing_example", recovered.fetch("status")
      assert_equal "include_literal_string", recovered.fetch("domain")
      refute_equal "substring", recovered.fetch("domain")
      refute_equal "hash_keys", recovered.fetch("domain")
      refute_equal ["tag"], recovered.dig("training_examples", 0, "output")
      assert_equal ["tag"], recovered.fetch("training_examples").map { |row| row["needle"] }
      assert_equal [["tag"]], recovered.fetch("training_examples").map { |row| row["observed"] }
      assert_equal "lean_checked", recovered.fetch("lean_status")
      assert_equal false, recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [\"other\"]; end")
      failed = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Flags", "ok?")
      assert_equal "test_failed", failed.fetch("status")
      refute_equal "candidates_generated", failed.fetch("status")
      assert_equal false, failed.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [\"\"]; end")
      empty_spec = File.join(dir, "empty_string_spec.rb")
      File.write(empty_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes the empty string" do
            expect(Flags.ok?(1)).to include("")
          end
        end
      SPEC
      empty_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, empty_spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", empty_recovered.fetch("status")
      assert_equal "include_literal_string", empty_recovered.fetch("domain")
      assert_equal [""], empty_recovered.fetch("training_examples").map { |row| row["needle"] }

      File.write(impl, "class Flags; def self.ok?(code) = \"xtag\"; end")
      substring_spec = File.join(dir, "substring_spec.rb")
      File.write(substring_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes a substring" do
            expect(Flags.ok?(1)).to include("tag")
          end
        end
      SPEC
      substring_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, substring_spec, "rspec", "Flags", "ok?")
      assert_equal "substring", substring_recovered.fetch("domain")
      refute_equal "include_literal_string", substring_recovered.fetch("domain")

      not_spec = File.join(dir, "not_include_string_spec.rb")
      File.write(impl, "class Flags; def self.ok?(code) = [\"other\"]; end")
      File.write(not_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "rejects the string member" do
            expect(Flags.ok?(1)).not_to include("tag")
          end
        end
      SPEC
      not_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, not_spec, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", not_recovered.fetch("status")
      assert_equal "missing_example", not_recovered.fetch("status")
      assert_equal false, not_recovered.fetch("normative_approved")

      minitest = File.join(dir, "include_literal_string_test.rb")
      File.write(File.join(dir, "flags.rb"), "class Flags; def self.ok?(code) = [\"tag\"]; end")
      File.write(minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "flags"
        class FlagsTest < Minitest::Test
          def test_includes_one_string
            assert_includes Flags.ok?(1), "tag"
          end
        end
      TEST
      minitest_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, minitest, "minitest", "Flags", "ok?")
      assert_equal "candidates_generated", minitest_recovered.fetch("status")
      assert_equal "include_literal_string", minitest_recovered.fetch("domain")
      refute_equal ["tag"], minitest_recovered.dig("training_examples", 0, "output")
      assert_equal ["tag"], minitest_recovered.fetch("training_examples").map { |row| row["needle"] }
      assert_equal false, minitest_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [\"other\", \"tag\", \"skip\"]; end")
      multi_spec = File.join(dir, "include_two_strings_spec.rb")
      File.write(multi_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes two string literals" do
            expect(Flags.ok?(1)).to include("tag", "other")
          end
        end
      SPEC
      multi_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, multi_spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", multi_recovered.fetch("status")
      assert_equal "include_literal_strings", multi_recovered.fetch("domain")
      refute_equal ["other", "tag", "skip"], multi_recovered.dig("training_examples", 0, "output")
      assert_equal [["tag", "other"]], multi_recovered.fetch("training_examples").map { |row| row["needles"] }
      assert_equal [["other", "tag", "skip"]], multi_recovered.fetch("training_examples").map { |row| row["observed"] }
      assert_equal false, multi_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [\"tag\", \"other\", 1]; end")
      split_minitest = File.join(dir, "split_include_strings_test.rb")
      File.write(split_minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "flags"
        class FlagsTest < Minitest::Test
          def test_includes_two_strings
            assert_includes Flags.ok?(1), "tag"
            assert_includes Flags.ok?(1), "other"
          end
        end
      TEST
      split_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, split_minitest, "minitest", "Flags", "ok?")
      assert_equal "candidates_generated", split_recovered.fetch("status")
      refute_equal "contradictory_expectations", split_recovered.fetch("status")
      assert_equal "include_literal_strings", split_recovered.fetch("domain")
      refute_equal "include_literal_string", split_recovered.fetch("domain")
      assert_equal [["tag", "other"]], split_recovered.fetch("training_examples").map { |row| row["needles"] }.uniq
      refute_equal [["tag", "other", 1]], split_recovered.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [\"ok\", 1, \"extra\"]; end")
      mixed_spec = File.join(dir, "include_int_string_spec.rb")
      File.write(mixed_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes one integer and one string" do
            expect(Flags.ok?(1)).to include(1, "ok")
          end
        end
      SPEC
      mixed_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, mixed_spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_recovered.fetch("status")
      assert_equal "include_literal_int_string", mixed_recovered.fetch("domain")
      refute_equal ["ok", 1, "extra"], mixed_recovered.dig("training_examples", 0, "output")
      assert_equal [1], mixed_recovered.fetch("training_examples").map { |row| row["literal"] }
      assert_equal ["ok"], mixed_recovered.fetch("training_examples").map { |row| row["needle"] }
      assert_equal false, mixed_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [1, \"ok\", 2]; end")
      split_int_string_minitest = File.join(dir, "split_int_string_test.rb")
      File.write(split_int_string_minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "flags"
        class FlagsTest < Minitest::Test
          def test_includes_integer_and_string
            assert_includes Flags.ok?(1), 1
            assert_includes Flags.ok?(1), "ok"
          end
        end
      TEST
      split_int_string_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, split_int_string_minitest, "minitest", "Flags", "ok?")
      assert_equal "candidates_generated", split_int_string_recovered.fetch("status")
      refute_equal "include_literal_string", split_int_string_recovered.fetch("domain")
      refute_equal "lookup", split_int_string_recovered.fetch("domain")
      assert_equal "include_literal_int_string", split_int_string_recovered.fetch("domain")
      assert_equal [1], split_int_string_recovered.fetch("training_examples").map { |row| row["literal"] }.uniq
      assert_equal ["ok"], split_int_string_recovered.fetch("training_examples").map { |row| row["needle"] }.uniq
      refute_equal [[1, "ok", 2]], split_int_string_recovered.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_int_string_recovered.fetch("normative_approved")

      tagged_ok = { "type" => "symbol", "name" => "ok" }
      File.write(impl, "class Flags; def self.ok?(code) = [1, :ok, 2]; end")
      split_int_symbol_minitest = File.join(dir, "split_int_symbol_test.rb")
      File.write(split_int_symbol_minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "flags"
        class FlagsTest < Minitest::Test
          def test_includes_integer_and_symbol
            assert_includes Flags.ok?(1), 1
            assert_includes Flags.ok?(1), :ok
          end
        end
      TEST
      split_int_symbol_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, split_int_symbol_minitest, "minitest", "Flags", "ok?")
      assert_equal "candidates_generated", split_int_symbol_recovered.fetch("status")
      refute_equal "include_literal_symbol", split_int_symbol_recovered.fetch("domain")
      refute_equal "lookup", split_int_symbol_recovered.fetch("domain")
      assert_equal "include_literal_int_symbol", split_int_symbol_recovered.fetch("domain")
      assert_equal [1], split_int_symbol_recovered.fetch("training_examples").map { |row| row["literal"] }.uniq
      assert_equal [tagged_ok], split_int_symbol_recovered.fetch("training_examples").map { |row| row["needle"] }.uniq
      refute_equal [[1, tagged_ok, 2]], split_int_symbol_recovered.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_int_symbol_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [\"ok\", :ok, 1]; end")
      split_str_symbol_minitest = File.join(dir, "split_str_symbol_test.rb")
      File.write(split_str_symbol_minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "flags"
        class FlagsTest < Minitest::Test
          def test_includes_string_and_symbol
            assert_includes Flags.ok?(1), "ok"
            assert_includes Flags.ok?(1), :ok
          end
        end
      TEST
      split_str_symbol_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, split_str_symbol_minitest, "minitest", "Flags", "ok?")
      assert_equal "candidates_generated", split_str_symbol_recovered.fetch("status")
      refute_equal "include_literal_string", split_str_symbol_recovered.fetch("domain")
      refute_equal "include_literal_symbol", split_str_symbol_recovered.fetch("domain")
      refute_equal "lookup", split_str_symbol_recovered.fetch("domain")
      assert_equal "include_literal_str_symbol", split_str_symbol_recovered.fetch("domain")
      assert_equal ["ok"], split_str_symbol_recovered.fetch("training_examples").map { |row| row["literal"] }.uniq
      assert_equal [tagged_ok], split_str_symbol_recovered.fetch("training_examples").map { |row| row["needle"] }.uniq
      refute_equal [["ok", tagged_ok, 1]], split_str_symbol_recovered.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_str_symbol_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [true, \"ok\", 1]; end")
      split_true_string_minitest = File.join(dir, "split_true_string_test.rb")
      File.write(split_true_string_minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "flags"
        class FlagsTest < Minitest::Test
          def test_includes_true_and_string
            assert_includes Flags.ok?(1), true
            assert_includes Flags.ok?(1), "ok"
          end
        end
      TEST
      split_true_string_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, split_true_string_minitest, "minitest", "Flags", "ok?")
      assert_equal "candidates_generated", split_true_string_recovered.fetch("status")
      refute_equal "include_literal_true", split_true_string_recovered.fetch("domain")
      refute_equal "include_literal_string", split_true_string_recovered.fetch("domain")
      refute_equal "lookup", split_true_string_recovered.fetch("domain")
      assert_equal "include_literal_true_string", split_true_string_recovered.fetch("domain")
      assert_equal [true], split_true_string_recovered.fetch("training_examples").map { |row| row["literal"] }.uniq
      assert_equal ["ok"], split_true_string_recovered.fetch("training_examples").map { |row| row["needle"] }.uniq
      refute_equal [[true, "ok", 1]], split_true_string_recovered.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_true_string_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [false, \"ok\", 1]; end")
      split_false_string_minitest = File.join(dir, "split_false_string_test.rb")
      File.write(split_false_string_minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "flags"
        class FlagsTest < Minitest::Test
          def test_includes_false_and_string
            assert_includes Flags.ok?(1), false
            assert_includes Flags.ok?(1), "ok"
          end
        end
      TEST
      split_false_string_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, split_false_string_minitest, "minitest", "Flags", "ok?")
      assert_equal "candidates_generated", split_false_string_recovered.fetch("status")
      refute_equal "include_literal_false", split_false_string_recovered.fetch("domain")
      refute_equal "include_literal_string", split_false_string_recovered.fetch("domain")
      refute_equal "lookup", split_false_string_recovered.fetch("domain")
      assert_equal "include_literal_false_string", split_false_string_recovered.fetch("domain")
      assert_equal [false], split_false_string_recovered.fetch("training_examples").map { |row| row["literal"] }.uniq
      assert_equal ["ok"], split_false_string_recovered.fetch("training_examples").map { |row| row["needle"] }.uniq
      refute_equal [[false, "ok", 1]], split_false_string_recovered.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_false_string_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [nil, \"ok\", 1]; end")
      split_nil_string_minitest = File.join(dir, "split_nil_string_test.rb")
      File.write(split_nil_string_minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "flags"
        class FlagsTest < Minitest::Test
          def test_includes_nil_and_string
            assert_includes Flags.ok?(1), nil
            assert_includes Flags.ok?(1), "ok"
          end
        end
      TEST
      split_nil_string_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, split_nil_string_minitest, "minitest", "Flags", "ok?")
      assert_equal "candidates_generated", split_nil_string_recovered.fetch("status")
      refute_equal "include_nil_literal", split_nil_string_recovered.fetch("domain")
      refute_equal "include_literal_string", split_nil_string_recovered.fetch("domain")
      refute_equal "lookup", split_nil_string_recovered.fetch("domain")
      assert_equal "include_literal_nil_string", split_nil_string_recovered.fetch("domain")
      assert_equal [nil], split_nil_string_recovered.fetch("training_examples").map { |row| row["literal"] }.uniq
      assert_equal ["ok"], split_nil_string_recovered.fetch("training_examples").map { |row| row["needle"] }.uniq
      refute_equal [[nil, "ok", 1]], split_nil_string_recovered.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_nil_string_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [true, :ok, 1]; end")
      tagged_ok = { "type" => "symbol", "name" => "ok" }
      split_true_symbol_minitest = File.join(dir, "split_true_symbol_test.rb")
      File.write(split_true_symbol_minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "flags"
        class FlagsTest < Minitest::Test
          def test_includes_true_and_symbol
            assert_includes Flags.ok?(1), true
            assert_includes Flags.ok?(1), :ok
          end
        end
      TEST
      split_true_symbol_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, split_true_symbol_minitest, "minitest", "Flags", "ok?")
      assert_equal "candidates_generated", split_true_symbol_recovered.fetch("status")
      refute_equal "include_literal_true", split_true_symbol_recovered.fetch("domain")
      refute_equal "include_literal_symbol", split_true_symbol_recovered.fetch("domain")
      refute_equal "lookup", split_true_symbol_recovered.fetch("domain")
      assert_equal "include_literal_true_symbol", split_true_symbol_recovered.fetch("domain")
      assert_equal [true], split_true_symbol_recovered.fetch("training_examples").map { |row| row["literal"] }.uniq
      assert_equal [tagged_ok], split_true_symbol_recovered.fetch("training_examples").map { |row| row["needle"] }.uniq
      refute_equal [[true, tagged_ok, 1]], split_true_symbol_recovered.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_true_symbol_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [false, :ok, 1]; end")
      split_false_symbol_minitest = File.join(dir, "split_false_symbol_test.rb")
      File.write(split_false_symbol_minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "flags"
        class FlagsTest < Minitest::Test
          def test_includes_false_and_symbol
            assert_includes Flags.ok?(1), false
            assert_includes Flags.ok?(1), :ok
          end
        end
      TEST
      split_false_symbol_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, split_false_symbol_minitest, "minitest", "Flags", "ok?")
      assert_equal "candidates_generated", split_false_symbol_recovered.fetch("status")
      refute_equal "include_literal_false", split_false_symbol_recovered.fetch("domain")
      refute_equal "include_literal_symbol", split_false_symbol_recovered.fetch("domain")
      refute_equal "lookup", split_false_symbol_recovered.fetch("domain")
      assert_equal "include_literal_false_symbol", split_false_symbol_recovered.fetch("domain")
      assert_equal [false], split_false_symbol_recovered.fetch("training_examples").map { |row| row["literal"] }.uniq
      assert_equal [tagged_ok], split_false_symbol_recovered.fetch("training_examples").map { |row| row["needle"] }.uniq
      refute_equal [[false, tagged_ok, 1]], split_false_symbol_recovered.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_false_symbol_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [nil, :ok, 1]; end")
      split_nil_symbol_minitest = File.join(dir, "split_nil_symbol_test.rb")
      File.write(split_nil_symbol_minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "flags"
        class FlagsTest < Minitest::Test
          def test_includes_nil_and_symbol
            assert_includes Flags.ok?(1), nil
            assert_includes Flags.ok?(1), :ok
          end
        end
      TEST
      split_nil_symbol_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, split_nil_symbol_minitest, "minitest", "Flags", "ok?")
      assert_equal "candidates_generated", split_nil_symbol_recovered.fetch("status")
      refute_equal "include_nil_literal", split_nil_symbol_recovered.fetch("domain")
      refute_equal "include_literal_symbol", split_nil_symbol_recovered.fetch("domain")
      refute_equal "lookup", split_nil_symbol_recovered.fetch("domain")
      assert_equal "include_literal_nil_symbol", split_nil_symbol_recovered.fetch("domain")
      assert_equal [nil], split_nil_symbol_recovered.fetch("training_examples").map { |row| row["literal"] }.uniq
      assert_equal [tagged_ok], split_nil_symbol_recovered.fetch("training_examples").map { |row| row["needle"] }.uniq
      refute_equal [[nil, tagged_ok, 1]], split_nil_symbol_recovered.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_nil_symbol_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [nil, false, 1]; end")
      split_nil_false_minitest = File.join(dir, "split_nil_false_test.rb")
      File.write(split_nil_false_minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "flags"
        class FlagsTest < Minitest::Test
          def test_includes_nil_and_false
            assert_includes Flags.ok?(1), nil
            assert_includes Flags.ok?(1), false
          end
        end
      TEST
      split_nil_false_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, split_nil_false_minitest, "minitest", "Flags", "ok?")
      assert_equal "candidates_generated", split_nil_false_recovered.fetch("status")
      refute_equal "include_nil_literal", split_nil_false_recovered.fetch("domain")
      refute_equal "include_literal_false", split_nil_false_recovered.fetch("domain")
      refute_equal "include_false_nil", split_nil_false_recovered.fetch("domain")
      refute_equal "lookup", split_nil_false_recovered.fetch("domain")
      assert_equal "include_false_nil_literals", split_nil_false_recovered.fetch("domain")
      assert_equal ["false_nil_literals"], split_nil_false_recovered.fetch("training_examples").map { |row| row["parity"] }.uniq
      refute_equal [[nil, false, 1]], split_nil_false_recovered.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_nil_false_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [true, false, 1]; end")
      split_true_false_minitest = File.join(dir, "split_true_false_test.rb")
      File.write(split_true_false_minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "flags"
        class FlagsTest < Minitest::Test
          def test_includes_true_and_false
            assert_includes Flags.ok?(1), true
            assert_includes Flags.ok?(1), false
          end
        end
      TEST
      split_true_false_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, split_true_false_minitest, "minitest", "Flags", "ok?")
      assert_equal "candidates_generated", split_true_false_recovered.fetch("status")
      refute_equal "include_literal_true", split_true_false_recovered.fetch("domain")
      refute_equal "include_literal_false", split_true_false_recovered.fetch("domain")
      refute_equal "include_true_falsey", split_true_false_recovered.fetch("domain")
      refute_equal "lookup", split_true_false_recovered.fetch("domain")
      assert_equal "include_true_false", split_true_false_recovered.fetch("domain")
      assert_equal ["true_false"], split_true_false_recovered.fetch("training_examples").map { |row| row["parity"] }.uniq
      refute_equal [[true, false, 1]], split_true_false_recovered.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_true_false_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [nil, true, 1]; end")
      split_nil_true_minitest = File.join(dir, "split_nil_true_test.rb")
      File.write(split_nil_true_minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "flags"
        class FlagsTest < Minitest::Test
          def test_includes_nil_and_true
            assert_includes Flags.ok?(1), nil
            assert_includes Flags.ok?(1), true
          end
        end
      TEST
      split_nil_true_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, split_nil_true_minitest, "minitest", "Flags", "ok?")
      assert_equal "candidates_generated", split_nil_true_recovered.fetch("status")
      refute_equal "include_nil_literal", split_nil_true_recovered.fetch("domain")
      refute_equal "include_literal_true", split_nil_true_recovered.fetch("domain")
      refute_equal "include_true_nil", split_nil_true_recovered.fetch("domain")
      refute_equal "lookup", split_nil_true_recovered.fetch("domain")
      assert_equal "include_true_nil_literals", split_nil_true_recovered.fetch("domain")
      assert_equal ["true_nil_literals"], split_nil_true_recovered.fetch("training_examples").map { |row| row["parity"] }.uniq
      refute_equal [[nil, true, 1]], split_nil_true_recovered.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_nil_true_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [1, true, 0]; end")
      split_int_true_minitest = File.join(dir, "split_int_true_test.rb")
      File.write(split_int_true_minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "flags"
        class FlagsTest < Minitest::Test
          def test_includes_integer_and_true
            assert_includes Flags.ok?(1), 1
            assert_includes Flags.ok?(1), true
          end
        end
      TEST
      split_int_true_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, split_int_true_minitest, "minitest", "Flags", "ok?")
      assert_equal "candidates_generated", split_int_true_recovered.fetch("status")
      refute_equal "include_literal_true", split_int_true_recovered.fetch("domain")
      refute_equal "include", split_int_true_recovered.fetch("domain")
      refute_equal "lookup", split_int_true_recovered.fetch("domain")
      assert_equal "include_literal_true_literals", split_int_true_recovered.fetch("domain")
      assert_equal ["include_literal_true_literals"], split_int_true_recovered.fetch("training_examples").map { |row| row["parity"] }.uniq
      assert_equal [1], split_int_true_recovered.fetch("training_examples").map { |row| row["literal"] }.uniq
      refute_equal [[1, true, 0]], split_int_true_recovered.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_int_true_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [1, false, 0]; end")
      split_int_false_minitest = File.join(dir, "split_int_false_test.rb")
      File.write(split_int_false_minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "flags"
        class FlagsTest < Minitest::Test
          def test_includes_integer_and_false
            assert_includes Flags.ok?(1), 1
            assert_includes Flags.ok?(1), false
          end
        end
      TEST
      split_int_false_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, split_int_false_minitest, "minitest", "Flags", "ok?")
      assert_equal "candidates_generated", split_int_false_recovered.fetch("status")
      refute_equal "include_literal_false", split_int_false_recovered.fetch("domain")
      refute_equal "include", split_int_false_recovered.fetch("domain")
      refute_equal "lookup", split_int_false_recovered.fetch("domain")
      assert_equal "include_literal_false_literals", split_int_false_recovered.fetch("domain")
      assert_equal ["include_literal_false_literals"], split_int_false_recovered.fetch("training_examples").map { |row| row["parity"] }.uniq
      assert_equal [1], split_int_false_recovered.fetch("training_examples").map { |row| row["literal"] }.uniq
      refute_equal [[1, false, 0]], split_int_false_recovered.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_int_false_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [1, nil, 0]; end")
      split_int_nil_minitest = File.join(dir, "split_int_nil_test.rb")
      File.write(split_int_nil_minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "flags"
        class FlagsTest < Minitest::Test
          def test_includes_integer_and_nil
            assert_includes Flags.ok?(1), 1
            assert_includes Flags.ok?(1), nil
          end
        end
      TEST
      split_int_nil_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, split_int_nil_minitest, "minitest", "Flags", "ok?")
      assert_equal "candidates_generated", split_int_nil_recovered.fetch("status")
      refute_equal "include_nil_literal", split_int_nil_recovered.fetch("domain")
      refute_equal "include", split_int_nil_recovered.fetch("domain")
      refute_equal "lookup", split_int_nil_recovered.fetch("domain")
      assert_equal "include_literal_nil_literals", split_int_nil_recovered.fetch("domain")
      assert_equal ["include_literal_nil_literals"], split_int_nil_recovered.fetch("training_examples").map { |row| row["parity"] }.uniq
      assert_equal [1], split_int_nil_recovered.fetch("training_examples").map { |row| row["literal"] }.uniq
      refute_equal [[1, nil, 0]], split_int_nil_recovered.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_int_nil_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [:ok, :skip]; end")
      symbol_spec = File.join(dir, "include_symbol_spec.rb")
      File.write(symbol_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes one symbol literal" do
            expect(Flags.ok?(1)).to include(:ok)
          end
        end
      SPEC
      symbol_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, symbol_spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", symbol_recovered.fetch("status")
      assert_equal "include_literal_symbol", symbol_recovered.fetch("domain")
      refute_equal [tagged_ok, { "type" => "symbol", "name" => "skip" }], symbol_recovered.dig("training_examples", 0, "output")
      assert_equal [tagged_ok], symbol_recovered.fetch("training_examples").map { |row| row["needle"] }
      assert_equal false, symbol_recovered.fetch("normative_approved")

      tagged_ng = { "type" => "symbol", "name" => "ng" }
      File.write(impl, "class Flags; def self.ok?(code) = [:ok, :ng, :skip]; end")
      symbols_spec = File.join(dir, "include_symbols_spec.rb")
      File.write(symbols_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes two symbol literals" do
            expect(Flags.ok?(1)).to include(:ok, :ng)
          end
        end
      SPEC
      symbols_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, symbols_spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", symbols_recovered.fetch("status")
      assert_equal "include_literal_symbols", symbols_recovered.fetch("domain")
      refute_equal [tagged_ok, tagged_ng, { "type" => "symbol", "name" => "skip" }], symbols_recovered.dig("training_examples", 0, "output")
      assert_equal [[tagged_ok, tagged_ng]], symbols_recovered.fetch("training_examples").map { |row| row["needles"] }
      assert_equal false, symbols_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [:ok, :ng, 1]; end")
      split_symbol_minitest = File.join(dir, "split_include_symbols_test.rb")
      File.write(split_symbol_minitest, <<~TEST)
        require "minitest/autorun"
        require_relative "flags"
        class FlagsTest < Minitest::Test
          def test_includes_two_symbols
            assert_includes Flags.ok?(1), :ok
            assert_includes Flags.ok?(1), :ng
          end
        end
      TEST
      split_symbols_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, split_symbol_minitest, "minitest", "Flags", "ok?")
      assert_equal "candidates_generated", split_symbols_recovered.fetch("status")
      refute_equal "contradictory_expectations", split_symbols_recovered.fetch("status")
      assert_equal "include_literal_symbols", split_symbols_recovered.fetch("domain")
      refute_equal "include_literal_symbol", split_symbols_recovered.fetch("domain")
      assert_equal [[tagged_ok, tagged_ng]], split_symbols_recovered.fetch("training_examples").map { |row| row["needles"] }.uniq
      refute_equal [[tagged_ok, tagged_ng, 1]], split_symbols_recovered.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_symbols_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [1, :ok, :skip]; end")
      int_symbol_spec = File.join(dir, "include_int_symbol_spec.rb")
      File.write(int_symbol_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes one integer and one symbol" do
            expect(Flags.ok?(1)).to include(1, :ok)
          end
        end
      SPEC
      int_symbol_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, int_symbol_spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", int_symbol_recovered.fetch("status")
      assert_equal "include_literal_int_symbol", int_symbol_recovered.fetch("domain")
      refute_equal [1, tagged_ok, { "type" => "symbol", "name" => "skip" }], int_symbol_recovered.dig("training_examples", 0, "output")
      assert_equal [1], int_symbol_recovered.fetch("training_examples").map { |row| row["literal"] }
      assert_equal [tagged_ok], int_symbol_recovered.fetch("training_examples").map { |row| row["needle"] }
      assert_equal false, int_symbol_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [\"ok\", :ok, 1]; end")
      str_symbol_spec = File.join(dir, "include_str_symbol_spec.rb")
      File.write(str_symbol_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes one string and one symbol" do
            expect(Flags.ok?(1)).to include("ok", :ok)
          end
        end
      SPEC
      assert_equal true, ["ok", :ok].include?("ok") && ["ok", :ok].include?(:ok)
      refute ["ok"].include?(:ok)
      refute [:ok].include?("ok")
      str_symbol_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, str_symbol_spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", str_symbol_recovered.fetch("status")
      assert_equal "include_literal_str_symbol", str_symbol_recovered.fetch("domain")
      refute_equal ["ok", tagged_ok, 1], str_symbol_recovered.dig("training_examples", 0, "output")
      assert_equal ["ok"], str_symbol_recovered.fetch("training_examples").map { |row| row["literal"] }
      assert_equal [tagged_ok], str_symbol_recovered.fetch("training_examples").map { |row| row["needle"] }
      assert_equal false, str_symbol_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [true, \"ok\", 1]; end")
      true_string_spec = File.join(dir, "include_true_string_spec.rb")
      File.write(true_string_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes the true literal and one string" do
            expect(Flags.ok?(1)).to include(true, "ok")
          end
        end
      SPEC
      assert_equal true, [true, "ok"].include?(true) && [true, "ok"].include?("ok")
      refute [true].include?("ok")
      refute ["ok"].include?(true)
      refute [false, "ok"].include?(true)
      true_string_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, true_string_spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", true_string_recovered.fetch("status")
      assert_equal "include_literal_true_string", true_string_recovered.fetch("domain")
      refute_equal [true, "ok", 1], true_string_recovered.dig("training_examples", 0, "output")
      assert_equal [true], true_string_recovered.fetch("training_examples").map { |row| row["literal"] }
      assert_equal ["ok"], true_string_recovered.fetch("training_examples").map { |row| row["needle"] }
      assert_equal false, true_string_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [false, \"ok\", 1]; end")
      false_string_spec = File.join(dir, "include_false_string_spec.rb")
      File.write(false_string_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes the false literal and one string" do
            expect(Flags.ok?(1)).to include(false, "ok")
          end
        end
      SPEC
      assert_equal true, [false, "ok"].include?(false) && [false, "ok"].include?("ok")
      refute [false].include?("ok")
      refute ["ok"].include?(false)
      refute [true, "ok"].include?(false)
      refute [nil, "ok"].include?(false)
      false_string_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, false_string_spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", false_string_recovered.fetch("status")
      assert_equal "include_literal_false_string", false_string_recovered.fetch("domain")
      refute_equal [false, "ok", 1], false_string_recovered.dig("training_examples", 0, "output")
      assert_equal [false], false_string_recovered.fetch("training_examples").map { |row| row["literal"] }
      assert_equal ["ok"], false_string_recovered.fetch("training_examples").map { |row| row["needle"] }
      assert_equal false, false_string_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [nil, \"ok\", 1]; end")
      nil_string_spec = File.join(dir, "include_nil_string_spec.rb")
      File.write(nil_string_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes nil and one string" do
            expect(Flags.ok?(1)).to include(nil, "ok")
          end
        end
      SPEC
      assert_equal true, [nil, "ok"].include?(nil) && [nil, "ok"].include?("ok")
      refute [nil].include?("ok")
      refute ["ok"].include?(nil)
      refute [false, "ok"].include?(nil)
      refute [true, "ok"].include?(nil)
      nil_string_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, nil_string_spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", nil_string_recovered.fetch("status")
      assert_equal "include_literal_nil_string", nil_string_recovered.fetch("domain")
      refute_equal [nil, "ok", 1], nil_string_recovered.dig("training_examples", 0, "output")
      assert_equal [nil], nil_string_recovered.fetch("training_examples").map { |row| row["literal"] }
      assert_equal ["ok"], nil_string_recovered.fetch("training_examples").map { |row| row["needle"] }
      assert_equal false, nil_string_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [true, :ok, 1]; end")
      true_symbol_spec = File.join(dir, "include_true_symbol_spec.rb")
      File.write(true_symbol_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes the true literal and one symbol" do
            expect(Flags.ok?(1)).to include(true, :ok)
          end
        end
      SPEC
      assert_equal true, [true, :ok].include?(true) && [true, :ok].include?(:ok)
      refute [true].include?(:ok)
      refute [:ok].include?(true)
      refute [false, :ok].include?(true)
      true_symbol_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, true_symbol_spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", true_symbol_recovered.fetch("status")
      assert_equal "include_literal_true_symbol", true_symbol_recovered.fetch("domain")
      refute_equal [true, tagged_ok, 1], true_symbol_recovered.dig("training_examples", 0, "output")
      assert_equal [true], true_symbol_recovered.fetch("training_examples").map { |row| row["literal"] }
      assert_equal [tagged_ok], true_symbol_recovered.fetch("training_examples").map { |row| row["needle"] }
      assert_equal false, true_symbol_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [false, :ok, 1]; end")
      false_symbol_spec = File.join(dir, "include_false_symbol_spec.rb")
      File.write(false_symbol_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes the false literal and one symbol" do
            expect(Flags.ok?(1)).to include(false, :ok)
          end
        end
      SPEC
      assert_equal true, [false, :ok].include?(false) && [false, :ok].include?(:ok)
      refute [false].include?(:ok)
      refute [:ok].include?(false)
      refute [true, :ok].include?(false)
      refute [nil, :ok].include?(false)
      false_symbol_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, false_symbol_spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", false_symbol_recovered.fetch("status")
      assert_equal "include_literal_false_symbol", false_symbol_recovered.fetch("domain")
      refute_equal [false, tagged_ok, 1], false_symbol_recovered.dig("training_examples", 0, "output")
      assert_equal [false], false_symbol_recovered.fetch("training_examples").map { |row| row["literal"] }
      assert_equal [tagged_ok], false_symbol_recovered.fetch("training_examples").map { |row| row["needle"] }
      assert_equal false, false_symbol_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [nil, :ok, 1]; end")
      nil_symbol_spec = File.join(dir, "include_nil_symbol_spec.rb")
      File.write(nil_symbol_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes the nil literal and one symbol" do
            expect(Flags.ok?(1)).to include(nil, :ok)
          end
        end
      SPEC
      assert_equal true, [nil, :ok].include?(nil) && [nil, :ok].include?(:ok)
      refute [nil].include?(:ok)
      refute [:ok].include?(nil)
      refute [false, :ok].include?(nil)
      refute [true, :ok].include?(nil)
      nil_symbol_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, nil_symbol_spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", nil_symbol_recovered.fetch("status")
      assert_equal "include_literal_nil_symbol", nil_symbol_recovered.fetch("domain")
      refute_equal [nil, tagged_ok, 1], nil_symbol_recovered.dig("training_examples", 0, "output")
      assert_equal [nil], nil_symbol_recovered.fetch("training_examples").map { |row| row["literal"] }
      assert_equal [tagged_ok], nil_symbol_recovered.fetch("training_examples").map { |row| row["needle"] }
      assert_equal false, nil_symbol_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [true, 1]; end")
      true_spec = File.join(dir, "include_true_member_spec.rb")
      File.write(true_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes the true literal" do
            expect(Flags.ok?(1)).to include(true)
          end
        end
      SPEC
      assert_equal true, [true, 1].include?(true)
      refute [1].include?(true)
      true_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, true_spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", true_recovered.fetch("status")
      assert_equal "include_literal_true", true_recovered.fetch("domain")
      refute_equal [true, 1], true_recovered.dig("training_examples", 0, "output")
      assert_equal [true], true_recovered.fetch("training_examples").map { |row| row["needle"] }
      assert_equal false, true_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [false, 1]; end")
      false_spec = File.join(dir, "include_false_member_spec.rb")
      File.write(false_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes the false literal" do
            expect(Flags.ok?(1)).to include(false)
          end
        end
      SPEC
      assert_equal true, [false, 1].include?(false)
      refute [1].include?(false)
      refute [nil].include?(false)
      false_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, false_spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", false_recovered.fetch("status")
      assert_equal "include_literal_false", false_recovered.fetch("domain")
      refute_equal [false, 1], false_recovered.dig("training_examples", 0, "output")
      assert_equal [false], false_recovered.fetch("training_examples").map { |row| row["needle"] }
      assert_equal false, false_recovered.fetch("normative_approved")

      File.write(impl, "class Flags; def self.ok?(code) = [nil, 1]; end")
      nil_spec = File.join(dir, "include_nil_member_spec.rb")
      File.write(nil_spec, <<~SPEC)
        require_relative "flags"
        RSpec.describe Flags do
          it "includes the nil literal" do
            expect(Flags.ok?(1)).to include(nil)
          end
        end
      SPEC
      assert_equal true, [nil, 1].include?(nil)
      refute [1].include?(nil)
      refute [false].include?(nil)
      nil_recovered = RailsFormal::AppRuleRecovery.recover_target(dir, nil_spec, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", nil_recovered.fetch("status")
      assert_equal "include_nil_literal", nil_recovered.fetch("domain")
      refute_equal [nil, 1], nil_recovered.dig("training_examples", 0, "output")
      assert_equal [nil], nil_recovered.fetch("training_examples").map { |row| row["needle"] }
      assert_equal false, nil_recovered.fetch("normative_approved")
    end
  end

  def test_include_and_prefix_recovery_do_not_treat_observed_output_as_specified
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "tags_spec.rb")
      File.write(spec, <<~'SPEC')
        class Tags
          def self.for(code) = [1, 2, 4]
          def self.label(code) = "alpha"
        end
        RSpec.describe Tags do
          it "asserts membership only" do
            expect(Tags.for(1)).to include(2)
          end

          it "asserts a prefix only" do
            expect(Tags.label(1)).to start_with("al")
          end
        end
      SPEC
      independent = [1, 2, 4]
      assert_equal true, independent.include?(2)
      refute_equal [2], independent

      membership = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Tags", "for")
      assert_equal "candidates_generated", membership["status"]
      refute_equal "missing_example", membership["status"]
      assert_equal "include", membership["domain"]
      refute_equal "lookup", membership["domain"]
      assert_equal [[2]], membership["training_examples"].map { |row| row["members"] }
      assert_equal [[1, 2, 4]], membership["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, 2, 4]], membership["training_examples"].map { |row| row["members"] }
      assert_equal false, membership["normative_approved"]
      refute_equal [1, 2, 4], membership.dig("training_examples", 0, "members")

      prefix = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Tags", "label")
      independent_label = "alpha"
      assert_equal true, independent_label.start_with?("al")
      refute_equal "al", independent_label
      assert_equal "candidates_generated", prefix["status"]
      refute_equal "missing_example", prefix["status"]
      assert_equal "prefix", prefix["domain"]
      refute_equal "lookup", prefix["domain"]
      assert_equal ["al"], prefix["training_examples"].map { |row| row["needle"] }
      assert_equal ["alpha"], prefix["training_examples"].map { |row| row["observed"] }
      refute_equal ["alpha"], prefix["training_examples"].map { |row| row["needle"] }
      assert_equal false, prefix["normative_approved"]

      not_prefix_spec = File.join(dir, "not_prefix_spec.rb")
      File.write(not_prefix_spec, <<~'SPEC')
        class Tags
          def self.label(code) = "alpha"
        end
        RSpec.describe Tags do
          it "asserts a missing prefix" do
            expect(Tags.label(1)).not_to start_with("zz")
          end
        end
      SPEC
      refute_equal true, "alpha".start_with?("zz")
      not_prefix = RailsFormal::AppRuleRecovery.recover_target(dir, not_prefix_spec, "rspec", "Tags", "label")
      assert_equal "candidates_generated", not_prefix["status"]
      refute_equal "missing_example", not_prefix["status"]
      assert_equal "exclude_prefix", not_prefix["domain"]
      refute_equal "prefix", not_prefix["domain"]
      refute_equal "lookup", not_prefix["domain"]
      assert_equal ["zz"], not_prefix["training_examples"].map { |row| row["needle"] }
      assert_equal ["alpha"], not_prefix["training_examples"].map { |row| row["observed"] }
      refute_equal ["alpha"], not_prefix["training_examples"].map { |row| row["needle"] }
      assert_equal false, not_prefix["normative_approved"]

      substr_spec = File.join(dir, "substr_spec.rb")
      File.write(substr_spec, <<~'SPEC')
        class Tags
          def self.label(code) = "alpha"
        end
        RSpec.describe Tags do
          it "asserts a substring only" do
            expect(Tags.label(1)).to include("al")
          end
        end
      SPEC
      substring = RailsFormal::AppRuleRecovery.recover_target(dir, substr_spec, "rspec", "Tags", "label")
      assert_equal true, "alpha".include?("al")
      refute_equal "al", "alpha"
      assert_equal "candidates_generated", substring["status"]
      refute_equal "missing_example", substring["status"]
      assert_equal "substring", substring["domain"]
      refute_equal "lookup", substring["domain"]
      assert_equal ["al"], substring["training_examples"].map { |row| row["needle"] }
      assert_equal ["alpha"], substring["training_examples"].map { |row| row["observed"] }
      refute_equal ["alpha"], substring["training_examples"].map { |row| row["needle"] }
      assert_equal false, substring["normative_approved"]

      not_substr_spec = File.join(dir, "not_substr_spec.rb")
      File.write(not_substr_spec, <<~'SPEC')
        class Tags
          def self.label(code) = "alpha"
        end
        RSpec.describe Tags do
          it "asserts a missing substring" do
            expect(Tags.label(1)).not_to include("zz")
          end
        end
      SPEC
      refute_equal true, "alpha".include?("zz")
      not_substring = RailsFormal::AppRuleRecovery.recover_target(dir, not_substr_spec, "rspec", "Tags", "label")
      assert_equal "candidates_generated", not_substring["status"]
      refute_equal "missing_example", not_substring["status"]
      assert_equal "exclude_substring", not_substring["domain"]
      refute_equal "substring", not_substring["domain"]
      refute_equal "lookup", not_substring["domain"]
      assert_equal ["zz"], not_substring["training_examples"].map { |row| row["needle"] }
      assert_equal ["alpha"], not_substring["training_examples"].map { |row| row["observed"] }
      refute_equal ["alpha"], not_substring["training_examples"].map { |row| row["needle"] }
      assert_equal false, not_substring["normative_approved"]

      spec_attr = File.join(dir, "attrs_spec.rb")
      File.write(spec_attr, <<~'SPEC')
        Point = Struct.new(:n, :label)
        class Attrs
          def self.one = Point.new(1, "ok")
        end
        RSpec.describe Attrs do
          it "asserts one attribute only" do
            expect(Attrs.one).to have_attributes(n: 1)
          end
        end
      SPEC
      independent_attr = Struct.new(:n, :label).new(1, "ok")
      assert_equal 1, independent_attr.n
      refute_equal({ n: 1 }, independent_attr)
      attrs = RailsFormal::AppRuleRecovery.recover_target(dir, spec_attr, "rspec", "Attrs", "one")
      refute_equal "candidates_generated", attrs["status"]
      refute_equal "lookup", attrs["domain"]
      assert_equal "unsupported_input", attrs["status"]
      assert_equal({ "n" => 1 }, attrs.dig("training_examples", 0, "attributes"))
      refute_equal independent_attr, attrs.dig("training_examples", 0, "observed")
      assert_equal false, attrs["normative_approved"]
      refute_equal 1, attrs.dig("training_examples", 0, "output")

      spec_within = File.join(dir, "within_spec.rb")
      File.write(spec_within, <<~'SPEC')
        class Amounts
          def self.cents(code) = 11
        end
        RSpec.describe Amounts do
          it "asserts a nearby value only" do
            expect(Amounts.cents(1)).to be_within(1).of(10)
          end
        end
      SPEC
      assert_equal true, (11 - 10).abs <= 1
      refute_equal 10, 11
      within = RailsFormal::AppRuleRecovery.recover_target(dir, spec_within, "rspec", "Amounts", "cents")
      assert_equal "candidates_generated", within["status"]
      refute_equal "missing_example", within["status"]
      assert_equal "bounds", within["domain"]
      refute_equal "lookup", within["domain"]
      assert_equal %w[>= <=], within["training_examples"].map { |row| row["operator"] }
      assert_equal [9, 11], within["training_examples"].map { |row| row["output"] }
      refute_equal [11, 11], within["training_examples"].map { |row| row["output"] }
      assert_equal false, within["normative_approved"]
      refute_equal 11, within.dig("training_examples", 0, "output")

      spec_percent = File.join(dir, "percent_spec.rb")
      File.write(spec_percent, <<~'SPEC')
        class Amounts
          def self.cents(code) = 10.0
        end
        RSpec.describe Amounts do
          it "asserts a nearby percent only" do
            expect(Amounts.cents(1)).to be_within(10).percent_of(10)
          end
        end
      SPEC
      assert_equal true, (10.0 - 10).abs <= (10 * 10 / 100.0).abs
      refute_equal true, (20.0 - 10).abs <= (10 * 10 / 100.0).abs
      percent = RailsFormal::AppRuleRecovery.recover_target(dir, spec_percent, "rspec", "Amounts", "cents")
      refute_equal "candidates_generated", percent["status"]
      refute_equal "lookup", percent["domain"]
      assert_equal "missing_example", percent["status"]
      assert_empty percent["training_examples"]
      assert_equal false, percent["normative_approved"]
      refute_equal 10.0, percent.dig("training_examples", 0, "output")

      spec_int_percent = File.join(dir, "int_percent_spec.rb")
      File.write(spec_int_percent, <<~'SPEC')
        class Amounts
          def self.cents(code) = 10
        end
        RSpec.describe Amounts do
          it "asserts a nearby integer percent only" do
            expect(Amounts.cents(1)).to be_within(10).percent_of(10)
          end
        end
      SPEC
      assert_equal true, (10 - 10).abs * 100 <= 10 * 10
      assert_equal true, (11 - 10).abs * 100 <= 10 * 10
      refute_equal true, (12 - 10).abs * 100 <= 10 * 10
      int_percent = RailsFormal::AppRuleRecovery.recover_target(dir, spec_int_percent, "rspec", "Amounts", "cents")
      assert_equal "candidates_generated", int_percent["status"]
      refute_equal "missing_example", int_percent["status"]
      assert_equal "bounds", int_percent["domain"]
      refute_equal "lookup", int_percent["domain"]
      assert_equal %w[>= <=], int_percent["training_examples"].map { |row| row["operator"] }
      assert_equal [9, 11], int_percent["training_examples"].map { |row| row["output"] }
      refute_equal [10, 10], int_percent["training_examples"].map { |row| row["output"] }
      assert_equal false, int_percent["normative_approved"]
      refute_equal 10, int_percent.dig("training_examples", 0, "output")

      spec_truthy = File.join(dir, "truthy_spec.rb")
      File.write(spec_truthy, <<~'SPEC')
        class Flags
          def self.ok?(code) = 1
        end
        RSpec.describe Flags do
          it "asserts truthiness only" do
            expect(Flags.ok?(1)).to be_truthy
          end
        end
      SPEC
      assert_equal true, !!1
      refute_equal true, !!false
      truthy = RailsFormal::AppRuleRecovery.recover_target(dir, spec_truthy, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", truthy["status"]
      assert_equal "truthy", truthy["domain"]
      refute_equal "lookup", truthy["domain"]
      refute_equal "non_nil", truthy["domain"]
      assert_equal "truthy_predicate", truthy["output_interpretation"]
      refute_equal 1, truthy.dig("training_examples", 0, "output")
      assert_equal [true], truthy.dig("candidates", 0, "outputs")
      assert_equal "lean_checked", truthy["lean_status"]
      assert_equal false, truthy["normative_approved"]

      spec_compound = File.join(dir, "compound_spec.rb")
      File.write(spec_compound, <<~'SPEC')
        class Flags
          def self.ok?(code) = 1
        end
        RSpec.describe Flags do
          it "asserts a compound only" do
            expect(Flags.ok?(1)).to eq(1).and eq(1)
          end
        end
      SPEC
      assert_equal true, 1 == 1 && 1 == 1
      compound = RailsFormal::AppRuleRecovery.recover_target(dir, spec_compound, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", compound["status"]
      refute_equal "lookup", compound["domain"]
      assert_equal "missing_example", compound["status"]
      assert_empty compound["training_examples"]
      assert_equal false, compound["normative_approved"]
      refute_equal 1, compound.dig("training_examples", 0, "output")
      spec_predicate = File.join(dir, "predicate_spec.rb")
      File.write(spec_predicate, <<~'SPEC')
        class Flags
          def self.ok?(code) = 3
        end
        RSpec.describe Flags do
          it "asserts parity only" do
            expect(Flags.ok?(1)).to be_odd
          end
        end
      SPEC
      assert_equal true, 3.odd?
      refute_equal true, 2.odd?
      predicate = RailsFormal::AppRuleRecovery.recover_target(dir, spec_predicate, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", predicate["status"]
      refute_equal "missing_example", predicate["status"]
      assert_equal "parity", predicate["domain"]
      refute_equal "lookup", predicate["domain"]
      assert_equal ["odd"], predicate["training_examples"].map { |row| row["output"] }
      refute_equal [3], predicate["training_examples"].map { |row| row["output"] }
      assert_equal false, predicate["normative_approved"]
      refute_equal 3, predicate.dig("training_examples", 0, "output")
      spec_mixed = File.join(dir, "mixed_odd_spec.rb")
      File.write(spec_mixed, <<~'SPEC')
        class Flags
          def self.ok?(code) = 3
        end
        RSpec.describe Flags do
          it "pins an odd value" do
            expect(Flags.ok?(1)).to eq(3)
            expect(Flags.ok?(1)).to be_odd
          end
        end
      SPEC
      assert_equal true, 3 == 3 && 3.odd?
      refute_equal true, 2.odd?
      mixed = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed["status"]
      refute_equal "contradictory_expectations", mixed["status"]
      refute_equal "parity", mixed["domain"]
      assert_equal [3], mixed["training_examples"].map { |row| row["output"] }
      refute_includes mixed["training_examples"].map { |row| row["output"] }, "odd"
      assert_equal false, mixed["normative_approved"]
      spec_odd_within = File.join(dir, "odd_within_spec.rb")
      File.write(spec_odd_within, <<~'SPEC')
        class Flags
          def self.ok?(code) = 9
        end
        RSpec.describe Flags do
          it "keeps an odd nearby value" do
            expect(Flags.ok?(1)).to be_odd
            expect(Flags.ok?(1)).to be_within(1).of(10)
          end
        end
      SPEC
      assert_equal true, 9.odd? && (9 - 10).abs <= 1
      refute_equal true, 10.odd?
      odd_within = RailsFormal::AppRuleRecovery.recover_target(dir, spec_odd_within, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", odd_within["status"]
      refute_equal "unsupported_input", odd_within["status"]
      assert_equal "bounds", odd_within["domain"]
      refute_equal "lookup", odd_within["domain"]
      assert_equal [9, 11].sort, odd_within["candidates"].map { |row| row["outputs"].first }.sort
      refute_includes odd_within["candidates"].map { |row| row["outputs"].first }, 10
      assert_equal false, odd_within["normative_approved"]
      spec_between = File.join(dir, "between_spec.rb")
      File.write(spec_between, <<~'SPEC')
        class Flags
          def self.ok?(code) = 2
        end
        RSpec.describe Flags do
          it "asserts a bound only" do
            expect(Flags.ok?(1)).to be_between(1, 3)
          end
        end
      SPEC
      assert_equal true, 1 <= 2 && 2 <= 3
      refute_equal true, 1 <= 4 && 4 <= 3
      between = RailsFormal::AppRuleRecovery.recover_target(dir, spec_between, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", between["status"]
      refute_equal "missing_example", between["status"]
      assert_equal "bounds", between["domain"]
      refute_equal "lookup", between["domain"]
      assert_equal %w[>= <=], between["training_examples"].map { |row| row["operator"] }
      assert_equal [1, 3], between["training_examples"].map { |row| row["output"] }
      refute_equal [2, 2], between["training_examples"].map { |row| row["output"] }
      assert_equal false, between["normative_approved"]
      refute_equal 2, between.dig("training_examples", 0, "output")
      spec_key = File.join(dir, "have_key_spec.rb")
      File.write(spec_key, <<~'SPEC')
        class Flags
          def self.ok?(code) = { a: 1 }
        end
        RSpec.describe Flags do
          it "asserts a key only" do
            expect(Flags.ok?(1)).to have_key(:a)
          end
        end
      SPEC
      assert_equal true, { a: 1 }.key?(:a)
      refute_equal true, { a: 1 }.key?(:b)
      key = RailsFormal::AppRuleRecovery.recover_target(dir, spec_key, "rspec", "Flags", "ok?")
      tagged_a = { "type" => "symbol", "name" => "a" }
      observed_hash = { "type" => "hash", "entries" => [{ "key" => tagged_a, "value" => 1 }] }
      assert_equal "candidates_generated", key["status"]
      refute_equal "missing_example", key["status"]
      assert_equal "hash_keys", key["domain"]
      refute_equal "lookup", key["domain"]
      assert_equal [[tagged_a]], key["training_examples"].map { |row| row["keys"] }
      assert_equal [observed_hash], key["training_examples"].map { |row| row["observed"] }
      refute_equal [observed_hash], key["training_examples"].map { |row| row["keys"] }
      assert_equal false, key["normative_approved"]
      refute_equal({ "a" => 1 }, key.dig("training_examples", 0, "output"))
      spec_value = File.join(dir, "have_value_spec.rb")
      File.write(spec_value, <<~'SPEC')
        class Flags
          def self.ok?(code) = { a: 1 }
        end
        RSpec.describe Flags do
          it "asserts a value only" do
            expect(Flags.ok?(1)).to have_value(1)
          end
        end
      SPEC
      assert_equal true, { a: 1 }.value?(1)
      refute_equal true, { a: 1 }.value?(2)
      value = RailsFormal::AppRuleRecovery.recover_target(dir, spec_value, "rspec", "Flags", "ok?")
      observed_value_hash = { "type" => "hash", "entries" => [{ "key" => { "type" => "symbol", "name" => "a" }, "value" => 1 }] }
      assert_equal "candidates_generated", value["status"]
      refute_equal "missing_example", value["status"]
      assert_equal "hash_keys", value["domain"]
      refute_equal "lookup", value["domain"]
      assert_equal [[1]], value["training_examples"].map { |row| row["values"] }
      assert_equal [observed_value_hash], value["training_examples"].map { |row| row["observed"] }
      refute_equal [observed_value_hash], value["training_examples"].map { |row| row["values"] }
      assert_equal false, value["normative_approved"]
      refute_equal({ "a" => 1 }, value.dig("training_examples", 0, "output"))

      spec_eq = File.join(dir, "be_eq_spec.rb")
      File.write(spec_eq, <<~'SPEC')
        class Flags
          def self.ok?(code) = 1
        end
        RSpec.describe Flags do
          it "asserts be ==" do
            expect(Flags.ok?(1)).to be == 1
          end
        end
      SPEC
      assert_equal true, 1 == 1
      refute_equal true, 1 == 2
      eq_alias = RailsFormal::AppRuleRecovery.recover_target(dir, spec_eq, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", eq_alias["status"]
      refute_equal "missing_example", eq_alias["status"]
      refute_equal "lookup", eq_alias["domain"]
      assert_equal [1], eq_alias["training_examples"].map { |row| row["output"] }
      assert_equal false, eq_alias["normative_approved"]
      refute_equal 2, eq_alias.dig("training_examples", 0, "output")

      spec_kind = File.join(dir, "kind_spec.rb")
      File.write(spec_kind, <<~'SPEC')
        class Flags
          def self.ok?(code) = "x"
        end
        RSpec.describe Flags do
          it "asserts a kind class only" do
            expect(Flags.ok?(1)).to be_a_kind_of(String)
          end
        end
      SPEC
      assert_equal true, "x".is_a?(String)
      refute_equal true, "x".is_a?(Integer)
      kind = RailsFormal::AppRuleRecovery.recover_target(dir, spec_kind, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", kind["status"]
      refute_equal "missing_example", kind["status"]
      assert_equal "kind_of", kind["domain"]
      refute_equal "lookup", kind["domain"]
      assert_equal ["kind_of"], kind["training_examples"].map { |row| row["output"] }
      assert_equal ["String"], kind["training_examples"].map { |row| row["observed_class"] }
      assert_equal "lean_checked", kind["lean_status"]
      assert_equal false, kind["normative_approved"]
      refute_equal "x", kind.dig("training_examples", 0, "output")

      spec_exist = File.join(dir, "exist_spec.rb")
      File.write(spec_exist, <<~'SPEC')
        class Flags
          def self.ok?(code)
            obj = Object.new
            def obj.exist? = true
            obj
          end
        end
        RSpec.describe Flags do
          it "asserts exist only" do
            expect(Flags.ok?(1)).to exist
          end
        end
      SPEC
      probe = Object.new
      def probe.exist? = true
      assert_equal true, probe.exist?
      refute_equal true, Object.new.respond_to?(:exist?)
      existed = RailsFormal::AppRuleRecovery.recover_target(dir, spec_exist, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", existed["status"]
      assert_equal "exist", existed["domain"]
      refute_equal "lookup", existed["domain"]
      assert_equal ["exist"], existed["training_examples"].map { |row| row["output"] }
      assert_equal [true], existed["training_examples"].map { |row| row["observed_exist"] }
      assert_equal "lean_checked", existed["lean_status"]
      assert_equal false, existed["normative_approved"]
      refute_equal true, existed.dig("training_examples", 0, "output")

      spec_throw = File.join(dir, "throw_spec.rb")
      File.write(spec_throw, <<~'SPEC')
        class Flags
          def self.ok?(code)
            throw :done
          end
        end
        RSpec.describe Flags do
          it "asserts a thrown symbol only" do
            expect { Flags.ok?(1) }.to throw_symbol(:done)
          end
        end
      SPEC
      assert_equal :payload, catch(:done) { throw :done, :payload }
      refute_equal :done, :other
      thrown = RailsFormal::AppRuleRecovery.recover_target(dir, spec_throw, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", thrown["status"]
      refute_equal "lookup", thrown["domain"]
      assert_equal "missing_example", thrown["status"]
      assert_empty thrown["training_examples"]
      assert_equal false, thrown["normative_approved"]
      refute_equal({ "type" => "symbol", "name" => "done" }, thrown.dig("training_examples", 0, "output"))

      spec_yield = File.join(dir, "yield_spec.rb")
      File.write(spec_yield, <<~'SPEC')
        class Flags
          def self.ok?(code)
            yield
            1
          end
        end
        RSpec.describe Flags do
          it "asserts a yield only" do
            expect { |b| Flags.ok?(1, &b) }.to yield_control
          end
        end
      SPEC
      yielded = false
      probe = ->(&block) { block.call; 1 }
      probe.call { yielded = true }
      assert_equal true, yielded
      refute_equal true, false
      yielded_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_yield, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", yielded_row["status"]
      refute_equal "lookup", yielded_row["domain"]
      assert_equal "missing_example", yielded_row["status"]
      assert_empty yielded_row["training_examples"]
      assert_equal false, yielded_row["normative_approved"]
      refute_equal 1, yielded_row.dig("training_examples", 0, "output")

      spec_stderr = File.join(dir, "stderr_spec.rb")
      File.write(spec_stderr, <<~'SPEC')
        class Flags
          def self.ok?(code)
            $stderr.print "hi"
            1
          end
        end
        RSpec.describe Flags do
          it "asserts stderr only" do
            expect { Flags.ok?(1) }.to output("hi").to_stderr
          end
        end
      SPEC
      captured = nil
      old_stderr = $stderr
      begin
        $stderr = StringIO.new
        $stderr.print "hi"
        captured = $stderr.string
      ensure
        $stderr = old_stderr
      end
      assert_equal "hi", captured
      refute_equal "hi", "no"
      stderr = RailsFormal::AppRuleRecovery.recover_target(dir, spec_stderr, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", stderr["status"]
      refute_equal "lookup", stderr["domain"]
      assert_equal "missing_example", stderr["status"]
      assert_empty stderr["training_examples"]
      assert_equal false, stderr["normative_approved"]
      refute_equal 1, stderr.dig("training_examples", 0, "output")
      assert_equal false, prefix["normative_approved"]

      spec_once = File.join(dir, "once_spec.rb")
      File.write(spec_once, <<~'SPEC')
        class Flags
          def self.ok?(code)
            yield
            1
          end
        end
        RSpec.describe Flags do
          it "asserts a single yield only" do
            expect { |b| Flags.ok?(1, &b) }.to yield_control.once
          end
        end
      SPEC
      once_count = 0
      once_probe = ->(&block) { once_count += 1; block.call; 1 }
      once_probe.call { }
      assert_equal 1, once_count
      refute_equal 1, 2
      once_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_once, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", once_row["status"]
      refute_equal "lookup", once_row["domain"]
      assert_equal "missing_example", once_row["status"]
      assert_empty once_row["training_examples"]
      assert_equal false, once_row["normative_approved"]
      refute_equal 1, once_row.dig("training_examples", 0, "output")

      spec_raise_msg = File.join(dir, "raise_msg_spec.rb")
      File.write(spec_raise_msg, <<~'SPEC')
        class Flags
          def self.ok?(code)
            raise ArgumentError, "bad"
          end
        end
        RSpec.describe Flags do
          it "asserts a raise message only" do
            expect { Flags.ok?(1) }.to raise_error(ArgumentError, "bad")
          end
        end
      SPEC
      begin
        raise ArgumentError, "bad"
      rescue ArgumentError => e
        assert_equal "bad", e.message
      end
      begin
        raise ArgumentError, "no"
      rescue ArgumentError => e
        refute_equal "bad", e.message
      end
      raise_msg = RailsFormal::AppRuleRecovery.recover_target(dir, spec_raise_msg, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", raise_msg["status"]
      refute_equal "lookup", raise_msg["domain"]
      assert_equal "missing_example", raise_msg["status"]
      assert_empty raise_msg["training_examples"]
      assert_equal false, raise_msg["normative_approved"]
      refute_equal 1, raise_msg.dig("training_examples", 0, "output")

      spec_at_least = File.join(dir, "at_least_spec.rb")
      File.write(spec_at_least, <<~'SPEC')
        class Flags
          def self.ok?(code)
            1
          end
        end
        RSpec.describe Flags do
          it "asserts a change of at least 1 only" do
            n = 0
            expect { n += Flags.ok?(1) }.to change { n }.by_at_least(1)
          end
        end
      SPEC
      assert_equal true, (1 - 0) >= 1
      refute_equal true, (0 - 0) >= 1
      at_least = RailsFormal::AppRuleRecovery.recover_target(dir, spec_at_least, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", at_least["status"]
      refute_equal "lookup", at_least["domain"]
      assert_equal "missing_example", at_least["status"]
      assert_empty at_least["training_examples"]
      assert_equal false, at_least["normative_approved"]
      refute_equal 1, at_least.dig("training_examples", 0, "output")

      spec_twice = File.join(dir, "twice_spec.rb")
      File.write(spec_twice, <<~'SPEC')
        class Flags
          def self.ok?(code)
            yield
            yield
            1
          end
        end
        RSpec.describe Flags do
          it "asserts two yields only" do
            expect { |b| Flags.ok?(1, &b) }.to yield_control.twice
          end
        end
      SPEC
      twice_count = 0
      twice_probe = ->(&block) { 2.times { twice_count += 1; block.call }; 1 }
      twice_probe.call { }
      assert_equal 2, twice_count
      refute_equal 2, 1
      twice_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_twice, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", twice_row["status"]
      refute_equal "lookup", twice_row["domain"]
      assert_equal "missing_example", twice_row["status"]
      assert_empty twice_row["training_examples"]
      assert_equal false, twice_row["normative_approved"]
      refute_equal 1, twice_row.dig("training_examples", 0, "output")

      spec_exactly = File.join(dir, "exactly_spec.rb")
      File.write(spec_exactly, <<~'SPEC')
        class Flags
          def self.ok?(code)
            yield
            1
          end
        end
        RSpec.describe Flags do
          it "asserts exactly one yield only" do
            expect { |b| Flags.ok?(1, &b) }.to yield_control.exactly(1)
          end
        end
      SPEC
      exactly_count = 0
      exactly_probe = ->(&block) { exactly_count += 1; block.call; 1 }
      exactly_probe.call { }
      assert_equal 1, exactly_count
      refute_equal 1, 2
      exactly_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_exactly, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", exactly_row["status"]
      refute_equal "lookup", exactly_row["domain"]
      assert_equal "missing_example", exactly_row["status"]
      assert_empty exactly_row["training_examples"]
      assert_equal false, exactly_row["normative_approved"]
      refute_equal 1, exactly_row.dig("training_examples", 0, "output")

      spec_include_matcher = File.join(dir, "include_matcher_spec.rb")
      File.write(spec_include_matcher, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 2]
          end
        end
        RSpec.describe Flags do
          it "asserts an odd member only" do
            expect(Flags.ok?(1)).to include(be_odd)
          end
        end
      SPEC
      assert_equal true, [1, 2].any?(&:odd?)
      refute_equal true, [2, 4].any?(&:odd?)
      include_matcher_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_matcher, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_matcher_row["status"]
      refute_equal "missing_example", include_matcher_row["status"]
      assert_equal "include_odd", include_matcher_row["domain"]
      refute_equal "lookup", include_matcher_row["domain"]
      assert_equal ["odd"], include_matcher_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, 2]], include_matcher_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, 2]], include_matcher_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, include_matcher_row["normative_approved"]
      refute_equal [1, 2], include_matcher_row.dig("training_examples", 0, "output")

      spec_include_even = File.join(dir, "include_even_spec.rb")
      File.write(spec_include_even, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 2]
          end
        end
        RSpec.describe Flags do
          it "asserts an even member only" do
            expect(Flags.ok?(1)).to include(be_even)
          end
        end
      SPEC
      assert_equal true, [1, 2].any?(&:even?)
      refute_equal true, [1, 3].any?(&:even?)
      include_even_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_even, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_even_row["status"]
      refute_equal "missing_example", include_even_row["status"]
      assert_equal "include_even", include_even_row["domain"]
      refute_equal "include_odd", include_even_row["domain"]
      refute_equal "lookup", include_even_row["domain"]
      assert_equal ["even"], include_even_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, 2]], include_even_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, 2]], include_even_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, include_even_row["normative_approved"]
      refute_equal [1, 2], include_even_row.dig("training_examples", 0, "output")

      spec_not_even = File.join(dir, "not_include_even_spec.rb")
      File.write(spec_not_even, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 3]
          end
        end
        RSpec.describe Flags do
          it "asserts no even members" do
            expect(Flags.ok?(1)).not_to include(be_even)
          end
        end
      SPEC
      refute_equal true, [1, 3].any?(&:even?)
      not_even_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_even, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_even_row["status"]
      refute_equal "missing_example", not_even_row["status"]
      assert_equal "exclude_even", not_even_row["domain"]
      refute_equal "include_even", not_even_row["domain"]
      refute_equal "all_odd", not_even_row["domain"]
      refute_equal "lookup", not_even_row["domain"]
      assert_equal ["no_even"], not_even_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, 3]], not_even_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, 3]], not_even_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, not_even_row["normative_approved"]
      refute_equal [1, 3], not_even_row.dig("training_examples", 0, "output")

      spec_all_odd = File.join(dir, "all_odd_spec.rb")
      File.write(spec_all_odd, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 3]
          end
        end
        RSpec.describe Flags do
          it "asserts every member is odd" do
            expect(Flags.ok?(1)).to all(be_odd)
          end
        end
      SPEC
      assert_equal true, [1, 3].all?(&:odd?)
      refute_equal true, [1, 2].all?(&:odd?)
      all_odd_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_all_odd, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", all_odd_row["status"]
      refute_equal "missing_example", all_odd_row["status"]
      assert_equal "all_odd", all_odd_row["domain"]
      refute_equal "include_odd", all_odd_row["domain"]
      refute_equal "lookup", all_odd_row["domain"]
      assert_equal ["all_odd"], all_odd_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, 3]], all_odd_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, 3]], all_odd_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, all_odd_row["normative_approved"]
      refute_equal [1, 3], all_odd_row.dig("training_examples", 0, "output")

      spec_all_even = File.join(dir, "all_even_spec.rb")
      File.write(spec_all_even, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [2, 4]
          end
        end
        RSpec.describe Flags do
          it "asserts every member is even" do
            expect(Flags.ok?(1)).to all(be_even)
          end
        end
      SPEC
      assert_equal true, [2, 4].all?(&:even?)
      all_even_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_all_even, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", all_even_row["status"]
      refute_equal "missing_example", all_even_row["status"]
      assert_equal "all_even", all_even_row["domain"]
      refute_equal "all_odd", all_even_row["domain"]
      refute_equal "lookup", all_even_row["domain"]
      assert_equal ["all_even"], all_even_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[2, 4]], all_even_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[2, 4]], all_even_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, all_even_row["normative_approved"]
      refute_equal [2, 4], all_even_row.dig("training_examples", 0, "output")

      spec_all_pos = File.join(dir, "all_positive_spec.rb")
      File.write(spec_all_pos, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 3]
          end
        end
        RSpec.describe Flags do
          it "asserts every member is positive" do
            expect(Flags.ok?(1)).to all(be_positive)
          end
        end
      SPEC
      assert_equal true, [1, 3].all?(&:positive?)
      all_pos_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_all_pos, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", all_pos_row["status"]
      refute_equal "missing_example", all_pos_row["status"]
      assert_equal "all_positive", all_pos_row["domain"]
      refute_equal "all_odd", all_pos_row["domain"]
      refute_equal "lookup", all_pos_row["domain"]
      assert_equal ["all_positive"], all_pos_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, 3]], all_pos_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, 3]], all_pos_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, all_pos_row["normative_approved"]
      refute_equal [1, 3], all_pos_row.dig("training_examples", 0, "output")

      spec_all_neg = File.join(dir, "all_negative_spec.rb")
      File.write(spec_all_neg, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1, -3]
          end
        end
        RSpec.describe Flags do
          it "asserts every member is negative" do
            expect(Flags.ok?(1)).to all(be_negative)
          end
        end
      SPEC
      assert_equal true, [-1, -3].all?(&:negative?)
      all_neg_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_all_neg, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", all_neg_row["status"]
      refute_equal "missing_example", all_neg_row["status"]
      assert_equal "all_negative", all_neg_row["domain"]
      refute_equal "all_positive", all_neg_row["domain"]
      refute_equal "lookup", all_neg_row["domain"]
      assert_equal ["all_negative"], all_neg_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[-1, -3]], all_neg_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[-1, -3]], all_neg_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, all_neg_row["normative_approved"]
      refute_equal [-1, -3], all_neg_row.dig("training_examples", 0, "output")

      spec_include_pos = File.join(dir, "include_positive_spec.rb")
      File.write(spec_include_pos, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, -2]
          end
        end
        RSpec.describe Flags do
          it "asserts a positive member only" do
            expect(Flags.ok?(1)).to include(be_positive)
          end
        end
      SPEC
      assert_equal true, [1, -2].any?(&:positive?)
      include_pos_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_pos, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_pos_row["status"]
      refute_equal "missing_example", include_pos_row["status"]
      assert_equal "include_positive", include_pos_row["domain"]
      refute_equal "all_positive", include_pos_row["domain"]
      refute_equal "include_odd", include_pos_row["domain"]
      refute_equal "lookup", include_pos_row["domain"]
      assert_equal ["positive"], include_pos_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, -2]], include_pos_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, -2]], include_pos_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, include_pos_row["normative_approved"]
      refute_equal [1, -2], include_pos_row.dig("training_examples", 0, "output")

      spec_include_neg = File.join(dir, "include_negative_spec.rb")
      File.write(spec_include_neg, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, -2]
          end
        end
        RSpec.describe Flags do
          it "asserts a negative member only" do
            expect(Flags.ok?(1)).to include(be_negative)
          end
        end
      SPEC
      assert_equal true, [1, -2].any?(&:negative?)
      include_neg_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_neg, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_neg_row["status"]
      refute_equal "missing_example", include_neg_row["status"]
      assert_equal "include_negative", include_neg_row["domain"]
      refute_equal "include_positive", include_neg_row["domain"]
      refute_equal "all_negative", include_neg_row["domain"]
      refute_equal "lookup", include_neg_row["domain"]
      assert_equal ["negative"], include_neg_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, -2]], include_neg_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, -2]], include_neg_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, include_neg_row["normative_approved"]
      refute_equal [1, -2], include_neg_row.dig("training_examples", 0, "output")

      spec_include_zero = File.join(dir, "include_zero_spec.rb")
      File.write(spec_include_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts a zero member only" do
            expect(Flags.ok?(1)).to include(be_zero)
          end
        end
      SPEC
      assert_equal true, [0, 1].any?(&:zero?)
      include_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_zero, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_zero_row["status"]
      refute_equal "missing_example", include_zero_row["status"]
      assert_equal "include_zero", include_zero_row["domain"]
      refute_equal "include_negative", include_zero_row["domain"]
      refute_equal "include_even", include_zero_row["domain"]
      refute_equal "lookup", include_zero_row["domain"]
      assert_equal ["zero"], include_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[0, 1]], include_zero_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[0, 1]], include_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, include_zero_row["normative_approved"]
      refute_equal [0, 1], include_zero_row.dig("training_examples", 0, "output")

      spec_all_zero = File.join(dir, "all_zero_spec.rb")
      File.write(spec_all_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0]
          end
        end
        RSpec.describe Flags do
          it "asserts every member is zero" do
            expect(Flags.ok?(1)).to all(be_zero)
          end
        end
      SPEC
      assert_equal true, [0].all?(&:zero?)
      all_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_all_zero, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", all_zero_row["status"]
      refute_equal "missing_example", all_zero_row["status"]
      assert_equal "all_zero", all_zero_row["domain"]
      refute_equal "include_zero", all_zero_row["domain"]
      refute_equal "all_even", all_zero_row["domain"]
      refute_equal "lookup", all_zero_row["domain"]
      assert_equal ["all_zero"], all_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[0]], all_zero_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[0]], all_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, all_zero_row["normative_approved"]
      refute_equal [0], all_zero_row.dig("training_examples", 0, "output")

      spec_not_neg = File.join(dir, "not_include_negative_spec.rb")
      File.write(spec_not_neg, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1]
          end
        end
        RSpec.describe Flags do
          it "asserts no negative member" do
            expect(Flags.ok?(1)).not_to include(be_negative)
          end
        end
      SPEC
      assert_equal true, [1].none?(&:negative?)
      not_neg_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_neg, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_neg_row["status"]
      refute_equal "missing_example", not_neg_row["status"]
      assert_equal "exclude_negative", not_neg_row["domain"]
      refute_equal "include_negative", not_neg_row["domain"]
      refute_equal "all_zero", not_neg_row["domain"]
      refute_equal "exclude_odd", not_neg_row["domain"]
      refute_equal "lookup", not_neg_row["domain"]
      assert_equal ["no_negative"], not_neg_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1]], not_neg_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1]], not_neg_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, not_neg_row["normative_approved"]
      refute_equal [1], not_neg_row.dig("training_examples", 0, "output")

      spec_not_pos = File.join(dir, "not_include_positive_spec.rb")
      File.write(spec_not_pos, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1, -3]
          end
        end
        RSpec.describe Flags do
          it "asserts no positive member" do
            expect(Flags.ok?(1)).not_to include(be_positive)
          end
        end
      SPEC
      assert_equal true, [-1, -3].none?(&:positive?)
      not_pos_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_pos, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_pos_row["status"]
      refute_equal "missing_example", not_pos_row["status"]
      assert_equal "exclude_positive", not_pos_row["domain"]
      refute_equal "include_positive", not_pos_row["domain"]
      refute_equal "exclude_negative", not_pos_row["domain"]
      refute_equal "all_negative", not_pos_row["domain"]
      refute_equal "lookup", not_pos_row["domain"]
      assert_equal ["no_positive"], not_pos_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[-1, -3]], not_pos_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[-1, -3]], not_pos_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, not_pos_row["normative_approved"]
      refute_equal [-1, -3], not_pos_row.dig("training_examples", 0, "output")

      spec_not_even = File.join(dir, "not_include_even_spec.rb")
      File.write(spec_not_even, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 3]
          end
        end
        RSpec.describe Flags do
          it "asserts no even member" do
            expect(Flags.ok?(1)).not_to include(be_even)
          end
        end
      SPEC
      assert_equal true, [1, 3].none?(&:even?)
      not_even_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_even, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_even_row["status"]
      refute_equal "missing_example", not_even_row["status"]
      assert_equal "exclude_even", not_even_row["domain"]
      refute_equal "include_even", not_even_row["domain"]
      refute_equal "all_odd", not_even_row["domain"]
      refute_equal "exclude_positive", not_even_row["domain"]
      refute_equal "lookup", not_even_row["domain"]
      assert_equal ["no_even"], not_even_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, 3]], not_even_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, 3]], not_even_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, not_even_row["normative_approved"]
      refute_equal [1, 3], not_even_row.dig("training_examples", 0, "output")

      spec_not_zero = File.join(dir, "not_include_zero_spec.rb")
      File.write(spec_not_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 3]
          end
        end
        RSpec.describe Flags do
          it "asserts no zero member" do
            expect(Flags.ok?(1)).not_to include(be_zero)
          end
        end
      SPEC
      assert_equal true, [1, 3].none?(&:zero?)
      not_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_zero, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_zero_row["status"]
      refute_equal "missing_example", not_zero_row["status"]
      assert_equal "exclude_zero", not_zero_row["domain"]
      refute_equal "include_zero", not_zero_row["domain"]
      refute_equal "all_zero", not_zero_row["domain"]
      refute_equal "exclude_even", not_zero_row["domain"]
      refute_equal "lookup", not_zero_row["domain"]
      assert_equal ["no_zero"], not_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, 3]], not_zero_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, 3]], not_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, not_zero_row["normative_approved"]
      refute_equal [1, 3], not_zero_row.dig("training_examples", 0, "output")

      spec_odd_even = File.join(dir, "include_odd_even_spec.rb")
      File.write(spec_odd_even, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 2]
          end
        end
        RSpec.describe Flags do
          it "asserts an odd member and an even member" do
            expect(Flags.ok?(1)).to include(be_odd, be_even)
          end
        end
      SPEC
      assert_equal true, [1, 2].any?(&:odd?) && [1, 2].any?(&:even?)
      odd_even_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_odd_even, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", odd_even_row["status"]
      refute_equal "missing_example", odd_even_row["status"]
      assert_equal "include_odd_even", odd_even_row["domain"]
      refute_equal "include_odd", odd_even_row["domain"]
      refute_equal "include_even", odd_even_row["domain"]
      refute_equal "lookup", odd_even_row["domain"]
      assert_equal ["odd_even"], odd_even_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, 2]], odd_even_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, 2]], odd_even_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, odd_even_row["normative_approved"]
      refute_equal [1, 2], odd_even_row.dig("training_examples", 0, "output")

      spec_dup_odd = File.join(dir, "include_dup_odd_spec.rb")
      File.write(spec_dup_odd, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 2]
          end
        end
        RSpec.describe Flags do
          it "asserts two odd matchers" do
            expect(Flags.ok?(1)).to include(be_odd, be_odd)
          end
        end
      SPEC
      assert_equal true, [1, 2].any?(&:odd?)
      dup_odd_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_dup_odd, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", dup_odd_row["status"]
      refute_equal "include_odd_even", dup_odd_row["domain"]
      refute_equal "include_odd", dup_odd_row["domain"]
      assert_equal "missing_example", dup_odd_row["status"]
      assert_equal false, dup_odd_row["normative_approved"]

      spec_contain_matcher = File.join(dir, "contain_exactly_matcher_spec.rb")
      File.write(spec_contain_matcher, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 2]
          end
        end
        RSpec.describe Flags do
          it "asserts one odd and one even matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_odd, be_even)
          end
        end
      SPEC
      assert_equal true, [1, 2].size == 2 && [1, 2].any?(&:odd?) && [1, 2].any?(&:even?)
      contain_matcher_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_contain_matcher, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", contain_matcher_row["status"]
      refute_equal "missing_example", contain_matcher_row["status"]
      assert_equal "contain_odd_even", contain_matcher_row["domain"]
      refute_equal "include_odd_even", contain_matcher_row["domain"]
      refute_equal "collection", contain_matcher_row["domain"]
      refute_equal "lookup", contain_matcher_row["domain"]
      assert_equal ["contain_odd_even"], contain_matcher_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, 2]], contain_matcher_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, 2]], contain_matcher_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, contain_matcher_row["normative_approved"]
      refute_equal [1, 2], contain_matcher_row.dig("training_examples", 0, "output")

      spec_two_odds = File.join(dir, "contain_exactly_two_odds_spec.rb")
      File.write(spec_two_odds, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 3]
          end
        end
        RSpec.describe Flags do
          it "asserts two odd matchers" do
            expect(Flags.ok?(1)).to contain_exactly(be_odd, be_odd)
          end
        end
      SPEC
      assert_equal true, [1, 3].all?(&:odd?)
      two_odds_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_two_odds, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", two_odds_row["status"]
      refute_equal "missing_example", two_odds_row["status"]
      assert_equal "contain_odd_odd", two_odds_row["domain"]
      refute_equal "contain_odd_even", two_odds_row["domain"]
      refute_equal "all_odd", two_odds_row["domain"]
      refute_equal "collection", two_odds_row["domain"]
      assert_equal ["contain_odd_odd"], two_odds_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, 3]], two_odds_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, 3]], two_odds_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, two_odds_row["normative_approved"]
      refute_equal [1, 3], two_odds_row.dig("training_examples", 0, "output")

      spec_two_evens = File.join(dir, "contain_exactly_two_evens_spec.rb")
      File.write(spec_two_evens, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [2, 4]
          end
        end
        RSpec.describe Flags do
          it "asserts two even matchers" do
            expect(Flags.ok?(1)).to contain_exactly(be_even, be_even)
          end
        end
      SPEC
      assert_equal true, [2, 4].all?(&:even?)
      two_evens_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_two_evens, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", two_evens_row["status"]
      refute_equal "missing_example", two_evens_row["status"]
      assert_equal "contain_even_even", two_evens_row["domain"]
      refute_equal "contain_odd_odd", two_evens_row["domain"]
      refute_equal "contain_odd_even", two_evens_row["domain"]
      refute_equal "all_even", two_evens_row["domain"]
      refute_equal "collection", two_evens_row["domain"]
      assert_equal ["contain_even_even"], two_evens_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[2, 4]], two_evens_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[2, 4]], two_evens_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, two_evens_row["normative_approved"]
      refute_equal [2, 4], two_evens_row.dig("training_examples", 0, "output")

      spec_mixed_lit = File.join(dir, "contain_exactly_mixed_literal_spec.rb")
      File.write(spec_mixed_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 2]
          end
        end
        RSpec.describe Flags do
          it "asserts a literal and an even matcher" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_even)
          end
        end
      SPEC
      assert_equal true, [1, 2].include?(1) && [1, 2].any?(&:even?)
      mixed_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_lit, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_lit_row["status"]
      refute_equal "missing_example", mixed_lit_row["status"]
      assert_equal "contain_literal_even", mixed_lit_row["domain"]
      refute_equal "contain_even_even", mixed_lit_row["domain"]
      refute_equal "collection", mixed_lit_row["domain"]
      assert_equal ["contain_literal_even"], mixed_lit_row["training_examples"].map { |row| row["parity"] }
      assert_equal [1], mixed_lit_row["training_examples"].map { |row| row["literal"] }
      assert_equal [[1, 2]], mixed_lit_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, 2]], mixed_lit_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, mixed_lit_row["normative_approved"]
      refute_equal [1, 2], mixed_lit_row.dig("training_examples", 0, "output")

      spec_pos_neg = File.join(dir, "contain_exactly_pos_neg_spec.rb")
      File.write(spec_pos_neg, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, -2]
          end
        end
        RSpec.describe Flags do
          it "asserts one positive and one negative matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_positive, be_negative)
          end
        end
      SPEC
      assert_equal true, [1, -2].size == 2 && [1, -2].any?(&:positive?) && [1, -2].any?(&:negative?)
      pos_neg_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_pos_neg, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", pos_neg_row["status"]
      refute_equal "missing_example", pos_neg_row["status"]
      assert_equal "contain_positive_negative", pos_neg_row["domain"]
      refute_equal "contain_odd_even", pos_neg_row["domain"]
      refute_equal "collection", pos_neg_row["domain"]
      assert_equal ["contain_positive_negative"], pos_neg_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, -2]], pos_neg_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, -2]], pos_neg_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, pos_neg_row["normative_approved"]
      refute_equal [1, -2], pos_neg_row.dig("training_examples", 0, "output")

      spec_two_pos = File.join(dir, "contain_exactly_two_positives_spec.rb")
      File.write(spec_two_pos, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 2]
          end
        end
        RSpec.describe Flags do
          it "asserts two positive matchers" do
            expect(Flags.ok?(1)).to contain_exactly(be_positive, be_positive)
          end
        end
      SPEC
      assert_equal true, [1, 2].size == 2 && [1, 2].all?(&:positive?)
      two_pos_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_two_pos, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", two_pos_row["status"]
      refute_equal "missing_example", two_pos_row["status"]
      assert_equal "contain_positive_positive", two_pos_row["domain"]
      refute_equal "contain_positive_negative", two_pos_row["domain"]
      refute_equal "collection", two_pos_row["domain"]
      assert_equal ["contain_positive_positive"], two_pos_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, 2]], two_pos_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, 2]], two_pos_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, two_pos_row["normative_approved"]
      refute_equal [1, 2], two_pos_row.dig("training_examples", 0, "output")

      spec_two_pos_rev = File.join(dir, "contain_exactly_two_positives_reversed_spec.rb")
      File.write(spec_two_pos_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [2, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts two positive matchers in reverse" do
            expect(Flags.ok?(1)).to contain_exactly(be_positive, be_positive)
          end
        end
      SPEC
      assert_equal true, [2, 1].all?(&:positive?)
      two_pos_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_two_pos_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", two_pos_rev_row["status"]
      assert_equal "contain_positive_positive", two_pos_rev_row["domain"]
      assert_equal [[2, 1]], two_pos_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, two_pos_rev_row["normative_approved"]
      refute_equal [2, 1], two_pos_rev_row.dig("training_examples", 0, "output")

      spec_two_pos_match = File.join(dir, "match_array_two_positives_spec.rb")
      File.write(spec_two_pos_match, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 2]
          end
        end
        RSpec.describe Flags do
          it "matches two positive matchers" do
            expect(Flags.ok?(1)).to match_array([be_positive, be_positive])
          end
        end
      SPEC
      assert_equal true, [1, 2].all?(&:positive?)
      two_pos_match_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_two_pos_match, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", two_pos_match_row["status"]
      assert_equal "contain_positive_positive", two_pos_match_row["domain"]
      refute_equal "collection", two_pos_match_row["domain"]
      assert_equal [[1, 2]], two_pos_match_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, two_pos_match_row["normative_approved"]

      spec_two_neg = File.join(dir, "contain_exactly_two_negatives_spec.rb")
      File.write(spec_two_neg, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1, -2]
          end
        end
        RSpec.describe Flags do
          it "asserts two negative matchers" do
            expect(Flags.ok?(1)).to contain_exactly(be_negative, be_negative)
          end
        end
      SPEC
      assert_equal true, [-1, -2].size == 2 && [-1, -2].all?(&:negative?)
      two_neg_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_two_neg, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", two_neg_row["status"]
      refute_equal "missing_example", two_neg_row["status"]
      assert_equal "contain_negative_negative", two_neg_row["domain"]
      refute_equal "contain_positive_positive", two_neg_row["domain"]
      refute_equal "contain_positive_negative", two_neg_row["domain"]
      refute_equal "collection", two_neg_row["domain"]
      assert_equal ["contain_negative_negative"], two_neg_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[-1, -2]], two_neg_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[-1, -2]], two_neg_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, two_neg_row["normative_approved"]
      refute_equal [-1, -2], two_neg_row.dig("training_examples", 0, "output")

      spec_two_neg_rev = File.join(dir, "contain_exactly_two_negatives_reversed_spec.rb")
      File.write(spec_two_neg_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-2, -1]
          end
        end
        RSpec.describe Flags do
          it "asserts two negative matchers in reverse" do
            expect(Flags.ok?(1)).to contain_exactly(be_negative, be_negative)
          end
        end
      SPEC
      assert_equal true, [-2, -1].all?(&:negative?)
      two_neg_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_two_neg_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", two_neg_rev_row["status"]
      assert_equal "contain_negative_negative", two_neg_rev_row["domain"]
      assert_equal [[-2, -1]], two_neg_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, two_neg_rev_row["normative_approved"]
      refute_equal [-2, -1], two_neg_rev_row.dig("training_examples", 0, "output")

      spec_two_neg_match = File.join(dir, "match_array_two_negatives_spec.rb")
      File.write(spec_two_neg_match, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1, -2]
          end
        end
        RSpec.describe Flags do
          it "matches two negative matchers" do
            expect(Flags.ok?(1)).to match_array([be_negative, be_negative])
          end
        end
      SPEC
      assert_equal true, [-1, -2].all?(&:negative?)
      two_neg_match_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_two_neg_match, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", two_neg_match_row["status"]
      assert_equal "contain_negative_negative", two_neg_match_row["domain"]
      refute_equal "collection", two_neg_match_row["domain"]
      assert_equal [[-1, -2]], two_neg_match_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, two_neg_match_row["normative_approved"]

      spec_mixed_neg_lit = File.join(dir, "contain_exactly_mixed_negative_literal_spec.rb")
      File.write(spec_mixed_neg_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1, -2]
          end
        end
        RSpec.describe Flags do
          it "asserts a literal and a negative matcher" do
            expect(Flags.ok?(1)).to contain_exactly(-1, be_negative)
          end
        end
      SPEC
      assert_equal true, [-1, -2].include?(-1) && [-1, -2].any?(&:negative?)
      mixed_neg_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_neg_lit, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_neg_lit_row["status"]
      refute_equal "missing_example", mixed_neg_lit_row["status"]
      assert_equal "contain_literal_negative", mixed_neg_lit_row["domain"]
      refute_equal "contain_negative_negative", mixed_neg_lit_row["domain"]
      refute_equal "collection", mixed_neg_lit_row["domain"]
      assert_equal ["contain_literal_negative"], mixed_neg_lit_row["training_examples"].map { |row| row["parity"] }
      assert_equal [-1], mixed_neg_lit_row["training_examples"].map { |row| row["literal"] }
      assert_equal [[-1, -2]], mixed_neg_lit_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, mixed_neg_lit_row["normative_approved"]
      refute_equal [-1, -2], mixed_neg_lit_row.dig("training_examples", 0, "output")

      spec_mixed_neg_overlap = File.join(dir, "contain_exactly_mixed_negative_overlap_spec.rb")
      File.write(spec_mixed_neg_overlap, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1, -1]
          end
        end
        RSpec.describe Flags do
          it "asserts a duplicated negative literal" do
            expect(Flags.ok?(1)).to contain_exactly(-1, be_negative)
          end
        end
      SPEC
      mixed_neg_overlap_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_neg_overlap, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_neg_overlap_row["status"]
      assert_equal "contain_literal_negative", mixed_neg_overlap_row["domain"]
      assert_equal [[-1, -1]], mixed_neg_overlap_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, mixed_neg_overlap_row["normative_approved"]

      spec_mixed_neg_float = File.join(dir, "contain_exactly_mixed_negative_float_spec.rb")
      File.write(spec_mixed_neg_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1, -2.0]
          end
        end
        RSpec.describe Flags do
          it "asserts a literal and a negative matcher with a float member" do
            expect(Flags.ok?(1)).to contain_exactly(-1, be_negative)
          end
        end
      SPEC
      mixed_neg_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_neg_float, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", mixed_neg_float_row["status"]
      assert_equal "missing_example", mixed_neg_float_row["status"]
      assert_equal false, mixed_neg_float_row["normative_approved"]

      spec_mixed_neg_not = File.join(dir, "not_contain_exactly_mixed_negative_literal_spec.rb")
      File.write(spec_mixed_neg_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1, 0]
          end
        end
        RSpec.describe Flags do
          it "rejects a literal and a negative matcher" do
            expect(Flags.ok?(1)).not_to contain_exactly(-1, be_negative)
          end
        end
      SPEC
      mixed_neg_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_neg_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", mixed_neg_not_row["status"]
      assert_equal "missing_example", mixed_neg_not_row["status"]
      assert_equal false, mixed_neg_not_row["normative_approved"]

      spec_mixed_zero_neg_lit = File.join(dir, "contain_exactly_mixed_zero_negative_literal_spec.rb")
      File.write(spec_mixed_zero_neg_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0, -1]
          end
        end
        RSpec.describe Flags do
          it "asserts a zero literal and a negative matcher" do
            expect(Flags.ok?(1)).to contain_exactly(0, be_negative)
          end
        end
      SPEC
      mixed_zero_neg_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_zero_neg_lit, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_zero_neg_lit_row["status"]
      assert_equal "contain_literal_negative", mixed_zero_neg_lit_row["domain"]
      assert_equal [0], mixed_zero_neg_lit_row["training_examples"].map { |row| row["literal"] }
      assert_equal false, mixed_zero_neg_lit_row["normative_approved"]

      spec_mixed_pos_neg_lit = File.join(dir, "contain_exactly_mixed_positive_negative_literal_spec.rb")
      File.write(spec_mixed_pos_neg_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, -2]
          end
        end
        RSpec.describe Flags do
          it "asserts a positive literal and a negative matcher" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_negative)
          end
        end
      SPEC
      mixed_pos_neg_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_pos_neg_lit, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_pos_neg_lit_row["status"]
      assert_equal "contain_literal_negative", mixed_pos_neg_lit_row["domain"]
      assert_equal [1], mixed_pos_neg_lit_row["training_examples"].map { |row| row["literal"] }
      assert_equal false, mixed_pos_neg_lit_row["normative_approved"]

      spec_mixed_nil_lit = File.join(dir, "contain_exactly_mixed_nil_literal_spec.rb")
      File.write(spec_mixed_nil_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, nil]
          end
        end
        RSpec.describe Flags do
          it "asserts a literal and a nil matcher" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_nil)
          end
        end
      SPEC
      assert_equal true, [1, nil].include?(1) && [1, nil].any?(&:nil?)
      mixed_nil_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_nil_lit, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_nil_lit_row["status"]
      refute_equal "missing_example", mixed_nil_lit_row["status"]
      assert_equal "contain_literal_nil", mixed_nil_lit_row["domain"]
      refute_equal "contain_literal_negative", mixed_nil_lit_row["domain"]
      refute_equal "nil", mixed_nil_lit_row["domain"]
      refute_equal "collection", mixed_nil_lit_row["domain"]
      assert_equal ["contain_literal_nil"], mixed_nil_lit_row["training_examples"].map { |row| row["parity"] }
      assert_equal [1], mixed_nil_lit_row["training_examples"].map { |row| row["literal"] }
      assert_equal [[1, nil]], mixed_nil_lit_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, mixed_nil_lit_row["normative_approved"]
      refute_equal [1, nil], mixed_nil_lit_row.dig("training_examples", 0, "output")

      spec_mixed_nil_reversed = File.join(dir, "contain_exactly_mixed_nil_reversed_spec.rb")
      File.write(spec_mixed_nil_reversed, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts a nil member and a literal in reverse" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_nil)
          end
        end
      SPEC
      mixed_nil_reversed_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_nil_reversed, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_nil_reversed_row["status"]
      assert_equal "contain_literal_nil", mixed_nil_reversed_row["domain"]
      assert_equal [[nil, 1]], mixed_nil_reversed_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, mixed_nil_reversed_row["normative_approved"]

      spec_mixed_nil_float = File.join(dir, "contain_exactly_mixed_nil_float_spec.rb")
      File.write(spec_mixed_nil_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1.0, nil]
          end
        end
        RSpec.describe Flags do
          it "asserts a literal and a nil matcher with a float member" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_nil)
          end
        end
      SPEC
      mixed_nil_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_nil_float, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", mixed_nil_float_row["status"]
      assert_equal "missing_example", mixed_nil_float_row["status"]
      assert_equal false, mixed_nil_float_row["normative_approved"]

      spec_mixed_nil_not = File.join(dir, "not_contain_exactly_mixed_nil_literal_spec.rb")
      File.write(spec_mixed_nil_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, false]
          end
        end
        RSpec.describe Flags do
          it "rejects a literal and a nil matcher" do
            expect(Flags.ok?(1)).not_to contain_exactly(1, be_nil)
          end
        end
      SPEC
      mixed_nil_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_nil_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", mixed_nil_not_row["status"]
      assert_equal "missing_example", mixed_nil_not_row["status"]
      assert_equal false, mixed_nil_not_row["normative_approved"]

      spec_include_literal_nil = File.join(dir, "include_literal_nil_spec.rb")
      File.write(spec_include_literal_nil, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, nil]
          end
        end
        RSpec.describe Flags do
          it "includes a literal and a nil matcher" do
            expect(Flags.ok?(1)).to include(1, be_nil)
          end
        end
      SPEC
      include_literal_nil_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_nil, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_literal_nil_row["status"]
      refute_equal "missing_example", include_literal_nil_row["status"]
      assert_equal "include_literal_nil", include_literal_nil_row["domain"]
      refute_equal "contain_literal_nil", include_literal_nil_row["domain"]
      refute_equal "include_be_nil_truthy", include_literal_nil_row["domain"]
      refute_equal "collection", include_literal_nil_row["domain"]
      assert_equal ["include_literal_nil"], include_literal_nil_row["training_examples"].map { |row| row["parity"] }
      assert_equal [1], include_literal_nil_row["training_examples"].map { |row| row["literal"] }
      assert_equal [[1, nil]], include_literal_nil_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_literal_nil_row.fetch("candidates").size
      recovered_include_literal_nil_outputs = include_literal_nil_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_include_literal_nil_outputs, [1, nil]
      assert_includes recovered_include_literal_nil_outputs, [nil, 1]
      refute_includes recovered_include_literal_nil_outputs, [1, false]
      assert_equal false, include_literal_nil_row["normative_approved"]
      refute_equal [1, nil], include_literal_nil_row.dig("training_examples", 0, "output")

      spec_include_literal_nil_rev = File.join(dir, "include_be_nil_literal_spec.rb")
      File.write(spec_include_literal_nil_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, 1, 0]
          end
        end
        RSpec.describe Flags do
          it "includes a nil matcher and a literal with extras" do
            expect(Flags.ok?(1)).to include(be_nil, 1)
          end
        end
      SPEC
      include_literal_nil_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_nil_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_literal_nil_rev_row["status"]
      assert_equal "include_literal_nil", include_literal_nil_rev_row["domain"]
      assert_equal [[nil, 1, 0]], include_literal_nil_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_literal_nil_rev_row.fetch("candidates").size
      assert_equal false, include_literal_nil_rev_row["normative_approved"]

      spec_include_literal_nil_float = File.join(dir, "include_literal_nil_float_spec.rb")
      File.write(spec_include_literal_nil_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1.0, nil]
          end
        end
        RSpec.describe Flags do
          it "includes a float member and a nil matcher" do
            expect(Flags.ok?(1)).to include(1, be_nil)
          end
        end
      SPEC
      include_literal_nil_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_nil_float, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_literal_nil_float_row["status"]
      assert_equal "missing_example", include_literal_nil_float_row["status"]
      assert_equal false, include_literal_nil_float_row["normative_approved"]

      spec_include_literal_nil_array = File.join(dir, "include_literal_nil_array_spec.rb")
      File.write(spec_include_literal_nil_array, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, nil, []]
          end
        end
        RSpec.describe Flags do
          it "includes a literal, a nil matcher, and an array extra" do
            expect(Flags.ok?(1)).to include(1, be_nil)
          end
        end
      SPEC
      include_literal_nil_array_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_nil_array, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_literal_nil_array_row["status"]
      assert_equal "missing_example", include_literal_nil_array_row["status"]
      assert_equal false, include_literal_nil_array_row["normative_approved"]

      spec_include_literal_nil_not = File.join(dir, "not_include_literal_nil_spec.rb")
      File.write(spec_include_literal_nil_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            []
          end
        end
        RSpec.describe Flags do
          it "rejects a literal and a nil matcher" do
            expect(Flags.ok?(1)).not_to include(1, be_nil)
          end
        end
      SPEC
      include_literal_nil_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_nil_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_literal_nil_not_row["status"]
      assert_equal "missing_example", include_literal_nil_not_row["status"]
      assert_equal false, include_literal_nil_not_row["normative_approved"]

      spec_include_literal_falsey = File.join(dir, "include_literal_falsey_spec.rb")
      File.write(spec_include_literal_falsey, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, false]
          end
        end
        RSpec.describe Flags do
          it "includes a literal and a falsey matcher" do
            expect(Flags.ok?(1)).to include(1, be_falsey)
          end
        end
      SPEC
      include_literal_falsey_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_falsey, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_literal_falsey_row["status"]
      refute_equal "missing_example", include_literal_falsey_row["status"]
      assert_equal "include_literal_falsey", include_literal_falsey_row["domain"]
      refute_equal "contain_literal_falsey", include_literal_falsey_row["domain"]
      refute_equal "include_literal_nil", include_literal_falsey_row["domain"]
      refute_equal "collection", include_literal_falsey_row["domain"]
      assert_equal ["include_literal_falsey"], include_literal_falsey_row["training_examples"].map { |row| row["parity"] }
      assert_equal [1], include_literal_falsey_row["training_examples"].map { |row| row["literal"] }
      assert_equal [[1, false]], include_literal_falsey_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_literal_falsey_row.fetch("candidates").size
      recovered_include_literal_falsey_outputs = include_literal_falsey_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_include_literal_falsey_outputs, [1, false]
      assert_includes recovered_include_literal_falsey_outputs, [false, 1]
      refute_includes recovered_include_literal_falsey_outputs, [1, 0]
      assert_equal false, include_literal_falsey_row["normative_approved"]
      refute_equal [1, false], include_literal_falsey_row.dig("training_examples", 0, "output")

      spec_include_literal_falsey_rev = File.join(dir, "include_be_falsey_literal_spec.rb")
      File.write(spec_include_literal_falsey_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, 1, 0]
          end
        end
        RSpec.describe Flags do
          it "includes a reversed falsey matcher and extra members" do
            expect(Flags.ok?(1)).to include(be_falsey, 1)
          end
        end
      SPEC
      include_literal_falsey_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_falsey_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_literal_falsey_rev_row["status"]
      assert_equal "include_literal_falsey", include_literal_falsey_rev_row["domain"]
      assert_equal [[false, 1, 0]], include_literal_falsey_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_literal_falsey_rev_row.fetch("candidates").size
      assert_equal false, include_literal_falsey_rev_row["normative_approved"]

      spec_include_literal_falsey_float = File.join(dir, "include_literal_falsey_float_spec.rb")
      File.write(spec_include_literal_falsey_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1.0, false]
          end
        end
        RSpec.describe Flags do
          it "includes a float member and a falsey matcher" do
            expect(Flags.ok?(1)).to include(1, be_falsey)
          end
        end
      SPEC
      include_literal_falsey_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_falsey_float, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_literal_falsey_float_row["status"]
      assert_equal "missing_example", include_literal_falsey_float_row["status"]
      assert_equal false, include_literal_falsey_float_row["normative_approved"]

      spec_include_literal_falsey_array = File.join(dir, "include_literal_falsey_array_spec.rb")
      File.write(spec_include_literal_falsey_array, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, false, []]
          end
        end
        RSpec.describe Flags do
          it "includes a literal, a falsey matcher, and an array extra" do
            expect(Flags.ok?(1)).to include(1, be_falsey)
          end
        end
      SPEC
      include_literal_falsey_array_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_falsey_array, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_literal_falsey_array_row["status"]
      assert_equal "missing_example", include_literal_falsey_array_row["status"]
      assert_equal false, include_literal_falsey_array_row["normative_approved"]

      spec_include_literal_falsey_not = File.join(dir, "not_include_literal_falsey_spec.rb")
      File.write(spec_include_literal_falsey_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            []
          end
        end
        RSpec.describe Flags do
          it "rejects a literal and a falsey matcher" do
            expect(Flags.ok?(1)).not_to include(1, be_falsey)
          end
        end
      SPEC
      include_literal_falsey_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_falsey_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_literal_falsey_not_row["status"]
      assert_equal "missing_example", include_literal_falsey_not_row["status"]
      assert_equal false, include_literal_falsey_not_row["normative_approved"]

      spec_include_literal_literal_nil = File.join(dir, "include_literal_literal_nil_spec.rb")
      File.write(spec_include_literal_literal_nil, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, nil, 0]
          end
        end
        RSpec.describe Flags do
          it "includes a literal and a nil literal" do
            expect(Flags.ok?(1)).to include(1, nil)
          end
        end
      SPEC
      include_literal_literal_nil_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_literal_nil, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_literal_literal_nil_row["status"]
      refute_equal "missing_example", include_literal_literal_nil_row["status"]
      assert_equal "include_literal_nil_literals", include_literal_literal_nil_row["domain"]
      refute_equal "include_literal_falsey", include_literal_literal_nil_row["domain"]
      refute_equal "include_literal_nil", include_literal_literal_nil_row["domain"]
      refute_equal "include", include_literal_literal_nil_row["domain"]
      assert_equal ["include_literal_nil_literals"], include_literal_literal_nil_row["training_examples"].map { |row| row["parity"] }
      assert_equal [1], include_literal_literal_nil_row["training_examples"].map { |row| row["literal"] }
      assert_equal [[1, nil, 0]], include_literal_literal_nil_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_literal_literal_nil_row.fetch("candidates").size
      recovered_include_literal_nil_literals_outputs = include_literal_literal_nil_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_include_literal_nil_literals_outputs, [1, nil, 0]
      assert_includes recovered_include_literal_nil_literals_outputs, [1, nil]
      refute_includes recovered_include_literal_nil_literals_outputs, [1, false]
      assert_equal false, include_literal_literal_nil_row["normative_approved"]
      refute_equal [1, nil, 0], include_literal_literal_nil_row.dig("training_examples", 0, "output")

      spec_include_literal_nil_literals_not = File.join(dir, "not_include_literal_nil_literals_spec.rb")
      File.write(spec_include_literal_nil_literals_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            []
          end
        end
        RSpec.describe Flags do
          it "rejects a literal and a nil literal" do
            expect(Flags.ok?(1)).not_to include(1, nil)
          end
        end
      SPEC
      include_literal_nil_literals_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_nil_literals_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_literal_nil_literals_not_row["status"]
      assert_equal "missing_example", include_literal_nil_literals_not_row["status"]
      assert_equal false, include_literal_nil_literals_not_row["normative_approved"]

      spec_include_literal_false = File.join(dir, "include_literal_false_spec.rb")
      File.write(spec_include_literal_false, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, false]
          end
        end
        RSpec.describe Flags do
          it "includes a literal and a false literal" do
            expect(Flags.ok?(1)).to include(1, false)
          end
        end
      SPEC
      include_literal_false_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_false, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_literal_false_row["status"]
      refute_equal "missing_example", include_literal_false_row["status"]
      assert_equal "include_literal_false_literals", include_literal_false_row["domain"]
      refute_equal "include_literal_falsey", include_literal_false_row["domain"]
      refute_equal "include_literal_nil_literals", include_literal_false_row["domain"]
      refute_equal "include", include_literal_false_row["domain"]
      refute_equal "collection", include_literal_false_row["domain"]
      assert_equal ["include_literal_false_literals"], include_literal_false_row["training_examples"].map { |row| row["parity"] }
      assert_equal [1], include_literal_false_row["training_examples"].map { |row| row["literal"] }
      assert_equal [[1, false]], include_literal_false_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_literal_false_row.fetch("candidates").size
      recovered_include_literal_false_outputs = include_literal_false_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_include_literal_false_outputs, [1, false]
      assert_includes recovered_include_literal_false_outputs, [false, 1]
      refute_includes recovered_include_literal_false_outputs, [1, nil]
      assert_equal false, include_literal_false_row["normative_approved"]
      refute_equal [1, false], include_literal_false_row.dig("training_examples", 0, "output")

      spec_include_literal_false_rev = File.join(dir, "include_false_literal_spec.rb")
      File.write(spec_include_literal_false_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, 1, 0]
          end
        end
        RSpec.describe Flags do
          it "allows reversed literal order and extra members" do
            expect(Flags.ok?(1)).to include(false, 1)
          end
        end
      SPEC
      include_literal_false_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_false_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_literal_false_rev_row["status"]
      assert_equal "include_literal_false_literals", include_literal_false_rev_row["domain"]
      assert_equal [[false, 1, 0]], include_literal_false_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_literal_false_rev_row.fetch("candidates").size
      assert_equal false, include_literal_false_rev_row["normative_approved"]

      spec_include_literal_false_float = File.join(dir, "include_literal_false_float_spec.rb")
      File.write(spec_include_literal_false_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1.0, false]
          end
        end
        RSpec.describe Flags do
          it "includes a float member and a false literal" do
            expect(Flags.ok?(1)).to include(1, false)
          end
        end
      SPEC
      include_literal_false_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_false_float, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_literal_false_float_row["status"]
      assert_equal "missing_example", include_literal_false_float_row["status"]
      assert_equal false, include_literal_false_float_row["normative_approved"]

      spec_include_literal_false_array = File.join(dir, "include_literal_false_array_spec.rb")
      File.write(spec_include_literal_false_array, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, false, []]
          end
        end
        RSpec.describe Flags do
          it "includes a literal, a false literal, and an array extra" do
            expect(Flags.ok?(1)).to include(1, false)
          end
        end
      SPEC
      include_literal_false_array_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_false_array, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_literal_false_array_row["status"]
      assert_equal "missing_example", include_literal_false_array_row["status"]
      assert_equal false, include_literal_false_array_row["normative_approved"]

      spec_include_literal_false_not = File.join(dir, "not_include_literal_false_spec.rb")
      File.write(spec_include_literal_false_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            []
          end
        end
        RSpec.describe Flags do
          it "rejects a literal and a false literal" do
            expect(Flags.ok?(1)).not_to include(1, false)
          end
        end
      SPEC
      include_literal_false_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_false_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_literal_false_not_row["status"]
      assert_equal "missing_example", include_literal_false_not_row["status"]
      assert_equal false, include_literal_false_not_row["normative_approved"]

      spec_include_literal_true = File.join(dir, "include_literal_true_spec.rb")
      File.write(spec_include_literal_true, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, true]
          end
        end
        RSpec.describe Flags do
          it "includes a literal and a true literal" do
            expect(Flags.ok?(1)).to include(1, true)
          end
        end
      SPEC
      include_literal_true_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_true, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_literal_true_row["status"]
      refute_equal "missing_example", include_literal_true_row["status"]
      assert_equal "include_literal_true_literals", include_literal_true_row["domain"]
      refute_equal "include_true_false", include_literal_true_row["domain"]
      refute_equal "include_literal_false_literals", include_literal_true_row["domain"]
      refute_equal "include", include_literal_true_row["domain"]
      refute_equal "collection", include_literal_true_row["domain"]
      assert_equal ["include_literal_true_literals"], include_literal_true_row["training_examples"].map { |row| row["parity"] }
      assert_equal [1], include_literal_true_row["training_examples"].map { |row| row["literal"] }
      assert_equal [[1, true]], include_literal_true_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_literal_true_row.fetch("candidates").size
      recovered_include_literal_true_outputs = include_literal_true_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_include_literal_true_outputs, [1, true]
      assert_includes recovered_include_literal_true_outputs, [true, 1]
      refute_includes recovered_include_literal_true_outputs, [1, false]
      assert_equal false, include_literal_true_row["normative_approved"]
      refute_equal [1, true], include_literal_true_row.dig("training_examples", 0, "output")

      spec_include_literal_true_rev = File.join(dir, "include_true_literal_spec.rb")
      File.write(spec_include_literal_true_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [true, 1, 0]
          end
        end
        RSpec.describe Flags do
          it "allows reversed literal order and extra members" do
            expect(Flags.ok?(1)).to include(true, 1)
          end
        end
      SPEC
      include_literal_true_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_true_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_literal_true_rev_row["status"]
      assert_equal "include_literal_true_literals", include_literal_true_rev_row["domain"]
      assert_equal [[true, 1, 0]], include_literal_true_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_literal_true_rev_row.fetch("candidates").size
      assert_equal false, include_literal_true_rev_row["normative_approved"]

      spec_include_literal_true_float = File.join(dir, "include_literal_true_float_spec.rb")
      File.write(spec_include_literal_true_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1.0, true]
          end
        end
        RSpec.describe Flags do
          it "includes a float member and a true literal" do
            expect(Flags.ok?(1)).to include(1, true)
          end
        end
      SPEC
      include_literal_true_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_true_float, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_literal_true_float_row["status"]
      assert_equal "missing_example", include_literal_true_float_row["status"]
      assert_equal false, include_literal_true_float_row["normative_approved"]

      spec_include_literal_true_array = File.join(dir, "include_literal_true_array_spec.rb")
      File.write(spec_include_literal_true_array, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, true, []]
          end
        end
        RSpec.describe Flags do
          it "includes a literal, a true literal, and an array extra" do
            expect(Flags.ok?(1)).to include(1, true)
          end
        end
      SPEC
      include_literal_true_array_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_true_array, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_literal_true_array_row["status"]
      assert_equal "missing_example", include_literal_true_array_row["status"]
      assert_equal false, include_literal_true_array_row["normative_approved"]

      spec_include_literal_true_not = File.join(dir, "not_include_literal_true_spec.rb")
      File.write(spec_include_literal_true_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            []
          end
        end
        RSpec.describe Flags do
          it "rejects a literal and a true literal" do
            expect(Flags.ok?(1)).not_to include(1, true)
          end
        end
      SPEC
      include_literal_true_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_true_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_literal_true_not_row["status"]
      assert_equal "missing_example", include_literal_true_not_row["status"]
      assert_equal false, include_literal_true_not_row["normative_approved"]

      spec_include_literal_truthy_unspecified = File.join(dir, "include_literal_truthy_unspecified_spec.rb")
      File.write(spec_include_literal_truthy_unspecified, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1]
          end
        end
        RSpec.describe Flags do
          it "includes a literal and a truthy matcher" do
            expect(Flags.ok?(1)).to include(1, be_truthy)
          end
        end
      SPEC
      include_literal_truthy_unspecified_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_literal_truthy_unspecified, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_literal_truthy_unspecified_row["status"]
      assert_equal "missing_example", include_literal_truthy_unspecified_row["status"]
      assert_equal false, include_literal_truthy_unspecified_row["normative_approved"]

      spec_mixed_zero_nil_lit = File.join(dir, "contain_exactly_mixed_zero_nil_literal_spec.rb")
      File.write(spec_mixed_zero_nil_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0, nil]
          end
        end
        RSpec.describe Flags do
          it "asserts a zero literal and a nil matcher" do
            expect(Flags.ok?(1)).to contain_exactly(0, be_nil)
          end
        end
      SPEC
      mixed_zero_nil_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_zero_nil_lit, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_zero_nil_lit_row["status"]
      assert_equal "contain_literal_nil", mixed_zero_nil_lit_row["domain"]
      assert_equal [0], mixed_zero_nil_lit_row["training_examples"].map { |row| row["literal"] }
      assert_equal false, mixed_zero_nil_lit_row["normative_approved"]

      spec_mixed_neg_nil_lit = File.join(dir, "contain_exactly_mixed_negative_nil_literal_spec.rb")
      File.write(spec_mixed_neg_nil_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1, nil]
          end
        end
        RSpec.describe Flags do
          it "asserts a negative literal and a nil matcher" do
            expect(Flags.ok?(1)).to contain_exactly(-1, be_nil)
          end
        end
      SPEC
      mixed_neg_nil_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_neg_nil_lit, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_neg_nil_lit_row["status"]
      assert_equal "contain_literal_nil", mixed_neg_nil_lit_row["domain"]
      assert_equal [-1], mixed_neg_nil_lit_row["training_examples"].map { |row| row["literal"] }
      assert_equal false, mixed_neg_nil_lit_row["normative_approved"]

      spec_mixed_falsey_lit = File.join(dir, "contain_exactly_mixed_falsey_literal_spec.rb")
      File.write(spec_mixed_falsey_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, false]
          end
        end
        RSpec.describe Flags do
          it "asserts a literal and a falsey matcher" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_falsey)
          end
        end
      SPEC
      assert_equal true, [1, false].include?(1) && [1, false].any? { |item| item == false || item.nil? }
      mixed_falsey_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_falsey_lit, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_falsey_lit_row["status"]
      refute_equal "missing_example", mixed_falsey_lit_row["status"]
      assert_equal "contain_literal_falsey", mixed_falsey_lit_row["domain"]
      refute_equal "contain_literal_nil", mixed_falsey_lit_row["domain"]
      refute_equal "falsey", mixed_falsey_lit_row["domain"]
      refute_equal "collection", mixed_falsey_lit_row["domain"]
      assert_equal ["contain_literal_falsey"], mixed_falsey_lit_row["training_examples"].map { |row| row["parity"] }
      assert_equal [1], mixed_falsey_lit_row["training_examples"].map { |row| row["literal"] }
      assert_equal [[1, false]], mixed_falsey_lit_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, mixed_falsey_lit_row["normative_approved"]
      refute_equal [1, false], mixed_falsey_lit_row.dig("training_examples", 0, "output")

      spec_mixed_falsey_nil = File.join(dir, "contain_exactly_mixed_falsey_nil_spec.rb")
      File.write(spec_mixed_falsey_nil, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, nil]
          end
        end
        RSpec.describe Flags do
          it "asserts a literal and a nil falsey member" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_falsey)
          end
        end
      SPEC
      mixed_falsey_nil_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_falsey_nil, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_falsey_nil_row["status"]
      assert_equal "contain_literal_falsey", mixed_falsey_nil_row["domain"]
      assert_equal [[1, nil]], mixed_falsey_nil_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, mixed_falsey_nil_row["normative_approved"]

      spec_mixed_falsey_reversed = File.join(dir, "contain_exactly_mixed_falsey_reversed_spec.rb")
      File.write(spec_mixed_falsey_reversed, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts a falsey member and a literal in reverse" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_falsey)
          end
        end
      SPEC
      mixed_falsey_reversed_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_falsey_reversed, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_falsey_reversed_row["status"]
      assert_equal "contain_literal_falsey", mixed_falsey_reversed_row["domain"]
      assert_equal [[false, 1]], mixed_falsey_reversed_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, mixed_falsey_reversed_row["normative_approved"]

      spec_mixed_falsey_float = File.join(dir, "contain_exactly_mixed_falsey_float_spec.rb")
      File.write(spec_mixed_falsey_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1.0, false]
          end
        end
        RSpec.describe Flags do
          it "asserts a literal and a falsey matcher with a float member" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_falsey)
          end
        end
      SPEC
      mixed_falsey_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_falsey_float, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", mixed_falsey_float_row["status"]
      assert_equal "missing_example", mixed_falsey_float_row["status"]
      assert_equal false, mixed_falsey_float_row["normative_approved"]

      spec_mixed_falsey_not = File.join(dir, "not_contain_exactly_mixed_falsey_literal_spec.rb")
      File.write(spec_mixed_falsey_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 0]
          end
        end
        RSpec.describe Flags do
          it "rejects a literal and a falsey matcher" do
            expect(Flags.ok?(1)).not_to contain_exactly(1, be_falsey)
          end
        end
      SPEC
      mixed_falsey_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_falsey_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", mixed_falsey_not_row["status"]
      assert_equal "missing_example", mixed_falsey_not_row["status"]
      assert_equal false, mixed_falsey_not_row["normative_approved"]

      spec_mixed_falsey_bool = File.join(dir, "contain_exactly_boolean_falsey_literal_spec.rb")
      File.write(spec_mixed_falsey_bool, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, nil]
          end
        end
        RSpec.describe Flags do
          it "asserts a false literal and a falsey matcher" do
            expect(Flags.ok?(1)).to contain_exactly(false, be_falsey)
          end
        end
      SPEC
      mixed_falsey_bool_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_falsey_bool, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_falsey_bool_row["status"]
      refute_equal "missing_example", mixed_falsey_bool_row["status"]
      assert_equal "contain_false_falsey", mixed_falsey_bool_row["domain"]
      refute_equal "contain_literal_falsey", mixed_falsey_bool_row["domain"]
      refute_equal "collection", mixed_falsey_bool_row["domain"]
      refute_equal "falsey", mixed_falsey_bool_row["domain"]
      assert_equal ["contain_false_falsey"], mixed_falsey_bool_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[false, nil]], mixed_falsey_bool_row["training_examples"].map { |row| row["observed"] }
      assert_equal 3, mixed_falsey_bool_row.fetch("candidates").size
      recovered_outputs = mixed_falsey_bool_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_outputs, [false, nil]
      assert_includes recovered_outputs, [false, false]
      assert_includes recovered_outputs, [nil, false]
      refute_includes recovered_outputs, [nil, nil]
      assert_equal false, mixed_falsey_bool_row["normative_approved"]
      refute_equal [false, nil], mixed_falsey_bool_row.dig("training_examples", 0, "output")

      spec_collection_false = File.join(dir, "contain_exactly_false_false_spec.rb")
      File.write(spec_collection_false, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, false]
          end
        end
        RSpec.describe Flags do
          it "asserts two false literals" do
            expect(Flags.ok?(1)).to contain_exactly(false, false)
          end
        end
      SPEC
      collection_false_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_collection_false, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", collection_false_row["status"]
      assert_equal "collection", collection_false_row["domain"]
      refute_equal "contain_false_falsey", collection_false_row["domain"]
      assert_equal false, collection_false_row["normative_approved"]

      spec_false_falsey_not = File.join(dir, "not_contain_exactly_false_falsey_spec.rb")
      File.write(spec_false_falsey_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, nil]
          end
        end
        RSpec.describe Flags do
          it "rejects a false literal and a falsey matcher" do
            expect(Flags.ok?(1)).not_to contain_exactly(false, be_falsey)
          end
        end
      SPEC
      false_falsey_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_false_falsey_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", false_falsey_not_row["status"]
      assert_equal "missing_example", false_falsey_not_row["status"]
      assert_equal false, false_falsey_not_row["normative_approved"]

      spec_false_nil = File.join(dir, "contain_exactly_false_nil_spec.rb")
      File.write(spec_false_nil, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, nil]
          end
        end
        RSpec.describe Flags do
          it "asserts a false literal and a nil matcher" do
            expect(Flags.ok?(1)).to contain_exactly(false, be_nil)
          end
        end
      SPEC
      false_nil_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_false_nil, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", false_nil_row["status"]
      refute_equal "missing_example", false_nil_row["status"]
      assert_equal "contain_false_nil", false_nil_row["domain"]
      refute_equal "contain_false_falsey", false_nil_row["domain"]
      refute_equal "contain_nil_falsey", false_nil_row["domain"]
      refute_equal "contain_nil_be_nil", false_nil_row["domain"]
      refute_equal "collection", false_nil_row["domain"]
      assert_equal ["contain_false_nil"], false_nil_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[false, nil]], false_nil_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, false_nil_row.fetch("candidates").size
      recovered_false_nil_outputs = false_nil_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_false_nil_outputs, [false, nil]
      assert_includes recovered_false_nil_outputs, [nil, false]
      refute_includes recovered_false_nil_outputs, [false, false]
      refute_includes recovered_false_nil_outputs, [nil, nil]
      assert_equal false, false_nil_row["normative_approved"]
      refute_equal [false, nil], false_nil_row.dig("training_examples", 0, "output")

      spec_false_nil_not = File.join(dir, "not_contain_exactly_false_nil_spec.rb")
      File.write(spec_false_nil_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, false]
          end
        end
        RSpec.describe Flags do
          it "rejects a false literal and a nil matcher" do
            expect(Flags.ok?(1)).not_to contain_exactly(false, be_nil)
          end
        end
      SPEC
      false_nil_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_false_nil_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", false_nil_not_row["status"]
      assert_equal "missing_example", false_nil_not_row["status"]
      assert_equal false, false_nil_not_row["normative_approved"]

      spec_true_nil = File.join(dir, "contain_exactly_true_nil_spec.rb")
      File.write(spec_true_nil, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [true, nil]
          end
        end
        RSpec.describe Flags do
          it "asserts a true literal and a nil matcher" do
            expect(Flags.ok?(1)).to contain_exactly(true, be_nil)
          end
        end
      SPEC
      true_nil_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_true_nil, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", true_nil_row["status"]
      refute_equal "missing_example", true_nil_row["status"]
      assert_equal "contain_true_nil", true_nil_row["domain"]
      refute_equal "contain_false_nil", true_nil_row["domain"]
      refute_equal "contain_literal_truthy", true_nil_row["domain"]
      refute_equal "collection", true_nil_row["domain"]
      assert_equal ["contain_true_nil"], true_nil_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[true, nil]], true_nil_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, true_nil_row.fetch("candidates").size
      recovered_true_nil_outputs = true_nil_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_true_nil_outputs, [true, nil]
      assert_includes recovered_true_nil_outputs, [nil, true]
      refute_includes recovered_true_nil_outputs, [true, true]
      refute_includes recovered_true_nil_outputs, [nil, nil]
      assert_equal false, true_nil_row["normative_approved"]
      refute_equal [true, nil], true_nil_row.dig("training_examples", 0, "output")

      spec_true_nil_not = File.join(dir, "not_contain_exactly_true_nil_spec.rb")
      File.write(spec_true_nil_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [true, true]
          end
        end
        RSpec.describe Flags do
          it "rejects a true literal and a nil matcher" do
            expect(Flags.ok?(1)).not_to contain_exactly(true, be_nil)
          end
        end
      SPEC
      true_nil_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_true_nil_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", true_nil_not_row["status"]
      assert_equal "missing_example", true_nil_not_row["status"]
      assert_equal false, true_nil_not_row["normative_approved"]

      spec_true_falsey = File.join(dir, "contain_exactly_true_falsey_spec.rb")
      File.write(spec_true_falsey, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [true, false]
          end
        end
        RSpec.describe Flags do
          it "asserts a true literal and a falsey matcher" do
            expect(Flags.ok?(1)).to contain_exactly(true, be_falsey)
          end
        end
      SPEC
      true_falsey_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_true_falsey, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", true_falsey_row["status"]
      refute_equal "missing_example", true_falsey_row["status"]
      assert_equal "contain_true_falsey", true_falsey_row["domain"]
      refute_equal "contain_true_nil", true_falsey_row["domain"]
      refute_equal "contain_false_falsey", true_falsey_row["domain"]
      refute_equal "collection", true_falsey_row["domain"]
      assert_equal ["contain_true_falsey"], true_falsey_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[true, false]], true_falsey_row["training_examples"].map { |row| row["observed"] }
      assert_equal 4, true_falsey_row.fetch("candidates").size
      recovered_true_falsey_outputs = true_falsey_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_true_falsey_outputs, [true, false]
      assert_includes recovered_true_falsey_outputs, [false, true]
      assert_includes recovered_true_falsey_outputs, [true, nil]
      assert_includes recovered_true_falsey_outputs, [nil, true]
      refute_includes recovered_true_falsey_outputs, [true, true]
      assert_equal false, true_falsey_row["normative_approved"]
      refute_equal [true, false], true_falsey_row.dig("training_examples", 0, "output")

      spec_true_falsey_not = File.join(dir, "not_contain_exactly_true_falsey_spec.rb")
      File.write(spec_true_falsey_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [true, true]
          end
        end
        RSpec.describe Flags do
          it "rejects a true literal and a falsey matcher" do
            expect(Flags.ok?(1)).not_to contain_exactly(true, be_falsey)
          end
        end
      SPEC
      true_falsey_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_true_falsey_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", true_falsey_not_row["status"]
      assert_equal "missing_example", true_falsey_not_row["status"]
      assert_equal false, true_falsey_not_row["normative_approved"]

      spec_true_truthy = File.join(dir, "contain_exactly_true_truthy_spec.rb")
      File.write(spec_true_truthy, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [true, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts a true literal and a truthy matcher" do
            expect(Flags.ok?(1)).to contain_exactly(true, be_truthy)
          end
        end
      SPEC
      true_truthy_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_true_truthy, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", true_truthy_row["status"]
      refute_equal "missing_example", true_truthy_row["status"]
      assert_equal "contain_true_truthy", true_truthy_row["domain"]
      refute_equal "contain_true_falsey", true_truthy_row["domain"]
      refute_equal "contain_literal_truthy", true_truthy_row["domain"]
      refute_equal "collection", true_truthy_row["domain"]
      assert_equal ["contain_true_truthy"], true_truthy_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[true, 1]], true_truthy_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, true_truthy_row.fetch("candidates").size
      recovered_true_truthy_outputs = true_truthy_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_true_truthy_outputs, [true, 1]
      assert_includes recovered_true_truthy_outputs, [1, true]
      refute_includes recovered_true_truthy_outputs, [true, false]
      assert_equal false, true_truthy_row["normative_approved"]
      refute_equal [true, 1], true_truthy_row.dig("training_examples", 0, "output")

      spec_true_truthy_string = File.join(dir, "contain_exactly_true_truthy_string_spec.rb")
      File.write(spec_true_truthy_string, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [true, ""]
          end
        end
        RSpec.describe Flags do
          it "asserts a true literal and a truthy string member" do
            expect(Flags.ok?(1)).to contain_exactly(true, be_truthy)
          end
        end
      SPEC
      true_truthy_string_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_true_truthy_string, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", true_truthy_string_row["status"]
      assert_equal "contain_true_truthy", true_truthy_string_row["domain"]
      assert_equal [[true, ""]], true_truthy_string_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, true_truthy_string_row["normative_approved"]

      spec_true_truthy_float = File.join(dir, "contain_exactly_true_truthy_float_spec.rb")
      File.write(spec_true_truthy_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [true, 1.0]
          end
        end
        RSpec.describe Flags do
          it "asserts a true literal and a truthy matcher with a float member" do
            expect(Flags.ok?(1)).to contain_exactly(true, be_truthy)
          end
        end
      SPEC
      true_truthy_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_true_truthy_float, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", true_truthy_float_row["status"]
      assert_equal "missing_example", true_truthy_float_row["status"]
      assert_equal false, true_truthy_float_row["normative_approved"]

      spec_true_truthy_array = File.join(dir, "contain_exactly_true_truthy_array_spec.rb")
      File.write(spec_true_truthy_array, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [true, []]
          end
        end
        RSpec.describe Flags do
          it "asserts a true literal and a truthy array member" do
            expect(Flags.ok?(1)).to contain_exactly(true, be_truthy)
          end
        end
      SPEC
      true_truthy_array_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_true_truthy_array, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", true_truthy_array_row["status"]
      assert_equal "missing_example", true_truthy_array_row["status"]
      assert_equal false, true_truthy_array_row["normative_approved"]

      spec_true_truthy_not = File.join(dir, "not_contain_exactly_true_truthy_spec.rb")
      File.write(spec_true_truthy_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [true, false]
          end
        end
        RSpec.describe Flags do
          it "rejects a true literal and a truthy matcher" do
            expect(Flags.ok?(1)).not_to contain_exactly(true, be_truthy)
          end
        end
      SPEC
      true_truthy_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_true_truthy_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", true_truthy_not_row["status"]
      assert_equal "missing_example", true_truthy_not_row["status"]
      assert_equal false, true_truthy_not_row["normative_approved"]

      spec_include_true_truthy = File.join(dir, "include_true_truthy_unspecified_spec.rb")
      File.write(spec_include_true_truthy, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [true]
          end
        end
        RSpec.describe Flags do
          it "includes a true literal and a truthy matcher" do
            expect(Flags.ok?(1)).to include(true, be_truthy)
          end
        end
      SPEC
      include_true_truthy_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_true_truthy, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_true_truthy_row["status"]
      assert_equal "missing_example", include_true_truthy_row["status"]
      refute_equal "contain_true_truthy", include_true_truthy_row["domain"]
      assert_equal false, include_true_truthy_row["normative_approved"]

      spec_nil_truthy = File.join(dir, "contain_exactly_nil_truthy_spec.rb")
      File.write(spec_nil_truthy, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts a nil literal and a truthy matcher" do
            expect(Flags.ok?(1)).to contain_exactly(nil, be_truthy)
          end
        end
      SPEC
      nil_truthy_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_nil_truthy, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", nil_truthy_row["status"]
      refute_equal "missing_example", nil_truthy_row["status"]
      assert_equal "contain_nil_truthy", nil_truthy_row["domain"]
      refute_equal "contain_true_truthy", nil_truthy_row["domain"]
      refute_equal "contain_literal_truthy", nil_truthy_row["domain"]
      refute_equal "contain_nil_be_nil", nil_truthy_row["domain"]
      refute_equal "collection", nil_truthy_row["domain"]
      assert_equal ["contain_nil_truthy"], nil_truthy_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[nil, 1]], nil_truthy_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, nil_truthy_row.fetch("candidates").size
      recovered_nil_truthy_outputs = nil_truthy_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_nil_truthy_outputs, [nil, 1]
      assert_includes recovered_nil_truthy_outputs, [1, nil]
      refute_includes recovered_nil_truthy_outputs, [nil, nil]
      assert_equal false, nil_truthy_row["normative_approved"]
      refute_equal [nil, 1], nil_truthy_row.dig("training_examples", 0, "output")

      spec_nil_truthy_float = File.join(dir, "contain_exactly_nil_truthy_float_spec.rb")
      File.write(spec_nil_truthy_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, 1.0]
          end
        end
        RSpec.describe Flags do
          it "asserts a nil literal and a truthy matcher with a float member" do
            expect(Flags.ok?(1)).to contain_exactly(nil, be_truthy)
          end
        end
      SPEC
      nil_truthy_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_nil_truthy_float, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", nil_truthy_float_row["status"]
      assert_equal "missing_example", nil_truthy_float_row["status"]
      assert_equal false, nil_truthy_float_row["normative_approved"]

      spec_nil_truthy_array = File.join(dir, "contain_exactly_nil_truthy_array_spec.rb")
      File.write(spec_nil_truthy_array, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, []]
          end
        end
        RSpec.describe Flags do
          it "asserts a nil literal and a truthy array member" do
            expect(Flags.ok?(1)).to contain_exactly(nil, be_truthy)
          end
        end
      SPEC
      nil_truthy_array_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_nil_truthy_array, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", nil_truthy_array_row["status"]
      assert_equal "missing_example", nil_truthy_array_row["status"]
      assert_equal false, nil_truthy_array_row["normative_approved"]

      spec_nil_truthy_not = File.join(dir, "not_contain_exactly_nil_truthy_spec.rb")
      File.write(spec_nil_truthy_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, false]
          end
        end
        RSpec.describe Flags do
          it "rejects a nil literal and a truthy matcher" do
            expect(Flags.ok?(1)).not_to contain_exactly(nil, be_truthy)
          end
        end
      SPEC
      nil_truthy_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_nil_truthy_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", nil_truthy_not_row["status"]
      assert_equal "missing_example", nil_truthy_not_row["status"]
      assert_equal false, nil_truthy_not_row["normative_approved"]

      spec_false_truthy = File.join(dir, "contain_exactly_false_truthy_spec.rb")
      File.write(spec_false_truthy, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts a false literal and a truthy matcher" do
            expect(Flags.ok?(1)).to contain_exactly(false, be_truthy)
          end
        end
      SPEC
      false_truthy_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_false_truthy, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", false_truthy_row["status"]
      refute_equal "missing_example", false_truthy_row["status"]
      assert_equal "contain_false_truthy", false_truthy_row["domain"]
      refute_equal "contain_nil_truthy", false_truthy_row["domain"]
      refute_equal "contain_true_truthy", false_truthy_row["domain"]
      refute_equal "contain_literal_truthy", false_truthy_row["domain"]
      refute_equal "contain_false_falsey", false_truthy_row["domain"]
      refute_equal "collection", false_truthy_row["domain"]
      assert_equal ["contain_false_truthy"], false_truthy_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[false, 1]], false_truthy_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, false_truthy_row.fetch("candidates").size
      recovered_false_truthy_outputs = false_truthy_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_false_truthy_outputs, [false, 1]
      assert_includes recovered_false_truthy_outputs, [1, false]
      refute_includes recovered_false_truthy_outputs, [false, false]
      assert_equal false, false_truthy_row["normative_approved"]
      refute_equal [false, 1], false_truthy_row.dig("training_examples", 0, "output")

      spec_false_truthy_float = File.join(dir, "contain_exactly_false_truthy_float_spec.rb")
      File.write(spec_false_truthy_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, 1.0]
          end
        end
        RSpec.describe Flags do
          it "asserts a false literal and a truthy matcher with a float member" do
            expect(Flags.ok?(1)).to contain_exactly(false, be_truthy)
          end
        end
      SPEC
      false_truthy_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_false_truthy_float, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", false_truthy_float_row["status"]
      assert_equal "missing_example", false_truthy_float_row["status"]
      assert_equal false, false_truthy_float_row["normative_approved"]

      spec_false_truthy_array = File.join(dir, "contain_exactly_false_truthy_array_spec.rb")
      File.write(spec_false_truthy_array, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, []]
          end
        end
        RSpec.describe Flags do
          it "asserts a false literal and a truthy array member" do
            expect(Flags.ok?(1)).to contain_exactly(false, be_truthy)
          end
        end
      SPEC
      false_truthy_array_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_false_truthy_array, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", false_truthy_array_row["status"]
      assert_equal "missing_example", false_truthy_array_row["status"]
      assert_equal false, false_truthy_array_row["normative_approved"]

      spec_false_truthy_not = File.join(dir, "not_contain_exactly_false_truthy_spec.rb")
      File.write(spec_false_truthy_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, false]
          end
        end
        RSpec.describe Flags do
          it "rejects a false literal and a truthy matcher" do
            expect(Flags.ok?(1)).not_to contain_exactly(false, be_truthy)
          end
        end
      SPEC
      false_truthy_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_false_truthy_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", false_truthy_not_row["status"]
      assert_equal "missing_example", false_truthy_not_row["status"]
      assert_equal false, false_truthy_not_row["normative_approved"]

      spec_include_nil_truthy = File.join(dir, "include_nil_truthy_spec.rb")
      File.write(spec_include_nil_truthy, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, 1]
          end
        end
        RSpec.describe Flags do
          it "includes a nil literal and a truthy matcher" do
            expect(Flags.ok?(1)).to include(nil, be_truthy)
          end
        end
      SPEC
      include_nil_truthy_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_nil_truthy, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_nil_truthy_row["status"]
      refute_equal "missing_example", include_nil_truthy_row["status"]
      assert_equal "include_nil_truthy", include_nil_truthy_row["domain"]
      refute_equal "contain_nil_truthy", include_nil_truthy_row["domain"]
      refute_equal "contain_true_truthy", include_nil_truthy_row["domain"]
      refute_equal "collection", include_nil_truthy_row["domain"]
      assert_equal ["include_nil_truthy"], include_nil_truthy_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[nil, 1]], include_nil_truthy_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_nil_truthy_row.fetch("candidates").size
      recovered_include_nil_truthy_outputs = include_nil_truthy_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_include_nil_truthy_outputs, [nil, 1]
      assert_includes recovered_include_nil_truthy_outputs, [nil, 0]
      refute_includes recovered_include_nil_truthy_outputs, [nil, nil]
      assert_equal false, include_nil_truthy_row["normative_approved"]
      refute_equal [nil, 1], include_nil_truthy_row.dig("training_examples", 0, "output")

      spec_include_nil_truthy_rev = File.join(dir, "include_be_truthy_nil_spec.rb")
      File.write(spec_include_nil_truthy_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, nil, 0]
          end
        end
        RSpec.describe Flags do
          it "includes a truthy matcher and a nil literal with extras" do
            expect(Flags.ok?(1)).to include(be_truthy, nil)
          end
        end
      SPEC
      include_nil_truthy_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_nil_truthy_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_nil_truthy_rev_row["status"]
      assert_equal "include_nil_truthy", include_nil_truthy_rev_row["domain"]
      assert_equal [[1, nil, 0]], include_nil_truthy_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_nil_truthy_rev_row.fetch("candidates").size
      assert_equal false, include_nil_truthy_rev_row["normative_approved"]

      spec_include_nil_truthy_not = File.join(dir, "not_include_nil_truthy_spec.rb")
      File.write(spec_include_nil_truthy_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            []
          end
        end
        RSpec.describe Flags do
          it "rejects a nil literal and a truthy matcher" do
            expect(Flags.ok?(1)).not_to include(nil, be_truthy)
          end
        end
      SPEC
      include_nil_truthy_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_nil_truthy_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_nil_truthy_not_row["status"]
      assert_equal "missing_example", include_nil_truthy_not_row["status"]
      assert_equal false, include_nil_truthy_not_row["normative_approved"]

      spec_include_false_truthy = File.join(dir, "include_false_truthy_spec.rb")
      File.write(spec_include_false_truthy, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, 1]
          end
        end
        RSpec.describe Flags do
          it "includes a false literal and a truthy matcher" do
            expect(Flags.ok?(1)).to include(false, be_truthy)
          end
        end
      SPEC
      include_false_truthy_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_false_truthy, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_false_truthy_row["status"]
      refute_equal "missing_example", include_false_truthy_row["status"]
      assert_equal "include_false_truthy", include_false_truthy_row["domain"]
      refute_equal "contain_false_truthy", include_false_truthy_row["domain"]
      refute_equal "include_nil_truthy", include_false_truthy_row["domain"]
      refute_equal "collection", include_false_truthy_row["domain"]
      assert_equal ["include_false_truthy"], include_false_truthy_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[false, 1]], include_false_truthy_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_false_truthy_row.fetch("candidates").size
      recovered_include_false_truthy_outputs = include_false_truthy_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_include_false_truthy_outputs, [false, 1]
      assert_includes recovered_include_false_truthy_outputs, [false, 0]
      refute_includes recovered_include_false_truthy_outputs, [false, false]
      assert_equal false, include_false_truthy_row["normative_approved"]
      refute_equal [false, 1], include_false_truthy_row.dig("training_examples", 0, "output")

      spec_include_false_truthy_rev = File.join(dir, "include_be_truthy_false_spec.rb")
      File.write(spec_include_false_truthy_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, false, 0]
          end
        end
        RSpec.describe Flags do
          it "includes a truthy matcher and a false literal with extras" do
            expect(Flags.ok?(1)).to include(be_truthy, false)
          end
        end
      SPEC
      include_false_truthy_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_false_truthy_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_false_truthy_rev_row["status"]
      assert_equal "include_false_truthy", include_false_truthy_rev_row["domain"]
      assert_equal [[1, false, 0]], include_false_truthy_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_false_truthy_rev_row.fetch("candidates").size
      assert_equal false, include_false_truthy_rev_row["normative_approved"]

      spec_include_false_truthy_not = File.join(dir, "not_include_false_truthy_spec.rb")
      File.write(spec_include_false_truthy_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            []
          end
        end
        RSpec.describe Flags do
          it "rejects a false literal and a truthy matcher" do
            expect(Flags.ok?(1)).not_to include(false, be_truthy)
          end
        end
      SPEC
      include_false_truthy_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_false_truthy_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_false_truthy_not_row["status"]
      assert_equal "missing_example", include_false_truthy_not_row["status"]
      assert_equal false, include_false_truthy_not_row["normative_approved"]

      spec_truthy_falsey = File.join(dir, "contain_exactly_truthy_falsey_spec.rb")
      File.write(spec_truthy_falsey, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, false]
          end
        end
        RSpec.describe Flags do
          it "asserts a truthy matcher and a falsey matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_truthy, be_falsey)
          end
        end
      SPEC
      truthy_falsey_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_truthy_falsey, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", truthy_falsey_row["status"]
      refute_equal "missing_example", truthy_falsey_row["status"]
      assert_equal "contain_truthy_falsey", truthy_falsey_row["domain"]
      refute_equal "contain_false_truthy", truthy_falsey_row["domain"]
      refute_equal "contain_falsey_falsey", truthy_falsey_row["domain"]
      refute_equal "contain_literal_truthy", truthy_falsey_row["domain"]
      refute_equal "collection", truthy_falsey_row["domain"]
      assert_equal ["contain_truthy_falsey"], truthy_falsey_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, false]], truthy_falsey_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, truthy_falsey_row.fetch("candidates").size
      recovered_truthy_falsey_outputs = truthy_falsey_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_truthy_falsey_outputs, [1, false]
      assert_includes recovered_truthy_falsey_outputs, [false, 1]
      refute_includes recovered_truthy_falsey_outputs, [1, 0]
      assert_equal false, truthy_falsey_row["normative_approved"]
      refute_equal [1, false], truthy_falsey_row.dig("training_examples", 0, "output")

      spec_truthy_falsey_float = File.join(dir, "contain_exactly_truthy_falsey_float_spec.rb")
      File.write(spec_truthy_falsey_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1.0, false]
          end
        end
        RSpec.describe Flags do
          it "asserts a truthy float member and a falsey matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_truthy, be_falsey)
          end
        end
      SPEC
      truthy_falsey_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_truthy_falsey_float, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", truthy_falsey_float_row["status"]
      assert_equal "missing_example", truthy_falsey_float_row["status"]
      assert_equal false, truthy_falsey_float_row["normative_approved"]

      spec_truthy_falsey_array = File.join(dir, "contain_exactly_truthy_falsey_array_spec.rb")
      File.write(spec_truthy_falsey_array, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [[], false]
          end
        end
        RSpec.describe Flags do
          it "asserts a truthy array member and a falsey matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_truthy, be_falsey)
          end
        end
      SPEC
      truthy_falsey_array_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_truthy_falsey_array, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", truthy_falsey_array_row["status"]
      assert_equal "missing_example", truthy_falsey_array_row["status"]
      assert_equal false, truthy_falsey_array_row["normative_approved"]

      spec_truthy_falsey_not = File.join(dir, "not_contain_exactly_truthy_falsey_spec.rb")
      File.write(spec_truthy_falsey_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 0]
          end
        end
        RSpec.describe Flags do
          it "rejects a truthy matcher and a falsey matcher" do
            expect(Flags.ok?(1)).not_to contain_exactly(be_truthy, be_falsey)
          end
        end
      SPEC
      truthy_falsey_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_truthy_falsey_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", truthy_falsey_not_row["status"]
      assert_equal "missing_example", truthy_falsey_not_row["status"]
      assert_equal false, truthy_falsey_not_row["normative_approved"]

      spec_include_truthy_falsey = File.join(dir, "include_truthy_falsey_spec.rb")
      File.write(spec_include_truthy_falsey, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, false]
          end
        end
        RSpec.describe Flags do
          it "includes a truthy matcher and a falsey matcher" do
            expect(Flags.ok?(1)).to include(be_truthy, be_falsey)
          end
        end
      SPEC
      include_truthy_falsey_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_truthy_falsey, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_truthy_falsey_row["status"]
      refute_equal "missing_example", include_truthy_falsey_row["status"]
      assert_equal "include_truthy_falsey", include_truthy_falsey_row["domain"]
      refute_equal "contain_truthy_falsey", include_truthy_falsey_row["domain"]
      refute_equal "include_false_truthy", include_truthy_falsey_row["domain"]
      refute_equal "collection", include_truthy_falsey_row["domain"]
      assert_equal ["include_truthy_falsey"], include_truthy_falsey_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, false]], include_truthy_falsey_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_truthy_falsey_row.fetch("candidates").size
      recovered_include_truthy_falsey_outputs = include_truthy_falsey_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_include_truthy_falsey_outputs, [1, false]
      assert_includes recovered_include_truthy_falsey_outputs, [false, 1]
      refute_includes recovered_include_truthy_falsey_outputs, [1, 0]
      assert_equal false, include_truthy_falsey_row["normative_approved"]
      refute_equal [1, false], include_truthy_falsey_row.dig("training_examples", 0, "output")

      spec_include_truthy_falsey_rev = File.join(dir, "include_be_falsey_truthy_spec.rb")
      File.write(spec_include_truthy_falsey_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, false, 0]
          end
        end
        RSpec.describe Flags do
          it "includes a falsey matcher and a truthy matcher with extras" do
            expect(Flags.ok?(1)).to include(be_falsey, be_truthy)
          end
        end
      SPEC
      include_truthy_falsey_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_truthy_falsey_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_truthy_falsey_rev_row["status"]
      assert_equal "include_truthy_falsey", include_truthy_falsey_rev_row["domain"]
      assert_equal [[1, false, 0]], include_truthy_falsey_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_truthy_falsey_rev_row.fetch("candidates").size
      assert_equal false, include_truthy_falsey_rev_row["normative_approved"]

      spec_include_truthy_falsey_float = File.join(dir, "include_truthy_falsey_float_spec.rb")
      File.write(spec_include_truthy_falsey_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1.0, false]
          end
        end
        RSpec.describe Flags do
          it "includes a truthy float member and a falsey matcher" do
            expect(Flags.ok?(1)).to include(be_truthy, be_falsey)
          end
        end
      SPEC
      include_truthy_falsey_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_truthy_falsey_float, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_truthy_falsey_float_row["status"]
      assert_equal "missing_example", include_truthy_falsey_float_row["status"]
      assert_equal false, include_truthy_falsey_float_row["normative_approved"]

      spec_include_truthy_falsey_array = File.join(dir, "include_truthy_falsey_array_spec.rb")
      File.write(spec_include_truthy_falsey_array, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [[], false]
          end
        end
        RSpec.describe Flags do
          it "includes a truthy array member and a falsey matcher" do
            expect(Flags.ok?(1)).to include(be_truthy, be_falsey)
          end
        end
      SPEC
      include_truthy_falsey_array_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_truthy_falsey_array, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_truthy_falsey_array_row["status"]
      assert_equal "missing_example", include_truthy_falsey_array_row["status"]
      assert_equal false, include_truthy_falsey_array_row["normative_approved"]

      spec_include_truthy_falsey_not = File.join(dir, "not_include_truthy_falsey_spec.rb")
      File.write(spec_include_truthy_falsey_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            []
          end
        end
        RSpec.describe Flags do
          it "rejects a truthy matcher and a falsey matcher" do
            expect(Flags.ok?(1)).not_to include(be_truthy, be_falsey)
          end
        end
      SPEC
      include_truthy_falsey_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_truthy_falsey_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_truthy_falsey_not_row["status"]
      assert_equal "missing_example", include_truthy_falsey_not_row["status"]
      assert_equal false, include_truthy_falsey_not_row["normative_approved"]

      spec_truthy_truthy = File.join(dir, "contain_exactly_truthy_truthy_spec.rb")
      File.write(spec_truthy_truthy, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 0]
          end
        end
        RSpec.describe Flags do
          it "asserts two truthy matchers" do
            expect(Flags.ok?(1)).to contain_exactly(be_truthy, be_truthy)
          end
        end
      SPEC
      truthy_truthy_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_truthy_truthy, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", truthy_truthy_row["status"]
      refute_equal "missing_example", truthy_truthy_row["status"]
      assert_equal "contain_truthy_truthy", truthy_truthy_row["domain"]
      refute_equal "contain_truthy_falsey", truthy_truthy_row["domain"]
      refute_equal "contain_literal_truthy", truthy_truthy_row["domain"]
      refute_equal "collection", truthy_truthy_row["domain"]
      assert_equal ["contain_truthy_truthy"], truthy_truthy_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, 0]], truthy_truthy_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, truthy_truthy_row.fetch("candidates").size
      recovered_truthy_truthy_outputs = truthy_truthy_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_truthy_truthy_outputs, [1, 0]
      assert_includes recovered_truthy_truthy_outputs, [0, 1]
      refute_includes recovered_truthy_truthy_outputs, [1, false]
      assert_equal false, truthy_truthy_row["normative_approved"]
      refute_equal [1, 0], truthy_truthy_row.dig("training_examples", 0, "output")

      spec_truthy_truthy_float = File.join(dir, "contain_exactly_truthy_truthy_float_spec.rb")
      File.write(spec_truthy_truthy_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1.0, 0]
          end
        end
        RSpec.describe Flags do
          it "asserts a truthy float member and a truthy matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_truthy, be_truthy)
          end
        end
      SPEC
      truthy_truthy_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_truthy_truthy_float, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", truthy_truthy_float_row["status"]
      assert_equal "missing_example", truthy_truthy_float_row["status"]
      assert_equal false, truthy_truthy_float_row["normative_approved"]

      spec_truthy_truthy_array = File.join(dir, "contain_exactly_truthy_truthy_array_spec.rb")
      File.write(spec_truthy_truthy_array, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [[], {}]
          end
        end
        RSpec.describe Flags do
          it "asserts two truthy collection members" do
            expect(Flags.ok?(1)).to contain_exactly(be_truthy, be_truthy)
          end
        end
      SPEC
      truthy_truthy_array_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_truthy_truthy_array, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", truthy_truthy_array_row["status"]
      assert_equal "missing_example", truthy_truthy_array_row["status"]
      assert_equal false, truthy_truthy_array_row["normative_approved"]

      spec_truthy_truthy_not = File.join(dir, "not_contain_exactly_truthy_truthy_spec.rb")
      File.write(spec_truthy_truthy_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, false]
          end
        end
        RSpec.describe Flags do
          it "rejects two truthy matchers" do
            expect(Flags.ok?(1)).not_to contain_exactly(be_truthy, be_truthy)
          end
        end
      SPEC
      truthy_truthy_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_truthy_truthy_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", truthy_truthy_not_row["status"]
      assert_equal "missing_example", truthy_truthy_not_row["status"]
      assert_equal false, truthy_truthy_not_row["normative_approved"]

      spec_include_truthy_truthy = File.join(dir, "include_truthy_truthy_unspecified_spec.rb")
      File.write(spec_include_truthy_truthy, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1]
          end
        end
        RSpec.describe Flags do
          it "includes two truthy matchers" do
            expect(Flags.ok?(1)).to include(be_truthy, be_truthy)
          end
        end
      SPEC
      include_truthy_truthy_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_truthy_truthy, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_truthy_truthy_row["status"]
      assert_equal "missing_example", include_truthy_truthy_row["status"]
      refute_equal "contain_truthy_truthy", include_truthy_truthy_row["domain"]
      assert_equal false, include_truthy_truthy_row["normative_approved"]

      spec_be_nil_truthy = File.join(dir, "contain_exactly_be_nil_truthy_spec.rb")
      File.write(spec_be_nil_truthy, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, nil]
          end
        end
        RSpec.describe Flags do
          it "asserts a truthy matcher and a nil matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_truthy, be_nil)
          end
        end
      SPEC
      be_nil_truthy_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_be_nil_truthy, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", be_nil_truthy_row["status"]
      refute_equal "missing_example", be_nil_truthy_row["status"]
      assert_equal "contain_be_nil_truthy", be_nil_truthy_row["domain"]
      refute_equal "contain_nil_truthy", be_nil_truthy_row["domain"]
      refute_equal "contain_truthy_truthy", be_nil_truthy_row["domain"]
      refute_equal "collection", be_nil_truthy_row["domain"]
      assert_equal ["contain_be_nil_truthy"], be_nil_truthy_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, nil]], be_nil_truthy_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, be_nil_truthy_row.fetch("candidates").size
      recovered_be_nil_truthy_outputs = be_nil_truthy_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_be_nil_truthy_outputs, [1, nil]
      assert_includes recovered_be_nil_truthy_outputs, [nil, 1]
      refute_includes recovered_be_nil_truthy_outputs, [1, false]
      assert_equal false, be_nil_truthy_row["normative_approved"]
      refute_equal [1, nil], be_nil_truthy_row.dig("training_examples", 0, "output")

      spec_be_nil_truthy_rev = File.join(dir, "contain_exactly_be_nil_truthy_rev_spec.rb")
      File.write(spec_be_nil_truthy_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts a nil matcher and a truthy matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_nil, be_truthy)
          end
        end
      SPEC
      be_nil_truthy_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_be_nil_truthy_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", be_nil_truthy_rev_row["status"]
      assert_equal "contain_be_nil_truthy", be_nil_truthy_rev_row["domain"]
      assert_equal 2, be_nil_truthy_rev_row.fetch("candidates").size
      assert_equal false, be_nil_truthy_rev_row["normative_approved"]

      spec_be_nil_truthy_float = File.join(dir, "contain_exactly_be_nil_truthy_float_spec.rb")
      File.write(spec_be_nil_truthy_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1.0, nil]
          end
        end
        RSpec.describe Flags do
          it "asserts a truthy float member and a nil matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_truthy, be_nil)
          end
        end
      SPEC
      be_nil_truthy_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_be_nil_truthy_float, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", be_nil_truthy_float_row["status"]
      assert_equal "missing_example", be_nil_truthy_float_row["status"]
      assert_equal false, be_nil_truthy_float_row["normative_approved"]

      spec_be_nil_truthy_array = File.join(dir, "contain_exactly_be_nil_truthy_array_spec.rb")
      File.write(spec_be_nil_truthy_array, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [[], nil]
          end
        end
        RSpec.describe Flags do
          it "asserts a truthy collection member and a nil matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_truthy, be_nil)
          end
        end
      SPEC
      be_nil_truthy_array_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_be_nil_truthy_array, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", be_nil_truthy_array_row["status"]
      assert_equal "missing_example", be_nil_truthy_array_row["status"]
      assert_equal false, be_nil_truthy_array_row["normative_approved"]

      spec_be_nil_truthy_not = File.join(dir, "not_contain_exactly_be_nil_truthy_spec.rb")
      File.write(spec_be_nil_truthy_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, false]
          end
        end
        RSpec.describe Flags do
          it "rejects a truthy matcher and a nil matcher" do
            expect(Flags.ok?(1)).not_to contain_exactly(be_truthy, be_nil)
          end
        end
      SPEC
      be_nil_truthy_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_be_nil_truthy_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", be_nil_truthy_not_row["status"]
      assert_equal "missing_example", be_nil_truthy_not_row["status"]
      assert_equal false, be_nil_truthy_not_row["normative_approved"]

      spec_include_be_nil_truthy = File.join(dir, "include_be_nil_truthy_spec.rb")
      File.write(spec_include_be_nil_truthy, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, nil]
          end
        end
        RSpec.describe Flags do
          it "includes a truthy matcher and a nil matcher" do
            expect(Flags.ok?(1)).to include(be_truthy, be_nil)
          end
        end
      SPEC
      include_be_nil_truthy_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_be_nil_truthy, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_be_nil_truthy_row["status"]
      refute_equal "missing_example", include_be_nil_truthy_row["status"]
      assert_equal "include_be_nil_truthy", include_be_nil_truthy_row["domain"]
      refute_equal "contain_be_nil_truthy", include_be_nil_truthy_row["domain"]
      refute_equal "include_nil_truthy", include_be_nil_truthy_row["domain"]
      refute_equal "collection", include_be_nil_truthy_row["domain"]
      assert_equal ["include_be_nil_truthy"], include_be_nil_truthy_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, nil]], include_be_nil_truthy_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_be_nil_truthy_row.fetch("candidates").size
      recovered_include_be_nil_truthy_outputs = include_be_nil_truthy_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_include_be_nil_truthy_outputs, [1, nil]
      assert_includes recovered_include_be_nil_truthy_outputs, [nil, 1]
      refute_includes recovered_include_be_nil_truthy_outputs, [1, false]
      assert_equal false, include_be_nil_truthy_row["normative_approved"]
      refute_equal [1, nil], include_be_nil_truthy_row.dig("training_examples", 0, "output")

      spec_include_be_nil_truthy_rev = File.join(dir, "include_be_nil_be_truthy_spec.rb")
      File.write(spec_include_be_nil_truthy_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, 1, 0]
          end
        end
        RSpec.describe Flags do
          it "includes a nil matcher and a truthy matcher with extras" do
            expect(Flags.ok?(1)).to include(be_nil, be_truthy)
          end
        end
      SPEC
      include_be_nil_truthy_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_be_nil_truthy_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_be_nil_truthy_rev_row["status"]
      assert_equal "include_be_nil_truthy", include_be_nil_truthy_rev_row["domain"]
      assert_equal [[nil, 1, 0]], include_be_nil_truthy_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_be_nil_truthy_rev_row.fetch("candidates").size
      assert_equal false, include_be_nil_truthy_rev_row["normative_approved"]

      spec_include_be_nil_truthy_float = File.join(dir, "include_be_nil_truthy_float_spec.rb")
      File.write(spec_include_be_nil_truthy_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1.0, nil]
          end
        end
        RSpec.describe Flags do
          it "includes a truthy float member and a nil matcher" do
            expect(Flags.ok?(1)).to include(be_truthy, be_nil)
          end
        end
      SPEC
      include_be_nil_truthy_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_be_nil_truthy_float, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_be_nil_truthy_float_row["status"]
      assert_equal "missing_example", include_be_nil_truthy_float_row["status"]
      assert_equal false, include_be_nil_truthy_float_row["normative_approved"]

      spec_include_be_nil_truthy_array = File.join(dir, "include_be_nil_truthy_array_spec.rb")
      File.write(spec_include_be_nil_truthy_array, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [[], nil]
          end
        end
        RSpec.describe Flags do
          it "includes a truthy array member and a nil matcher" do
            expect(Flags.ok?(1)).to include(be_truthy, be_nil)
          end
        end
      SPEC
      include_be_nil_truthy_array_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_be_nil_truthy_array, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_be_nil_truthy_array_row["status"]
      assert_equal "missing_example", include_be_nil_truthy_array_row["status"]
      assert_equal false, include_be_nil_truthy_array_row["normative_approved"]

      spec_include_be_nil_truthy_not = File.join(dir, "not_include_be_nil_truthy_spec.rb")
      File.write(spec_include_be_nil_truthy_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            []
          end
        end
        RSpec.describe Flags do
          it "rejects a truthy matcher and a nil matcher" do
            expect(Flags.ok?(1)).not_to include(be_truthy, be_nil)
          end
        end
      SPEC
      include_be_nil_truthy_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_be_nil_truthy_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_be_nil_truthy_not_row["status"]
      assert_equal "missing_example", include_be_nil_truthy_not_row["status"]
      assert_equal false, include_be_nil_truthy_not_row["normative_approved"]

      spec_include_true_nil = File.join(dir, "include_true_nil_spec.rb")
      File.write(spec_include_true_nil, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [true, nil]
          end
        end
        RSpec.describe Flags do
          it "includes a true literal and a nil matcher" do
            expect(Flags.ok?(1)).to include(true, be_nil)
          end
        end
      SPEC
      include_true_nil_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_true_nil, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_true_nil_row["status"]
      refute_equal "missing_example", include_true_nil_row["status"]
      assert_equal "include_true_nil", include_true_nil_row["domain"]
      refute_equal "contain_true_nil", include_true_nil_row["domain"]
      refute_equal "include_false_nil", include_true_nil_row["domain"]
      refute_equal "collection", include_true_nil_row["domain"]
      assert_equal ["true_nil"], include_true_nil_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[true, nil]], include_true_nil_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_true_nil_row.fetch("candidates").size
      recovered_include_true_nil_outputs = include_true_nil_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_include_true_nil_outputs, [true, nil]
      assert_includes recovered_include_true_nil_outputs, [nil, true]
      refute_includes recovered_include_true_nil_outputs, [true, true]
      assert_equal false, include_true_nil_row["normative_approved"]
      refute_equal [true, nil], include_true_nil_row.dig("training_examples", 0, "output")

      spec_include_true_nil_rev = File.join(dir, "include_be_nil_true_spec.rb")
      File.write(spec_include_true_nil_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, true, 0]
          end
        end
        RSpec.describe Flags do
          it "allows reversed matcher order and extra members" do
            expect(Flags.ok?(1)).to include(be_nil, true)
          end
        end
      SPEC
      include_true_nil_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_true_nil_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_true_nil_rev_row["status"]
      assert_equal "include_true_nil", include_true_nil_rev_row["domain"]
      assert_equal [[nil, true, 0]], include_true_nil_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_true_nil_rev_row.fetch("candidates").size
      assert_equal false, include_true_nil_rev_row["normative_approved"]

      spec_include_true_nil_not = File.join(dir, "not_include_true_nil_spec.rb")
      File.write(spec_include_true_nil_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 2]
          end
        end
        RSpec.describe Flags do
          it "rejects a true literal and a nil matcher" do
            expect(Flags.ok?(1)).not_to include(true, be_nil)
          end
        end
      SPEC
      include_true_nil_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_true_nil_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_true_nil_not_row["status"]
      assert_equal "missing_example", include_true_nil_not_row["status"]
      assert_equal false, include_true_nil_not_row["normative_approved"]

      spec_include_true_nil_literals = File.join(dir, "include_true_nil_literals_spec.rb")
      File.write(spec_include_true_nil_literals, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [true, nil]
          end
        end
        RSpec.describe Flags do
          it "includes the true and nil literals" do
            expect(Flags.ok?(1)).to include(true, nil)
          end
        end
      SPEC
      include_true_nil_literals_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_true_nil_literals, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_true_nil_literals_row["status"]
      refute_equal "missing_example", include_true_nil_literals_row["status"]
      assert_equal "include_true_nil_literals", include_true_nil_literals_row["domain"]
      refute_equal "include_true_nil", include_true_nil_literals_row["domain"]
      refute_equal "include", include_true_nil_literals_row["domain"]
      refute_equal "collection", include_true_nil_literals_row["domain"]
      assert_equal ["true_nil_literals"], include_true_nil_literals_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[true, nil]], include_true_nil_literals_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_true_nil_literals_row.fetch("candidates").size
      recovered_include_true_nil_literals_outputs = include_true_nil_literals_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_include_true_nil_literals_outputs, [true, nil]
      assert_includes recovered_include_true_nil_literals_outputs, [nil, true]
      assert_equal false, include_true_nil_literals_row["normative_approved"]
      refute_equal [true, nil], include_true_nil_literals_row.dig("training_examples", 0, "output")

      spec_include_true_nil_literals_not = File.join(dir, "not_include_true_nil_literals_spec.rb")
      File.write(spec_include_true_nil_literals_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 2]
          end
        end
        RSpec.describe Flags do
          it "rejects the true and nil literals" do
            expect(Flags.ok?(1)).not_to include(true, nil)
          end
        end
      SPEC
      include_true_nil_literals_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_true_nil_literals_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_true_nil_literals_not_row["status"]
      assert_equal "missing_example", include_true_nil_literals_not_row["status"]
      assert_equal false, include_true_nil_literals_not_row["normative_approved"]

      spec_include_true_false = File.join(dir, "include_true_false_spec.rb")
      File.write(spec_include_true_false, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [true, false]
          end
        end
        RSpec.describe Flags do
          it "includes the true and false literals" do
            expect(Flags.ok?(1)).to include(true, false)
          end
        end
      SPEC
      include_true_false_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_true_false, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_true_false_row["status"]
      refute_equal "missing_example", include_true_false_row["status"]
      assert_equal "include_true_false", include_true_false_row["domain"]
      refute_equal "include_true_nil_literals", include_true_false_row["domain"]
      refute_equal "include", include_true_false_row["domain"]
      refute_equal "collection", include_true_false_row["domain"]
      assert_equal ["true_false"], include_true_false_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[true, false]], include_true_false_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_true_false_row.fetch("candidates").size
      recovered_include_true_false_outputs = include_true_false_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_include_true_false_outputs, [true, false]
      assert_includes recovered_include_true_false_outputs, [false, true]
      assert_equal false, include_true_false_row["normative_approved"]
      refute_equal [true, false], include_true_false_row.dig("training_examples", 0, "output")

      spec_include_true_false_rev = File.join(dir, "include_false_true_spec.rb")
      File.write(spec_include_true_false_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, true, 0]
          end
        end
        RSpec.describe Flags do
          it "allows reversed literal order and extra members" do
            expect(Flags.ok?(1)).to include(false, true)
          end
        end
      SPEC
      include_true_false_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_true_false_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_true_false_rev_row["status"]
      assert_equal "include_true_false", include_true_false_rev_row["domain"]
      assert_equal [[false, true, 0]], include_true_false_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_true_false_rev_row.fetch("candidates").size
      assert_equal false, include_true_false_rev_row["normative_approved"]

      spec_include_true_false_not = File.join(dir, "not_include_true_false_spec.rb")
      File.write(spec_include_true_false_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 2]
          end
        end
        RSpec.describe Flags do
          it "rejects the true and false literals" do
            expect(Flags.ok?(1)).not_to include(true, false)
          end
        end
      SPEC
      include_true_false_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_true_false_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_true_false_not_row["status"]
      assert_equal "missing_example", include_true_false_not_row["status"]
      assert_equal false, include_true_false_not_row["normative_approved"]

      spec_include_true_falsey = File.join(dir, "include_true_falsey_spec.rb")
      File.write(spec_include_true_falsey, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [true, false]
          end
        end
        RSpec.describe Flags do
          it "includes a true literal and a falsey matcher" do
            expect(Flags.ok?(1)).to include(true, be_falsey)
          end
        end
      SPEC
      include_true_falsey_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_true_falsey, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_true_falsey_row["status"]
      refute_equal "missing_example", include_true_falsey_row["status"]
      assert_equal "include_true_falsey", include_true_falsey_row["domain"]
      refute_equal "contain_true_falsey", include_true_falsey_row["domain"]
      refute_equal "include_true_false", include_true_falsey_row["domain"]
      refute_equal "include_true_nil", include_true_falsey_row["domain"]
      refute_equal "collection", include_true_falsey_row["domain"]
      assert_equal ["true_falsey"], include_true_falsey_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[true, false]], include_true_falsey_row["training_examples"].map { |row| row["observed"] }
      assert_equal 4, include_true_falsey_row.fetch("candidates").size
      recovered_include_true_falsey_outputs = include_true_falsey_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_include_true_falsey_outputs, [true, false]
      assert_includes recovered_include_true_falsey_outputs, [false, true]
      assert_includes recovered_include_true_falsey_outputs, [true, nil]
      assert_includes recovered_include_true_falsey_outputs, [nil, true]
      refute_includes recovered_include_true_falsey_outputs, [true, true]
      assert_equal false, include_true_falsey_row["normative_approved"]
      refute_equal [true, false], include_true_falsey_row.dig("training_examples", 0, "output")

      spec_include_true_falsey_rev = File.join(dir, "include_be_falsey_true_spec.rb")
      File.write(spec_include_true_falsey_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, true, 0]
          end
        end
        RSpec.describe Flags do
          it "allows reversed matcher order and extra members" do
            expect(Flags.ok?(1)).to include(be_falsey, true)
          end
        end
      SPEC
      include_true_falsey_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_true_falsey_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_true_falsey_rev_row["status"]
      assert_equal "include_true_falsey", include_true_falsey_rev_row["domain"]
      assert_equal [[nil, true, 0]], include_true_falsey_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal 5, include_true_falsey_rev_row.fetch("candidates").size
      assert_equal false, include_true_falsey_rev_row["normative_approved"]

      spec_include_true_falsey_not = File.join(dir, "not_include_true_falsey_spec.rb")
      File.write(spec_include_true_falsey_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 2]
          end
        end
        RSpec.describe Flags do
          it "rejects a true literal and a falsey matcher" do
            expect(Flags.ok?(1)).not_to include(true, be_falsey)
          end
        end
      SPEC
      include_true_falsey_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_true_falsey_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_true_falsey_not_row["status"]
      assert_equal "missing_example", include_true_falsey_not_row["status"]
      assert_equal false, include_true_falsey_not_row["normative_approved"]

      spec_include_false_nil = File.join(dir, "include_false_nil_spec.rb")
      File.write(spec_include_false_nil, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, nil]
          end
        end
        RSpec.describe Flags do
          it "includes a false literal and a nil matcher" do
            expect(Flags.ok?(1)).to include(false, be_nil)
          end
        end
      SPEC
      include_false_nil_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_false_nil, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_false_nil_row["status"]
      refute_equal "missing_example", include_false_nil_row["status"]
      assert_equal "include_false_nil", include_false_nil_row["domain"]
      refute_equal "contain_false_nil", include_false_nil_row["domain"]
      refute_equal "include_positive_negative", include_false_nil_row["domain"]
      refute_equal "collection", include_false_nil_row["domain"]
      assert_equal ["false_nil"], include_false_nil_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[false, nil]], include_false_nil_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_false_nil_row.fetch("candidates").size
      recovered_include_false_nil_outputs = include_false_nil_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_include_false_nil_outputs, [false, nil]
      assert_includes recovered_include_false_nil_outputs, [nil, false]
      refute_includes recovered_include_false_nil_outputs, [false, false]
      assert_equal false, include_false_nil_row["normative_approved"]
      refute_equal [false, nil], include_false_nil_row.dig("training_examples", 0, "output")

      spec_include_false_nil_rev = File.join(dir, "include_be_nil_false_spec.rb")
      File.write(spec_include_false_nil_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, false, 0]
          end
        end
        RSpec.describe Flags do
          it "allows reversed matcher order and extra members" do
            expect(Flags.ok?(1)).to include(be_nil, false)
          end
        end
      SPEC
      include_false_nil_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_false_nil_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_false_nil_rev_row["status"]
      assert_equal "include_false_nil", include_false_nil_rev_row["domain"]
      assert_equal [[nil, false, 0]], include_false_nil_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_false_nil_rev_row.fetch("candidates").size
      assert_equal false, include_false_nil_rev_row["normative_approved"]

      spec_include_false_nil_not = File.join(dir, "not_include_false_nil_spec.rb")
      File.write(spec_include_false_nil_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 2]
          end
        end
        RSpec.describe Flags do
          it "rejects a false literal and a nil matcher" do
            expect(Flags.ok?(1)).not_to include(false, be_nil)
          end
        end
      SPEC
      include_false_nil_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_false_nil_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_false_nil_not_row["status"]
      assert_equal "missing_example", include_false_nil_not_row["status"]
      assert_equal false, include_false_nil_not_row["normative_approved"]

      spec_include_false_nil_literals = File.join(dir, "include_false_nil_literals_spec.rb")
      File.write(spec_include_false_nil_literals, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, nil]
          end
        end
        RSpec.describe Flags do
          it "includes the false and nil literals" do
            expect(Flags.ok?(1)).to include(false, nil)
          end
        end
      SPEC
      include_false_nil_literals_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_false_nil_literals, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_false_nil_literals_row["status"]
      refute_equal "missing_example", include_false_nil_literals_row["status"]
      assert_equal "include_false_nil_literals", include_false_nil_literals_row["domain"]
      refute_equal "include_false_nil", include_false_nil_literals_row["domain"]
      refute_equal "include", include_false_nil_literals_row["domain"]
      refute_equal "collection", include_false_nil_literals_row["domain"]
      assert_equal ["false_nil_literals"], include_false_nil_literals_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[false, nil]], include_false_nil_literals_row["training_examples"].map { |row| row["observed"] }
      assert_equal 2, include_false_nil_literals_row.fetch("candidates").size
      recovered_include_false_nil_literals_outputs = include_false_nil_literals_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_include_false_nil_literals_outputs, [false, nil]
      assert_includes recovered_include_false_nil_literals_outputs, [nil, false]
      assert_equal false, include_false_nil_literals_row["normative_approved"]
      refute_equal [false, nil], include_false_nil_literals_row.dig("training_examples", 0, "output")

      spec_include_false_nil_literals_not = File.join(dir, "not_include_false_nil_literals_spec.rb")
      File.write(spec_include_false_nil_literals_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 2]
          end
        end
        RSpec.describe Flags do
          it "rejects the false and nil literals" do
            expect(Flags.ok?(1)).not_to include(false, nil)
          end
        end
      SPEC
      include_false_nil_literals_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_false_nil_literals_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_false_nil_literals_not_row["status"]
      assert_equal "missing_example", include_false_nil_literals_not_row["status"]
      assert_equal false, include_false_nil_literals_not_row["normative_approved"]

      spec_mixed_nil_falsey = File.join(dir, "contain_exactly_nil_falsey_literal_spec.rb")
      File.write(spec_mixed_nil_falsey, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, nil]
          end
        end
        RSpec.describe Flags do
          it "asserts a nil literal and a falsey matcher" do
            expect(Flags.ok?(1)).to contain_exactly(nil, be_falsey)
          end
        end
      SPEC
      mixed_nil_falsey_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_nil_falsey, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_nil_falsey_row["status"]
      refute_equal "missing_example", mixed_nil_falsey_row["status"]
      assert_equal "contain_nil_falsey", mixed_nil_falsey_row["domain"]
      refute_equal "contain_false_falsey", mixed_nil_falsey_row["domain"]
      refute_equal "contain_literal_falsey", mixed_nil_falsey_row["domain"]
      refute_equal "contain_nil_be_nil", mixed_nil_falsey_row["domain"]
      refute_equal "collection", mixed_nil_falsey_row["domain"]
      refute_equal "falsey", mixed_nil_falsey_row["domain"]
      assert_equal ["contain_nil_falsey"], mixed_nil_falsey_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[false, nil]], mixed_nil_falsey_row["training_examples"].map { |row| row["observed"] }
      assert_equal 3, mixed_nil_falsey_row.fetch("candidates").size
      recovered_nil_falsey_outputs = mixed_nil_falsey_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_nil_falsey_outputs, [false, nil]
      assert_includes recovered_nil_falsey_outputs, [nil, false]
      assert_includes recovered_nil_falsey_outputs, [nil, nil]
      refute_includes recovered_nil_falsey_outputs, [false, false]
      assert_equal false, mixed_nil_falsey_row["normative_approved"]
      refute_equal [false, nil], mixed_nil_falsey_row.dig("training_examples", 0, "output")

      spec_collection_nil = File.join(dir, "contain_exactly_nil_nil_after_falsey_spec.rb")
      File.write(spec_collection_nil, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, nil]
          end
        end
        RSpec.describe Flags do
          it "asserts two nil literals" do
            expect(Flags.ok?(1)).to contain_exactly(nil, nil)
          end
        end
      SPEC
      collection_nil_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_collection_nil, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", collection_nil_row["status"]
      assert_equal "collection", collection_nil_row["domain"]
      refute_equal "contain_nil_falsey", collection_nil_row["domain"]
      assert_equal false, collection_nil_row["normative_approved"]

      spec_nil_falsey_not = File.join(dir, "not_contain_exactly_nil_falsey_spec.rb")
      File.write(spec_nil_falsey_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, false]
          end
        end
        RSpec.describe Flags do
          it "rejects a nil literal and a falsey matcher" do
            expect(Flags.ok?(1)).not_to contain_exactly(nil, be_falsey)
          end
        end
      SPEC
      nil_falsey_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_nil_falsey_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", nil_falsey_not_row["status"]
      assert_equal "missing_example", nil_falsey_not_row["status"]
      assert_equal false, nil_falsey_not_row["normative_approved"]

      spec_be_nil_falsey = File.join(dir, "contain_exactly_be_nil_falsey_spec.rb")
      File.write(spec_be_nil_falsey, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, false]
          end
        end
        RSpec.describe Flags do
          it "asserts a nil matcher and a falsey matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_nil, be_falsey)
          end
        end
      SPEC
      be_nil_falsey_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_be_nil_falsey, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", be_nil_falsey_row["status"]
      refute_equal "missing_example", be_nil_falsey_row["status"]
      assert_equal "contain_be_nil_falsey", be_nil_falsey_row["domain"]
      refute_equal "contain_nil_falsey", be_nil_falsey_row["domain"]
      refute_equal "contain_false_falsey", be_nil_falsey_row["domain"]
      refute_equal "contain_be_nil_be_nil", be_nil_falsey_row["domain"]
      refute_equal "collection", be_nil_falsey_row["domain"]
      assert_equal ["contain_be_nil_falsey"], be_nil_falsey_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[nil, false]], be_nil_falsey_row["training_examples"].map { |row| row["observed"] }
      assert_equal 3, be_nil_falsey_row.fetch("candidates").size
      recovered_be_nil_falsey_outputs = be_nil_falsey_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_be_nil_falsey_outputs, [false, nil]
      assert_includes recovered_be_nil_falsey_outputs, [nil, false]
      assert_includes recovered_be_nil_falsey_outputs, [nil, nil]
      refute_includes recovered_be_nil_falsey_outputs, [false, false]
      assert_equal false, be_nil_falsey_row["normative_approved"]
      refute_equal [nil, false], be_nil_falsey_row.dig("training_examples", 0, "output")

      spec_be_nil_falsey_not = File.join(dir, "not_contain_exactly_be_nil_falsey_spec.rb")
      File.write(spec_be_nil_falsey_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, false]
          end
        end
        RSpec.describe Flags do
          it "rejects a nil matcher and a falsey matcher" do
            expect(Flags.ok?(1)).not_to contain_exactly(be_nil, be_falsey)
          end
        end
      SPEC
      be_nil_falsey_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_be_nil_falsey_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", be_nil_falsey_not_row["status"]
      assert_equal "missing_example", be_nil_falsey_not_row["status"]
      assert_equal false, be_nil_falsey_not_row["normative_approved"]

      spec_two_falsey = File.join(dir, "contain_exactly_two_falsey_spec.rb")
      File.write(spec_two_falsey, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, nil]
          end
        end
        RSpec.describe Flags do
          it "asserts two falsey matchers" do
            expect(Flags.ok?(1)).to contain_exactly(be_falsey, be_falsey)
          end
        end
      SPEC
      two_falsey_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_two_falsey, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", two_falsey_row["status"]
      refute_equal "missing_example", two_falsey_row["status"]
      assert_equal "contain_falsey_falsey", two_falsey_row["domain"]
      refute_equal "contain_false_falsey", two_falsey_row["domain"]
      refute_equal "contain_nil_falsey", two_falsey_row["domain"]
      refute_equal "contain_be_nil_falsey", two_falsey_row["domain"]
      refute_equal "collection", two_falsey_row["domain"]
      assert_equal ["contain_falsey_falsey"], two_falsey_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[false, nil]], two_falsey_row["training_examples"].map { |row| row["observed"] }
      assert_equal 4, two_falsey_row.fetch("candidates").size
      recovered_two_falsey_outputs = two_falsey_row.fetch("candidates").map { |row| row.fetch("outputs").first }
      assert_includes recovered_two_falsey_outputs, [false, false]
      assert_includes recovered_two_falsey_outputs, [false, nil]
      assert_includes recovered_two_falsey_outputs, [nil, false]
      assert_includes recovered_two_falsey_outputs, [nil, nil]
      assert_equal false, two_falsey_row["normative_approved"]
      refute_equal [false, nil], two_falsey_row.dig("training_examples", 0, "output")

      spec_two_falsey_not = File.join(dir, "not_contain_exactly_two_falsey_spec.rb")
      File.write(spec_two_falsey_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, 0]
          end
        end
        RSpec.describe Flags do
          it "rejects two falsey matchers" do
            expect(Flags.ok?(1)).not_to contain_exactly(be_falsey, be_falsey)
          end
        end
      SPEC
      two_falsey_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_two_falsey_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", two_falsey_not_row["status"]
      assert_equal "missing_example", two_falsey_not_row["status"]
      assert_equal false, two_falsey_not_row["normative_approved"]

      [
        ["[false, 1]", "include(false, be_falsey)"]
      ].each_with_index do |(observed, matcher), index|
        spec_unspecified = File.join(dir, "unspecified_falsey_pair_#{index}_spec.rb")
        File.write(spec_unspecified, <<~SPEC)
          class Flags
            def self.ok?(code)
              #{observed}
            end
          end
          RSpec.describe Flags do
            it "keeps a remaining falsey pair unspecified" do
              expect(Flags.ok?(1)).to #{matcher}
            end
          end
        SPEC
        unspecified_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_unspecified, "rspec", "Flags", "ok?")
        refute_equal "candidates_generated", unspecified_row["status"]
        assert_equal "missing_example", unspecified_row["status"]
        refute_equal "contain_false_falsey", unspecified_row["domain"]
        refute_equal "contain_false_nil", unspecified_row["domain"]
        refute_equal "contain_true_nil", unspecified_row["domain"]
        refute_equal "contain_true_falsey", unspecified_row["domain"]
        refute_equal "include_true_nil", unspecified_row["domain"]
        refute_equal "include_true_nil_literals", unspecified_row["domain"]
        refute_equal "include_true_false", unspecified_row["domain"]
        refute_equal "include_true_falsey", unspecified_row["domain"]
        refute_equal "contain_true_truthy", unspecified_row["domain"]
        refute_equal "include_false_nil", unspecified_row["domain"]
        refute_equal "include_false_nil_literals", unspecified_row["domain"]
        refute_equal "contain_nil_falsey", unspecified_row["domain"]
        refute_equal "contain_be_nil_falsey", unspecified_row["domain"]
        refute_equal "contain_falsey_falsey", unspecified_row["domain"]
        assert_equal false, unspecified_row["normative_approved"]
      end

      spec_mixed_falsey_failed = File.join(dir, "contain_exactly_mixed_falsey_failed_spec.rb")
      File.write(spec_mixed_falsey_failed, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 0]
          end
        end
        RSpec.describe Flags do
          it "fails a literal and a falsey matcher on zero" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_falsey)
          end
        end
      SPEC
      mixed_falsey_failed_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_falsey_failed, "rspec", "Flags", "ok?")
      assert_equal "test_failed", mixed_falsey_failed_row["status"]
      refute_equal "candidates_generated", mixed_falsey_failed_row["status"]
      assert_equal false, mixed_falsey_failed_row["normative_approved"]

      spec_mixed_zero_falsey_lit = File.join(dir, "contain_exactly_mixed_zero_falsey_literal_spec.rb")
      File.write(spec_mixed_zero_falsey_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0, false]
          end
        end
        RSpec.describe Flags do
          it "asserts a zero literal and a falsey matcher" do
            expect(Flags.ok?(1)).to contain_exactly(0, be_falsey)
          end
        end
      SPEC
      mixed_zero_falsey_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_zero_falsey_lit, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_zero_falsey_lit_row["status"]
      assert_equal "contain_literal_falsey", mixed_zero_falsey_lit_row["domain"]
      assert_equal [0], mixed_zero_falsey_lit_row["training_examples"].map { |row| row["literal"] }
      assert_equal false, mixed_zero_falsey_lit_row["normative_approved"]

      spec_mixed_neg_falsey_lit = File.join(dir, "contain_exactly_mixed_negative_falsey_literal_spec.rb")
      File.write(spec_mixed_neg_falsey_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1, nil]
          end
        end
        RSpec.describe Flags do
          it "asserts a negative literal and a falsey matcher" do
            expect(Flags.ok?(1)).to contain_exactly(-1, be_falsey)
          end
        end
      SPEC
      mixed_neg_falsey_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_neg_falsey_lit, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_neg_falsey_lit_row["status"]
      assert_equal "contain_literal_falsey", mixed_neg_falsey_lit_row["domain"]
      assert_equal [-1], mixed_neg_falsey_lit_row["training_examples"].map { |row| row["literal"] }
      assert_equal false, mixed_neg_falsey_lit_row["normative_approved"]

      spec_mixed_truthy_lit = File.join(dir, "contain_exactly_mixed_truthy_literal_spec.rb")
      File.write(spec_mixed_truthy_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 2]
          end
        end
        RSpec.describe Flags do
          it "asserts a literal and a truthy matcher" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_truthy)
          end
        end
      SPEC
      assert_equal true, [1, 2].include?(1) && [1, 2].all? { |item| item != false && !item.nil? }
      mixed_truthy_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_truthy_lit, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_truthy_lit_row["status"]
      refute_equal "missing_example", mixed_truthy_lit_row["status"]
      assert_equal "contain_literal_truthy", mixed_truthy_lit_row["domain"]
      refute_equal "contain_literal_falsey", mixed_truthy_lit_row["domain"]
      refute_equal "truthy", mixed_truthy_lit_row["domain"]
      refute_equal "collection", mixed_truthy_lit_row["domain"]
      assert_equal ["contain_literal_truthy"], mixed_truthy_lit_row["training_examples"].map { |row| row["parity"] }
      assert_equal [1], mixed_truthy_lit_row["training_examples"].map { |row| row["literal"] }
      assert_equal [[1, 2]], mixed_truthy_lit_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, mixed_truthy_lit_row["normative_approved"]
      refute_equal [1, 2], mixed_truthy_lit_row.dig("training_examples", 0, "output")

      spec_mixed_truthy_string = File.join(dir, "contain_exactly_mixed_truthy_string_spec.rb")
      File.write(spec_mixed_truthy_string, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, ""]
          end
        end
        RSpec.describe Flags do
          it "asserts a literal and a truthy string member" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_truthy)
          end
        end
      SPEC
      mixed_truthy_string_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_truthy_string, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_truthy_string_row["status"]
      assert_equal "contain_literal_truthy", mixed_truthy_string_row["domain"]
      assert_equal [[1, ""]], mixed_truthy_string_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, mixed_truthy_string_row["normative_approved"]

      spec_mixed_truthy_float = File.join(dir, "contain_exactly_mixed_truthy_float_spec.rb")
      File.write(spec_mixed_truthy_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1.0, 2]
          end
        end
        RSpec.describe Flags do
          it "asserts a literal and a truthy matcher with a float member" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_truthy)
          end
        end
      SPEC
      mixed_truthy_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_truthy_float, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", mixed_truthy_float_row["status"]
      assert_equal "missing_example", mixed_truthy_float_row["status"]
      assert_equal false, mixed_truthy_float_row["normative_approved"]

      spec_mixed_truthy_array = File.join(dir, "contain_exactly_mixed_truthy_array_spec.rb")
      File.write(spec_mixed_truthy_array, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, []]
          end
        end
        RSpec.describe Flags do
          it "asserts a literal and a truthy array member" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_truthy)
          end
        end
      SPEC
      mixed_truthy_array_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_truthy_array, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", mixed_truthy_array_row["status"]
      assert_equal "missing_example", mixed_truthy_array_row["status"]
      assert_equal false, mixed_truthy_array_row["normative_approved"]

      spec_mixed_truthy_not = File.join(dir, "not_contain_exactly_mixed_truthy_literal_spec.rb")
      File.write(spec_mixed_truthy_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, false]
          end
        end
        RSpec.describe Flags do
          it "rejects a literal and a truthy matcher" do
            expect(Flags.ok?(1)).not_to contain_exactly(1, be_truthy)
          end
        end
      SPEC
      mixed_truthy_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_truthy_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", mixed_truthy_not_row["status"]
      assert_equal "missing_example", mixed_truthy_not_row["status"]
      assert_equal false, mixed_truthy_not_row["normative_approved"]

      spec_mixed_truthy_string_lit = File.join(dir, "contain_exactly_string_truthy_literal_spec.rb")
      File.write(spec_mixed_truthy_string_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            ["1", 2]
          end
        end
        RSpec.describe Flags do
          it "asserts a string literal and a truthy matcher" do
            expect(Flags.ok?(1)).to contain_exactly("1", be_truthy)
          end
        end
      SPEC
      mixed_truthy_string_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_truthy_string_lit, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", mixed_truthy_string_lit_row["status"]
      assert_equal "missing_example", mixed_truthy_string_lit_row["status"]
      assert_equal false, mixed_truthy_string_lit_row["normative_approved"]

      spec_mixed_truthy_failed = File.join(dir, "contain_exactly_mixed_truthy_failed_spec.rb")
      File.write(spec_mixed_truthy_failed, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, false]
          end
        end
        RSpec.describe Flags do
          it "fails a literal and a truthy matcher on false" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_truthy)
          end
        end
      SPEC
      mixed_truthy_failed_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_truthy_failed, "rspec", "Flags", "ok?")
      assert_equal "test_failed", mixed_truthy_failed_row["status"]
      refute_equal "candidates_generated", mixed_truthy_failed_row["status"]
      assert_equal false, mixed_truthy_failed_row["normative_approved"]

      spec_mixed_zero_truthy = File.join(dir, "contain_exactly_mixed_zero_truthy_literal_spec.rb")
      File.write(spec_mixed_zero_truthy, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0, 0]
          end
        end
        RSpec.describe Flags do
          it "asserts a zero literal and a truthy matcher" do
            expect(Flags.ok?(1)).to contain_exactly(0, be_truthy)
          end
        end
      SPEC
      mixed_zero_truthy_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_zero_truthy, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_zero_truthy_row["status"]
      assert_equal "contain_literal_truthy", mixed_zero_truthy_row["domain"]
      assert_equal [0], mixed_zero_truthy_row["training_examples"].map { |row| row["literal"] }
      assert_equal false, mixed_zero_truthy_row["normative_approved"]

      spec_odd_positive = File.join(dir, "contain_exactly_odd_positive_spec.rb")
      File.write(spec_odd_positive, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 2]
          end
        end
        RSpec.describe Flags do
          it "asserts one odd matcher and one positive matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_odd, be_positive)
          end
        end
      SPEC
      assert_equal true, [1, 2].size == 2 && (([1, 2][0].odd? && [1, 2][1].positive?) || ([1, 2][1].odd? && [1, 2][0].positive?))
      odd_positive_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_odd_positive, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", odd_positive_row["status"]
      refute_equal "missing_example", odd_positive_row["status"]
      assert_equal "contain_odd_positive", odd_positive_row["domain"]
      refute_equal "contain_odd_even", odd_positive_row["domain"]
      refute_equal "collection", odd_positive_row["domain"]
      assert_equal ["contain_odd_positive"], odd_positive_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, 2]], odd_positive_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, odd_positive_row["normative_approved"]
      refute_equal [1, 2], odd_positive_row.dig("training_examples", 0, "output")

      spec_odd_positive_neg = File.join(dir, "contain_exactly_odd_positive_negative_spec.rb")
      File.write(spec_odd_positive_neg, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1, 2]
          end
        end
        RSpec.describe Flags do
          it "asserts one odd matcher and one positive matcher with a negative odd" do
            expect(Flags.ok?(1)).to contain_exactly(be_odd, be_positive)
          end
        end
      SPEC
      odd_positive_neg_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_odd_positive_neg, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", odd_positive_neg_row["status"]
      assert_equal "contain_odd_positive", odd_positive_neg_row["domain"]
      assert_equal [[-1, 2]], odd_positive_neg_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, odd_positive_neg_row["normative_approved"]

      spec_odd_positive_float = File.join(dir, "contain_exactly_odd_positive_float_spec.rb")
      File.write(spec_odd_positive_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 2.0]
          end
        end
        RSpec.describe Flags do
          it "asserts one odd matcher and one positive matcher with a float member" do
            expect(Flags.ok?(1)).to contain_exactly(be_odd, be_positive)
          end
        end
      SPEC
      odd_positive_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_odd_positive_float, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", odd_positive_float_row["status"]
      assert_equal "missing_example", odd_positive_float_row["status"]
      assert_equal false, odd_positive_float_row["normative_approved"]

      spec_odd_positive_not = File.join(dir, "not_contain_exactly_odd_positive_spec.rb")
      File.write(spec_odd_positive_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, -2]
          end
        end
        RSpec.describe Flags do
          it "rejects one odd matcher and one positive matcher" do
            expect(Flags.ok?(1)).not_to contain_exactly(be_odd, be_positive)
          end
        end
      SPEC
      odd_positive_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_odd_positive_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", odd_positive_not_row["status"]
      assert_equal "missing_example", odd_positive_not_row["status"]
      assert_equal false, odd_positive_not_row["normative_approved"]

      spec_include_odd_positive = File.join(dir, "include_odd_positive_spec.rb")
      File.write(spec_include_odd_positive, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 2]
          end
        end
        RSpec.describe Flags do
          it "asserts an odd matcher and a positive matcher" do
            expect(Flags.ok?(1)).to include(be_odd, be_positive)
          end
        end
      SPEC
      include_odd_positive_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_odd_positive, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_odd_positive_row["status"]
      refute_equal "contain_odd_positive", include_odd_positive_row["domain"]
      assert_equal "missing_example", include_odd_positive_row["status"]
      assert_equal false, include_odd_positive_row["normative_approved"]

      spec_odd_positive_failed = File.join(dir, "contain_exactly_odd_positive_failed_spec.rb")
      File.write(spec_odd_positive_failed, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, -2]
          end
        end
        RSpec.describe Flags do
          it "fails when one odd value cannot cover the positive matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_odd, be_positive)
          end
        end
      SPEC
      odd_positive_failed_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_odd_positive_failed, "rspec", "Flags", "ok?")
      assert_equal "test_failed", odd_positive_failed_row["status"]
      refute_equal "candidates_generated", odd_positive_failed_row["status"]
      assert_equal false, odd_positive_failed_row["normative_approved"]

      spec_match_array_odd_positive = File.join(dir, "match_array_odd_positive_spec.rb")
      File.write(spec_match_array_odd_positive, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [2, 1]
          end
        end
        RSpec.describe Flags do
          it "matches one odd matcher and one positive matcher" do
            expect(Flags.ok?(1)).to match_array([be_odd, be_positive])
          end
        end
      SPEC
      match_array_odd_positive_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_match_array_odd_positive, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", match_array_odd_positive_row["status"]
      assert_equal "contain_odd_positive", match_array_odd_positive_row["domain"]
      assert_equal [[2, 1]], match_array_odd_positive_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, match_array_odd_positive_row["normative_approved"]

      spec_nil_be_nil = File.join(dir, "contain_exactly_nil_be_nil_spec.rb")
      File.write(spec_nil_be_nil, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, nil]
          end
        end
        RSpec.describe Flags do
          it "asserts a nil literal and a nil matcher" do
            expect(Flags.ok?(1)).to contain_exactly(nil, be_nil)
          end
        end
      SPEC
      assert_equal true, [nil, nil].size == 2 && [nil, nil].all?(&:nil?)
      nil_be_nil_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_nil_be_nil, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", nil_be_nil_row["status"]
      refute_equal "missing_example", nil_be_nil_row["status"]
      assert_equal "contain_nil_be_nil", nil_be_nil_row["domain"]
      refute_equal "contain_literal_nil", nil_be_nil_row["domain"]
      refute_equal "collection", nil_be_nil_row["domain"]
      assert_equal ["contain_nil_be_nil"], nil_be_nil_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[nil, nil]], nil_be_nil_row["training_examples"].map { |row| row["observed"] }
      assert_equal 1, nil_be_nil_row.fetch("candidates").size
      assert_equal false, nil_be_nil_row["normative_approved"]
      refute_equal [nil, nil], nil_be_nil_row.dig("training_examples", 0, "output")

      spec_reversed_nil_be_nil = File.join(dir, "contain_exactly_reversed_nil_be_nil_spec.rb")
      File.write(spec_reversed_nil_be_nil, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, nil]
          end
        end
        RSpec.describe Flags do
          it "asserts a nil matcher and a nil literal" do
            expect(Flags.ok?(1)).to contain_exactly(be_nil, nil)
          end
        end
      SPEC
      reversed_nil_be_nil_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_reversed_nil_be_nil, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", reversed_nil_be_nil_row["status"]
      assert_equal "contain_nil_be_nil", reversed_nil_be_nil_row["domain"]
      assert_equal [[nil, nil]], reversed_nil_be_nil_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, reversed_nil_be_nil_row["normative_approved"]

      spec_nil_be_nil_not = File.join(dir, "not_contain_exactly_nil_be_nil_spec.rb")
      File.write(spec_nil_be_nil_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, 1]
          end
        end
        RSpec.describe Flags do
          it "rejects a nil literal and a nil matcher" do
            expect(Flags.ok?(1)).not_to contain_exactly(nil, be_nil)
          end
        end
      SPEC
      nil_be_nil_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_nil_be_nil_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", nil_be_nil_not_row["status"]
      assert_equal "missing_example", nil_be_nil_not_row["status"]
      assert_equal false, nil_be_nil_not_row["normative_approved"]

      spec_include_nil = File.join(dir, "include_nil_spec.rb")
      File.write(spec_include_nil, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, nil]
          end
        end
        RSpec.describe Flags do
          it "asserts a nil member" do
            expect(Flags.ok?(1)).to include(nil)
          end
        end
      SPEC
      include_nil_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_nil, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_nil_row["status"]
      assert_equal "include_nil_literal", include_nil_row["domain"]
      refute_equal "contain_nil_be_nil", include_nil_row["domain"]
      refute_equal "include_literal_nil", include_nil_row["domain"]
      assert_equal [nil], include_nil_row.fetch("training_examples").map { |row| row["needle"] }
      assert_equal false, include_nil_row["normative_approved"]

      tagged_ok = { "type" => "symbol", "name" => "ok" }
      spec_include_str_symbol = File.join(dir, "include_str_symbol_spec.rb")
      File.write(spec_include_str_symbol, <<~'SPEC')
        class Flags
          def self.ok?(code)
            ["ok", :ok, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts one string and one symbol" do
            expect(Flags.ok?(1)).to include("ok", :ok)
          end
        end
      SPEC
      include_str_symbol_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_str_symbol, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_str_symbol_row["status"]
      assert_equal "include_literal_str_symbol", include_str_symbol_row["domain"]
      refute_equal "include_literal_int_string", include_str_symbol_row["domain"]
      refute_equal "include_literal_int_symbol", include_str_symbol_row["domain"]
      assert_equal ["ok"], include_str_symbol_row.fetch("training_examples").map { |row| row["literal"] }
      assert_equal [tagged_ok], include_str_symbol_row.fetch("training_examples").map { |row| row["needle"] }
      refute_equal ["ok", tagged_ok, 1], include_str_symbol_row.dig("training_examples", 0, "output")
      assert_equal false, include_str_symbol_row["normative_approved"]

      spec_include_true_string = File.join(dir, "include_true_string_spec.rb")
      File.write(spec_include_true_string, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [true, "ok", 1]
          end
        end
        RSpec.describe Flags do
          it "asserts the true literal and one string" do
            expect(Flags.ok?(1)).to include(true, "ok")
          end
        end
      SPEC
      include_true_string_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_true_string, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_true_string_row["status"]
      assert_equal "include_literal_true_string", include_true_string_row["domain"]
      refute_equal "include_literal_true", include_true_string_row["domain"]
      refute_equal "include_literal_int_string", include_true_string_row["domain"]
      assert_equal [true], include_true_string_row.fetch("training_examples").map { |row| row["literal"] }
      assert_equal ["ok"], include_true_string_row.fetch("training_examples").map { |row| row["needle"] }
      refute_equal [true, "ok", 1], include_true_string_row.dig("training_examples", 0, "output")
      assert_equal false, include_true_string_row["normative_approved"]

      spec_include_false_string = File.join(dir, "include_false_string_spec.rb")
      File.write(spec_include_false_string, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, "ok", 1]
          end
        end
        RSpec.describe Flags do
          it "asserts the false literal and one string" do
            expect(Flags.ok?(1)).to include(false, "ok")
          end
        end
      SPEC
      include_false_string_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_false_string, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_false_string_row["status"]
      assert_equal "include_literal_false_string", include_false_string_row["domain"]
      refute_equal "include_literal_false", include_false_string_row["domain"]
      refute_equal "include_literal_int_string", include_false_string_row["domain"]
      refute_equal "include_literal_true_string", include_false_string_row["domain"]
      assert_equal [false], include_false_string_row.fetch("training_examples").map { |row| row["literal"] }
      assert_equal ["ok"], include_false_string_row.fetch("training_examples").map { |row| row["needle"] }
      refute_equal [false, "ok", 1], include_false_string_row.dig("training_examples", 0, "output")
      assert_equal false, include_false_string_row["normative_approved"]

      spec_include_nil_string = File.join(dir, "include_nil_string_spec.rb")
      File.write(spec_include_nil_string, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, "ok", 1]
          end
        end
        RSpec.describe Flags do
          it "asserts nil and one string" do
            expect(Flags.ok?(1)).to include(nil, "ok")
          end
        end
      SPEC
      include_nil_string_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_nil_string, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_nil_string_row["status"]
      assert_equal "include_literal_nil_string", include_nil_string_row["domain"]
      refute_equal "include_nil_literal", include_nil_string_row["domain"]
      refute_equal "include_literal_int_string", include_nil_string_row["domain"]
      refute_equal "include_literal_false_string", include_nil_string_row["domain"]
      assert_equal [nil], include_nil_string_row.fetch("training_examples").map { |row| row["literal"] }
      assert_equal ["ok"], include_nil_string_row.fetch("training_examples").map { |row| row["needle"] }
      refute_equal [nil, "ok", 1], include_nil_string_row.dig("training_examples", 0, "output")
      assert_equal false, include_nil_string_row["normative_approved"]

      spec_include_true_symbol = File.join(dir, "include_true_symbol_spec.rb")
      File.write(spec_include_true_symbol, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [true, :ok, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts the true literal and one symbol" do
            expect(Flags.ok?(1)).to include(true, :ok)
          end
        end
      SPEC
      include_true_symbol_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_true_symbol, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_true_symbol_row["status"]
      assert_equal "include_literal_true_symbol", include_true_symbol_row["domain"]
      refute_equal "include_literal_true", include_true_symbol_row["domain"]
      refute_equal "include_literal_int_symbol", include_true_symbol_row["domain"]
      refute_equal "include_literal_true_string", include_true_symbol_row["domain"]
      assert_equal [true], include_true_symbol_row.fetch("training_examples").map { |row| row["literal"] }
      assert_equal [tagged_ok], include_true_symbol_row.fetch("training_examples").map { |row| row["needle"] }
      refute_equal [true, tagged_ok, 1], include_true_symbol_row.dig("training_examples", 0, "output")
      assert_equal false, include_true_symbol_row["normative_approved"]

      spec_include_false_symbol = File.join(dir, "include_false_symbol_spec.rb")
      File.write(spec_include_false_symbol, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, :ok, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts the false literal and one symbol" do
            expect(Flags.ok?(1)).to include(false, :ok)
          end
        end
      SPEC
      include_false_symbol_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_false_symbol, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_false_symbol_row["status"]
      assert_equal "include_literal_false_symbol", include_false_symbol_row["domain"]
      refute_equal "include_literal_false", include_false_symbol_row["domain"]
      refute_equal "include_literal_int_symbol", include_false_symbol_row["domain"]
      refute_equal "include_literal_false_string", include_false_symbol_row["domain"]
      refute_equal "include_literal_true_symbol", include_false_symbol_row["domain"]
      assert_equal [false], include_false_symbol_row.fetch("training_examples").map { |row| row["literal"] }
      assert_equal [tagged_ok], include_false_symbol_row.fetch("training_examples").map { |row| row["needle"] }
      refute_equal [false, tagged_ok, 1], include_false_symbol_row.dig("training_examples", 0, "output")
      assert_equal false, include_false_symbol_row["normative_approved"]

      spec_include_nil_symbol = File.join(dir, "include_nil_symbol_spec.rb")
      File.write(spec_include_nil_symbol, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, :ok, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts the nil literal and one symbol" do
            expect(Flags.ok?(1)).to include(nil, :ok)
          end
        end
      SPEC
      include_nil_symbol_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_nil_symbol, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_nil_symbol_row["status"]
      assert_equal "include_literal_nil_symbol", include_nil_symbol_row["domain"]
      refute_equal "include_nil_literal", include_nil_symbol_row["domain"]
      refute_equal "include_literal_int_symbol", include_nil_symbol_row["domain"]
      refute_equal "include_literal_nil_string", include_nil_symbol_row["domain"]
      refute_equal "include_literal_false_symbol", include_nil_symbol_row["domain"]
      assert_equal [nil], include_nil_symbol_row.fetch("training_examples").map { |row| row["literal"] }
      assert_equal [tagged_ok], include_nil_symbol_row.fetch("training_examples").map { |row| row["needle"] }
      refute_equal [nil, tagged_ok, 1], include_nil_symbol_row.dig("training_examples", 0, "output")
      assert_equal false, include_nil_symbol_row["normative_approved"]

      spec_split_include_strings = File.join(dir, "split_include_strings_spec.rb")
      File.write(spec_split_include_strings, <<~'SPEC')
        class Flags
          def self.ok?(code)
            ["tag", "other", 1]
          end
        end
        RSpec.describe Flags do
          it "asserts tag" do
            expect(Flags.ok?(1)).to include("tag")
          end
          it "asserts other" do
            expect(Flags.ok?(1)).to include("other")
          end
        end
      SPEC
      split_include_strings_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_split_include_strings, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", split_include_strings_row["status"]
      refute_equal "contradictory_expectations", split_include_strings_row["status"]
      assert_equal "include_literal_strings", split_include_strings_row["domain"]
      refute_equal "include_literal_string", split_include_strings_row["domain"]
      assert_equal [["tag", "other"]], split_include_strings_row.fetch("training_examples").map { |row| row["needles"] }.uniq
      refute_equal [["tag", "other", 1]], split_include_strings_row.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_include_strings_row["normative_approved"]

      spec_split_include_symbols = File.join(dir, "split_include_symbols_spec.rb")
      File.write(spec_split_include_symbols, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [:ok, :ng, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts ok" do
            expect(Flags.ok?(1)).to include(:ok)
          end
          it "asserts ng" do
            expect(Flags.ok?(1)).to include(:ng)
          end
        end
      SPEC
      split_include_symbols_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_split_include_symbols, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", split_include_symbols_row["status"]
      refute_equal "contradictory_expectations", split_include_symbols_row["status"]
      assert_equal "include_literal_symbols", split_include_symbols_row["domain"]
      refute_equal "include_literal_symbol", split_include_symbols_row["domain"]
      assert_equal [[tagged_ok, { "type" => "symbol", "name" => "ng" }]], split_include_symbols_row.fetch("training_examples").map { |row| row["needles"] }.uniq
      refute_equal [[tagged_ok, { "type" => "symbol", "name" => "ng" }, 1]], split_include_symbols_row.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_include_symbols_row["normative_approved"]

      spec_split_int_string = File.join(dir, "split_int_string_spec.rb")
      File.write(spec_split_int_string, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, "ok", 2]
          end
        end
        RSpec.describe Flags do
          it "asserts 1" do
            expect(Flags.ok?(1)).to include(1)
          end
          it "asserts ok" do
            expect(Flags.ok?(1)).to include("ok")
          end
        end
      SPEC
      split_int_string_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_split_int_string, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", split_int_string_row["status"]
      refute_equal "include_literal_string", split_int_string_row["domain"]
      refute_equal "lookup", split_int_string_row["domain"]
      assert_equal "include_literal_int_string", split_int_string_row["domain"]
      assert_equal [1], split_int_string_row.fetch("training_examples").map { |row| row["literal"] }.uniq
      assert_equal ["ok"], split_int_string_row.fetch("training_examples").map { |row| row["needle"] }.uniq
      refute_equal [[1, "ok", 2]], split_int_string_row.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_int_string_row["normative_approved"]

      spec_split_int_symbol = File.join(dir, "split_int_symbol_spec.rb")
      File.write(spec_split_int_symbol, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, :ok, 2]
          end
        end
        RSpec.describe Flags do
          it "asserts 1" do
            expect(Flags.ok?(1)).to include(1)
          end
          it "asserts :ok" do
            expect(Flags.ok?(1)).to include(:ok)
          end
        end
      SPEC
      split_int_symbol_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_split_int_symbol, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", split_int_symbol_row["status"]
      refute_equal "include_literal_symbol", split_int_symbol_row["domain"]
      refute_equal "lookup", split_int_symbol_row["domain"]
      assert_equal "include_literal_int_symbol", split_int_symbol_row["domain"]
      assert_equal [1], split_int_symbol_row.fetch("training_examples").map { |row| row["literal"] }.uniq
      assert_equal [tagged_ok], split_int_symbol_row.fetch("training_examples").map { |row| row["needle"] }.uniq
      refute_equal [[1, tagged_ok, 2]], split_int_symbol_row.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_int_symbol_row["normative_approved"]

      spec_split_str_symbol = File.join(dir, "split_str_symbol_spec.rb")
      File.write(spec_split_str_symbol, <<~'SPEC')
        class Flags
          def self.ok?(code)
            ["ok", :ok, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts ok" do
            expect(Flags.ok?(1)).to include("ok")
          end
          it "asserts :ok" do
            expect(Flags.ok?(1)).to include(:ok)
          end
        end
      SPEC
      split_str_symbol_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_split_str_symbol, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", split_str_symbol_row["status"]
      refute_equal "include_literal_string", split_str_symbol_row["domain"]
      refute_equal "include_literal_symbol", split_str_symbol_row["domain"]
      refute_equal "lookup", split_str_symbol_row["domain"]
      assert_equal "include_literal_str_symbol", split_str_symbol_row["domain"]
      assert_equal ["ok"], split_str_symbol_row.fetch("training_examples").map { |row| row["literal"] }.uniq
      assert_equal [tagged_ok], split_str_symbol_row.fetch("training_examples").map { |row| row["needle"] }.uniq
      refute_equal [["ok", tagged_ok, 1]], split_str_symbol_row.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_str_symbol_row["normative_approved"]

      spec_split_true_string = File.join(dir, "split_true_string_spec.rb")
      File.write(spec_split_true_string, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [true, "ok", 1]
          end
        end
        RSpec.describe Flags do
          it "asserts true" do
            expect(Flags.ok?(1)).to include(true)
          end
          it "asserts ok" do
            expect(Flags.ok?(1)).to include("ok")
          end
        end
      SPEC
      split_true_string_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_split_true_string, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", split_true_string_row["status"]
      refute_equal "lookup", split_true_string_row["domain"]
      refute_equal "include_literal_string", split_true_string_row["domain"]
      refute_equal "include_literal_true", split_true_string_row["domain"]
      assert_equal "include_literal_true_string", split_true_string_row["domain"]
      assert_equal [true], split_true_string_row.fetch("training_examples").map { |row| row["literal"] }.uniq
      assert_equal ["ok"], split_true_string_row.fetch("training_examples").map { |row| row["needle"] }.uniq
      refute_equal [[true, "ok", 1]], split_true_string_row.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_true_string_row["normative_approved"]

      spec_split_false_string = File.join(dir, "split_false_string_spec.rb")
      File.write(spec_split_false_string, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, "ok", 1]
          end
        end
        RSpec.describe Flags do
          it "asserts false" do
            expect(Flags.ok?(1)).to include(false)
          end
          it "asserts ok" do
            expect(Flags.ok?(1)).to include("ok")
          end
        end
      SPEC
      split_false_string_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_split_false_string, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", split_false_string_row["status"]
      refute_equal "lookup", split_false_string_row["domain"]
      refute_equal "include_literal_string", split_false_string_row["domain"]
      refute_equal "include_literal_false", split_false_string_row["domain"]
      assert_equal "include_literal_false_string", split_false_string_row["domain"]
      assert_equal [false], split_false_string_row.fetch("training_examples").map { |row| row["literal"] }.uniq
      assert_equal ["ok"], split_false_string_row.fetch("training_examples").map { |row| row["needle"] }.uniq
      refute_equal [[false, "ok", 1]], split_false_string_row.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_false_string_row["normative_approved"]

      spec_split_nil_string = File.join(dir, "split_nil_string_spec.rb")
      File.write(spec_split_nil_string, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, "ok", 1]
          end
        end
        RSpec.describe Flags do
          it "asserts nil" do
            expect(Flags.ok?(1)).to include(nil)
          end
          it "asserts ok" do
            expect(Flags.ok?(1)).to include("ok")
          end
        end
      SPEC
      split_nil_string_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_split_nil_string, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", split_nil_string_row["status"]
      refute_equal "lookup", split_nil_string_row["domain"]
      refute_equal "include_literal_string", split_nil_string_row["domain"]
      refute_equal "include_nil_literal", split_nil_string_row["domain"]
      assert_equal "include_literal_nil_string", split_nil_string_row["domain"]
      assert_equal [nil], split_nil_string_row.fetch("training_examples").map { |row| row["literal"] }.uniq
      assert_equal ["ok"], split_nil_string_row.fetch("training_examples").map { |row| row["needle"] }.uniq
      refute_equal [[nil, "ok", 1]], split_nil_string_row.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_nil_string_row["normative_approved"]

      spec_split_true_symbol = File.join(dir, "split_true_symbol_spec.rb")
      File.write(spec_split_true_symbol, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [true, :ok, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts true" do
            expect(Flags.ok?(1)).to include(true)
          end
          it "asserts :ok" do
            expect(Flags.ok?(1)).to include(:ok)
          end
        end
      SPEC
      tagged_ok = { "type" => "symbol", "name" => "ok" }
      split_true_symbol_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_split_true_symbol, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", split_true_symbol_row["status"]
      refute_equal "lookup", split_true_symbol_row["domain"]
      refute_equal "include_literal_symbol", split_true_symbol_row["domain"]
      refute_equal "include_literal_true", split_true_symbol_row["domain"]
      assert_equal "include_literal_true_symbol", split_true_symbol_row["domain"]
      assert_equal [true], split_true_symbol_row.fetch("training_examples").map { |row| row["literal"] }.uniq
      assert_equal [tagged_ok], split_true_symbol_row.fetch("training_examples").map { |row| row["needle"] }.uniq
      refute_equal [[true, tagged_ok, 1]], split_true_symbol_row.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_true_symbol_row["normative_approved"]

      spec_split_false_symbol = File.join(dir, "split_false_symbol_spec.rb")
      File.write(spec_split_false_symbol, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [false, :ok, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts false" do
            expect(Flags.ok?(1)).to include(false)
          end
          it "asserts :ok" do
            expect(Flags.ok?(1)).to include(:ok)
          end
        end
      SPEC
      split_false_symbol_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_split_false_symbol, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", split_false_symbol_row["status"]
      refute_equal "lookup", split_false_symbol_row["domain"]
      refute_equal "include_literal_symbol", split_false_symbol_row["domain"]
      refute_equal "include_literal_false", split_false_symbol_row["domain"]
      assert_equal "include_literal_false_symbol", split_false_symbol_row["domain"]
      assert_equal [false], split_false_symbol_row.fetch("training_examples").map { |row| row["literal"] }.uniq
      assert_equal [tagged_ok], split_false_symbol_row.fetch("training_examples").map { |row| row["needle"] }.uniq
      refute_equal [[false, tagged_ok, 1]], split_false_symbol_row.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_false_symbol_row["normative_approved"]

      spec_split_nil_symbol = File.join(dir, "split_nil_symbol_spec.rb")
      File.write(spec_split_nil_symbol, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, :ok, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts nil" do
            expect(Flags.ok?(1)).to include(nil)
          end
          it "asserts :ok" do
            expect(Flags.ok?(1)).to include(:ok)
          end
        end
      SPEC
      split_nil_symbol_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_split_nil_symbol, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", split_nil_symbol_row["status"]
      refute_equal "lookup", split_nil_symbol_row["domain"]
      refute_equal "include_literal_symbol", split_nil_symbol_row["domain"]
      refute_equal "include_nil_literal", split_nil_symbol_row["domain"]
      assert_equal "include_literal_nil_symbol", split_nil_symbol_row["domain"]
      assert_equal [nil], split_nil_symbol_row.fetch("training_examples").map { |row| row["literal"] }.uniq
      assert_equal [tagged_ok], split_nil_symbol_row.fetch("training_examples").map { |row| row["needle"] }.uniq
      refute_equal [[nil, tagged_ok, 1]], split_nil_symbol_row.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_nil_symbol_row["normative_approved"]

      spec_split_nil_false = File.join(dir, "split_nil_false_spec.rb")
      File.write(spec_split_nil_false, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, false, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts nil" do
            expect(Flags.ok?(1)).to include(nil)
          end
          it "asserts false" do
            expect(Flags.ok?(1)).to include(false)
          end
        end
      SPEC
      split_nil_false_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_split_nil_false, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", split_nil_false_row["status"]
      refute_equal "lookup", split_nil_false_row["domain"]
      refute_equal "include_nil_literal", split_nil_false_row["domain"]
      refute_equal "include_literal_false", split_nil_false_row["domain"]
      refute_equal "include_false_nil", split_nil_false_row["domain"]
      assert_equal "include_false_nil_literals", split_nil_false_row["domain"]
      assert_equal ["false_nil_literals"], split_nil_false_row.fetch("training_examples").map { |row| row["parity"] }.uniq
      refute_equal [[nil, false, 1]], split_nil_false_row.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_nil_false_row["normative_approved"]

      spec_split_true_false = File.join(dir, "split_true_false_spec.rb")
      File.write(spec_split_true_false, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [true, false, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts true" do
            expect(Flags.ok?(1)).to include(true)
          end
          it "asserts false" do
            expect(Flags.ok?(1)).to include(false)
          end
        end
      SPEC
      split_true_false_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_split_true_false, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", split_true_false_row["status"]
      refute_equal "lookup", split_true_false_row["domain"]
      refute_equal "include_literal_true", split_true_false_row["domain"]
      refute_equal "include_literal_false", split_true_false_row["domain"]
      refute_equal "include_true_falsey", split_true_false_row["domain"]
      assert_equal "include_true_false", split_true_false_row["domain"]
      assert_equal ["true_false"], split_true_false_row.fetch("training_examples").map { |row| row["parity"] }.uniq
      refute_equal [[true, false, 1]], split_true_false_row.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_true_false_row["normative_approved"]

      spec_split_nil_true = File.join(dir, "split_nil_true_spec.rb")
      File.write(spec_split_nil_true, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, true, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts nil" do
            expect(Flags.ok?(1)).to include(nil)
          end
          it "asserts true" do
            expect(Flags.ok?(1)).to include(true)
          end
        end
      SPEC
      split_nil_true_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_split_nil_true, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", split_nil_true_row["status"]
      refute_equal "lookup", split_nil_true_row["domain"]
      refute_equal "include_nil_literal", split_nil_true_row["domain"]
      refute_equal "include_literal_true", split_nil_true_row["domain"]
      refute_equal "include_true_nil", split_nil_true_row["domain"]
      assert_equal "include_true_nil_literals", split_nil_true_row["domain"]
      assert_equal ["true_nil_literals"], split_nil_true_row.fetch("training_examples").map { |row| row["parity"] }.uniq
      refute_equal [[nil, true, 1]], split_nil_true_row.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_nil_true_row["normative_approved"]

      spec_split_int_true = File.join(dir, "split_int_true_spec.rb")
      File.write(spec_split_int_true, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, true, 0]
          end
        end
        RSpec.describe Flags do
          it "asserts 1" do
            expect(Flags.ok?(1)).to include(1)
          end
          it "asserts true" do
            expect(Flags.ok?(1)).to include(true)
          end
        end
      SPEC
      split_int_true_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_split_int_true, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", split_int_true_row["status"]
      refute_equal "lookup", split_int_true_row["domain"]
      refute_equal "include_literal_true", split_int_true_row["domain"]
      refute_equal "include", split_int_true_row["domain"]
      assert_equal "include_literal_true_literals", split_int_true_row["domain"]
      assert_equal ["include_literal_true_literals"], split_int_true_row.fetch("training_examples").map { |row| row["parity"] }.uniq
      assert_equal [1], split_int_true_row.fetch("training_examples").map { |row| row["literal"] }.uniq
      refute_equal [[1, true, 0]], split_int_true_row.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_int_true_row["normative_approved"]

      spec_split_int_false = File.join(dir, "split_int_false_spec.rb")
      File.write(spec_split_int_false, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, false, 0]
          end
        end
        RSpec.describe Flags do
          it "asserts 1" do
            expect(Flags.ok?(1)).to include(1)
          end
          it "asserts false" do
            expect(Flags.ok?(1)).to include(false)
          end
        end
      SPEC
      split_int_false_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_split_int_false, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", split_int_false_row["status"]
      refute_equal "lookup", split_int_false_row["domain"]
      refute_equal "include_literal_false", split_int_false_row["domain"]
      refute_equal "include", split_int_false_row["domain"]
      assert_equal "include_literal_false_literals", split_int_false_row["domain"]
      assert_equal ["include_literal_false_literals"], split_int_false_row.fetch("training_examples").map { |row| row["parity"] }.uniq
      assert_equal [1], split_int_false_row.fetch("training_examples").map { |row| row["literal"] }.uniq
      refute_equal [[1, false, 0]], split_int_false_row.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_int_false_row["normative_approved"]

      spec_split_int_nil = File.join(dir, "split_int_nil_spec.rb")
      File.write(spec_split_int_nil, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, nil, 0]
          end
        end
        RSpec.describe Flags do
          it "asserts 1" do
            expect(Flags.ok?(1)).to include(1)
          end
          it "asserts nil" do
            expect(Flags.ok?(1)).to include(nil)
          end
        end
      SPEC
      split_int_nil_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_split_int_nil, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", split_int_nil_row["status"]
      refute_equal "lookup", split_int_nil_row["domain"]
      refute_equal "include_nil_literal", split_int_nil_row["domain"]
      refute_equal "include", split_int_nil_row["domain"]
      assert_equal "include_literal_nil_literals", split_int_nil_row["domain"]
      assert_equal ["include_literal_nil_literals"], split_int_nil_row.fetch("training_examples").map { |row| row["parity"] }.uniq
      assert_equal [1], split_int_nil_row.fetch("training_examples").map { |row| row["literal"] }.uniq
      refute_equal [[1, nil, 0]], split_int_nil_row.fetch("training_examples").map { |row| row["output"] }.uniq
      assert_equal false, split_int_nil_row["normative_approved"]

      spec_mixed_int = File.join(dir, "mixed_int_spec.rb")
      File.write(spec_mixed_int, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, true, nil]
          end
        end
        RSpec.describe Flags do
          it "asserts 1 on a mixed array" do
            expect(Flags.ok?(1)).to include(1)
          end
        end
      SPEC
      mixed_int_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_int, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", mixed_int_row["status"]
      refute_equal "lookup", mixed_int_row["domain"]
      refute_equal "include_true_nil_literals", mixed_int_row["domain"]
      assert_equal "missing_example", mixed_int_row["status"]
      assert_equal false, mixed_int_row["normative_approved"]

      spec_two_be_nil = File.join(dir, "contain_exactly_two_be_nil_spec.rb")
      File.write(spec_two_be_nil, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, nil]
          end
        end
        RSpec.describe Flags do
          it "asserts two nil matchers" do
            expect(Flags.ok?(1)).to contain_exactly(be_nil, be_nil)
          end
        end
      SPEC
      two_be_nil_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_two_be_nil, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", two_be_nil_row["status"]
      assert_equal "contain_be_nil_be_nil", two_be_nil_row["domain"]
      refute_equal "contain_nil_be_nil", two_be_nil_row["domain"]
      refute_equal "collection", two_be_nil_row["domain"]
      assert_equal ["contain_be_nil_be_nil"], two_be_nil_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[nil, nil]], two_be_nil_row["training_examples"].map { |row| row["observed"] }
      assert_equal 1, two_be_nil_row.fetch("candidates").size
      assert_equal false, two_be_nil_row["normative_approved"]
      refute_equal [nil, nil], two_be_nil_row.dig("training_examples", 0, "output")

      spec_two_nil_literals = File.join(dir, "contain_exactly_two_nil_literals_spec.rb")
      File.write(spec_two_nil_literals, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, nil]
          end
        end
        RSpec.describe Flags do
          it "asserts two nil literals" do
            expect(Flags.ok?(1)).to contain_exactly(nil, nil)
          end
        end
      SPEC
      two_nil_literals_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_two_nil_literals, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", two_nil_literals_row["status"]
      assert_equal "collection", two_nil_literals_row["domain"]
      refute_equal "contain_nil_be_nil", two_nil_literals_row["domain"]
      refute_equal "contain_be_nil_be_nil", two_nil_literals_row["domain"]
      assert_equal false, two_nil_literals_row["normative_approved"]

      spec_two_be_nil_not = File.join(dir, "not_contain_exactly_two_be_nil_spec.rb")
      File.write(spec_two_be_nil_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, 1]
          end
        end
        RSpec.describe Flags do
          it "rejects two nil matchers" do
            expect(Flags.ok?(1)).not_to contain_exactly(be_nil, be_nil)
          end
        end
      SPEC
      two_be_nil_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_two_be_nil_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", two_be_nil_not_row["status"]
      refute_equal "contain_be_nil_be_nil", two_be_nil_not_row["domain"]
      assert_equal "missing_example", two_be_nil_not_row["status"]
      assert_equal false, two_be_nil_not_row["normative_approved"]

      spec_two_be_nil_failed = File.join(dir, "contain_exactly_two_be_nil_failed_spec.rb")
      File.write(spec_two_be_nil_failed, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, 1]
          end
        end
        RSpec.describe Flags do
          it "fails when the second member is not nil" do
            expect(Flags.ok?(1)).to contain_exactly(be_nil, be_nil)
          end
        end
      SPEC
      two_be_nil_failed_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_two_be_nil_failed, "rspec", "Flags", "ok?")
      assert_equal "test_failed", two_be_nil_failed_row["status"]
      refute_equal "candidates_generated", two_be_nil_failed_row["status"]
      assert_equal false, two_be_nil_failed_row["normative_approved"]

      spec_match_array_two_be_nil = File.join(dir, "match_array_two_be_nil_spec.rb")
      File.write(spec_match_array_two_be_nil, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, nil]
          end
        end
        RSpec.describe Flags do
          it "matches two nil matchers" do
            expect(Flags.ok?(1)).to match_array([be_nil, be_nil])
          end
        end
      SPEC
      match_array_two_be_nil_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_match_array_two_be_nil, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", match_array_two_be_nil_row["status"]
      assert_equal "contain_be_nil_be_nil", match_array_two_be_nil_row["domain"]
      refute_equal "contain_nil_be_nil", match_array_two_be_nil_row["domain"]
      assert_equal [[nil, nil]], match_array_two_be_nil_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, match_array_two_be_nil_row["normative_approved"]

      spec_nil_be_nil_failed = File.join(dir, "contain_exactly_nil_be_nil_failed_spec.rb")
      File.write(spec_nil_be_nil_failed, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, 1]
          end
        end
        RSpec.describe Flags do
          it "fails when the second member is not nil" do
            expect(Flags.ok?(1)).to contain_exactly(nil, be_nil)
          end
        end
      SPEC
      nil_be_nil_failed_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_nil_be_nil_failed, "rspec", "Flags", "ok?")
      assert_equal "test_failed", nil_be_nil_failed_row["status"]
      refute_equal "candidates_generated", nil_be_nil_failed_row["status"]
      assert_equal false, nil_be_nil_failed_row["normative_approved"]

      spec_match_array_nil_be_nil = File.join(dir, "match_array_nil_be_nil_spec.rb")
      File.write(spec_match_array_nil_be_nil, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil, nil]
          end
        end
        RSpec.describe Flags do
          it "matches a nil literal and a nil matcher" do
            expect(Flags.ok?(1)).to match_array([nil, be_nil])
          end
        end
      SPEC
      match_array_nil_be_nil_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_match_array_nil_be_nil, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", match_array_nil_be_nil_row["status"]
      assert_equal "contain_nil_be_nil", match_array_nil_be_nil_row["domain"]
      assert_equal [[nil, nil]], match_array_nil_be_nil_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, match_array_nil_be_nil_row["normative_approved"]

      spec_two_zero = File.join(dir, "contain_exactly_two_zeros_spec.rb")
      File.write(spec_two_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0, 0]
          end
        end
        RSpec.describe Flags do
          it "asserts two zero matchers" do
            expect(Flags.ok?(1)).to contain_exactly(be_zero, be_zero)
          end
        end
      SPEC
      assert_equal true, [0, 0].size == 2 && [0, 0].all?(&:zero?)
      two_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_two_zero, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", two_zero_row["status"]
      refute_equal "missing_example", two_zero_row["status"]
      assert_equal "contain_zero_zero", two_zero_row["domain"]
      refute_equal "contain_even_even", two_zero_row["domain"]
      refute_equal "contain_negative_negative", two_zero_row["domain"]
      refute_equal "collection", two_zero_row["domain"]
      assert_equal ["contain_zero_zero"], two_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[0, 0]], two_zero_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[0, 0]], two_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal 1, two_zero_row.fetch("candidates").size
      assert_equal false, two_zero_row["normative_approved"]
      refute_equal [0, 0], two_zero_row.dig("training_examples", 0, "output")

      spec_two_zero_match = File.join(dir, "match_array_two_zeros_spec.rb")
      File.write(spec_two_zero_match, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0, 0]
          end
        end
        RSpec.describe Flags do
          it "matches two zero matchers" do
            expect(Flags.ok?(1)).to match_array([be_zero, be_zero])
          end
        end
      SPEC
      assert_equal true, [0, 0].all?(&:zero?)
      two_zero_match_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_two_zero_match, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", two_zero_match_row["status"]
      assert_equal "contain_zero_zero", two_zero_match_row["domain"]
      refute_equal "collection", two_zero_match_row["domain"]
      assert_equal [[0, 0]], two_zero_match_row["training_examples"].map { |row| row["observed"] }
      assert_equal 1, two_zero_match_row.fetch("candidates").size
      assert_equal false, two_zero_match_row["normative_approved"]

      spec_mixed_zero_lit = File.join(dir, "contain_exactly_mixed_zero_literal_spec.rb")
      File.write(spec_mixed_zero_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0, 0]
          end
        end
        RSpec.describe Flags do
          it "asserts a literal and a zero matcher" do
            expect(Flags.ok?(1)).to contain_exactly(0, be_zero)
          end
        end
      SPEC
      assert_equal true, [0, 0].include?(0) && [0, 0].any?(&:zero?)
      mixed_zero_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_zero_lit, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_zero_lit_row["status"]
      refute_equal "missing_example", mixed_zero_lit_row["status"]
      assert_equal "contain_literal_zero", mixed_zero_lit_row["domain"]
      refute_equal "contain_zero_zero", mixed_zero_lit_row["domain"]
      refute_equal "collection", mixed_zero_lit_row["domain"]
      assert_equal ["contain_literal_zero"], mixed_zero_lit_row["training_examples"].map { |row| row["parity"] }
      assert_equal [0], mixed_zero_lit_row["training_examples"].map { |row| row["literal"] }
      assert_equal [[0, 0]], mixed_zero_lit_row["training_examples"].map { |row| row["observed"] }
      assert_equal 1, mixed_zero_lit_row.fetch("candidates").size
      assert_equal false, mixed_zero_lit_row["normative_approved"]
      refute_equal [0, 0], mixed_zero_lit_row.dig("training_examples", 0, "output")

      spec_pos_zero = File.join(dir, "contain_exactly_pos_zero_spec.rb")
      File.write(spec_pos_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 0]
          end
        end
        RSpec.describe Flags do
          it "asserts one positive and one zero matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_positive, be_zero)
          end
        end
      SPEC
      assert_equal true, [1, 0].size == 2 && [1, 0].any?(&:positive?) && [1, 0].any?(&:zero?)
      pos_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_pos_zero, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", pos_zero_row["status"]
      refute_equal "missing_example", pos_zero_row["status"]
      assert_equal "contain_positive_zero", pos_zero_row["domain"]
      refute_equal "contain_zero_zero", pos_zero_row["domain"]
      refute_equal "contain_positive_positive", pos_zero_row["domain"]
      refute_equal "collection", pos_zero_row["domain"]
      assert_equal ["contain_positive_zero"], pos_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, 0]], pos_zero_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, 0]], pos_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, pos_zero_row["normative_approved"]
      refute_equal [1, 0], pos_zero_row.dig("training_examples", 0, "output")

      spec_pos_zero_rev = File.join(dir, "contain_exactly_pos_zero_reversed_spec.rb")
      File.write(spec_pos_zero_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts one zero and one positive matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_zero, be_positive)
          end
        end
      SPEC
      assert_equal true, [0, 1].any?(&:zero?) && [0, 1].any?(&:positive?)
      pos_zero_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_pos_zero_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", pos_zero_rev_row["status"]
      assert_equal "contain_positive_zero", pos_zero_rev_row["domain"]
      assert_equal [[0, 1]], pos_zero_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, pos_zero_rev_row["normative_approved"]
      refute_equal [0, 1], pos_zero_rev_row.dig("training_examples", 0, "output")

      spec_pos_zero_match = File.join(dir, "match_array_pos_zero_spec.rb")
      File.write(spec_pos_zero_match, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 0]
          end
        end
        RSpec.describe Flags do
          it "matches one positive and one zero matcher" do
            expect(Flags.ok?(1)).to match_array([be_positive, be_zero])
          end
        end
      SPEC
      assert_equal true, [1, 0].any?(&:positive?) && [1, 0].any?(&:zero?)
      pos_zero_match_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_pos_zero_match, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", pos_zero_match_row["status"]
      assert_equal "contain_positive_zero", pos_zero_match_row["domain"]
      refute_equal "collection", pos_zero_match_row["domain"]
      assert_equal [[1, 0]], pos_zero_match_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, pos_zero_match_row["normative_approved"]

      spec_zero_pos_zero = File.join(dir, "zero_contain_exactly_pos_zero_spec.rb")
      File.write(spec_zero_pos_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0, 0]
          end
        end
        RSpec.describe Flags do
          it "claims one positive and one zero matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_positive, be_zero)
          end
        end
      SPEC
      refute [0, 0].any?(&:positive?)
      zero_pos_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_zero_pos_zero, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", zero_pos_zero_row["status"]
      refute_equal "contain_positive_zero", zero_pos_zero_row["domain"]
      assert_equal "test_failed", zero_pos_zero_row["status"]
      assert_equal false, zero_pos_zero_row["normative_approved"]

      spec_mixed_pos_zero_lit = File.join(dir, "contain_exactly_mixed_positive_zero_literal_spec.rb")
      File.write(spec_mixed_pos_zero_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 0]
          end
        end
        RSpec.describe Flags do
          it "asserts a literal and a zero matcher" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_zero)
          end
        end
      SPEC
      assert_equal true, [1, 0].include?(1) && [1, 0].any?(&:zero?)
      mixed_pos_zero_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_pos_zero_lit, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_pos_zero_lit_row["status"]
      refute_equal "missing_example", mixed_pos_zero_lit_row["status"]
      assert_equal "contain_literal_zero", mixed_pos_zero_lit_row["domain"]
      refute_equal "contain_positive_zero", mixed_pos_zero_lit_row["domain"]
      refute_equal "collection", mixed_pos_zero_lit_row["domain"]
      assert_equal ["contain_literal_zero"], mixed_pos_zero_lit_row["training_examples"].map { |row| row["parity"] }
      assert_equal [1], mixed_pos_zero_lit_row["training_examples"].map { |row| row["literal"] }
      assert_equal [[1, 0]], mixed_pos_zero_lit_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, 0]], mixed_pos_zero_lit_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, mixed_pos_zero_lit_row["normative_approved"]
      refute_equal [1, 0], mixed_pos_zero_lit_row.dig("training_examples", 0, "output")

      spec_mixed_pos_zero_float = File.join(dir, "contain_exactly_mixed_positive_zero_float_spec.rb")
      File.write(spec_mixed_pos_zero_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 0.0]
          end
        end
        RSpec.describe Flags do
          it "asserts a literal and a zero matcher with a float zero" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_zero)
          end
        end
      SPEC
      assert_equal true, [1, 0.0].include?(1) && [1, 0.0].any?(&:zero?)
      mixed_pos_zero_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_pos_zero_float, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", mixed_pos_zero_float_row["status"]
      assert_equal "missing_example", mixed_pos_zero_float_row["status"]
      assert_equal false, mixed_pos_zero_float_row["normative_approved"]

      spec_mixed_pos_zero_not = File.join(dir, "not_contain_exactly_mixed_positive_zero_literal_spec.rb")
      File.write(spec_mixed_pos_zero_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 3]
          end
        end
        RSpec.describe Flags do
          it "rejects a literal and a zero matcher" do
            expect(Flags.ok?(1)).not_to contain_exactly(1, be_zero)
          end
        end
      SPEC
      assert_equal false, [1, 3].include?(1) && [1, 3].any?(&:zero?)
      mixed_pos_zero_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_pos_zero_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", mixed_pos_zero_not_row["status"]
      assert_equal "missing_example", mixed_pos_zero_not_row["status"]
      assert_equal false, mixed_pos_zero_not_row["normative_approved"]

      spec_neg_zero = File.join(dir, "contain_exactly_neg_zero_spec.rb")
      File.write(spec_neg_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1, 0]
          end
        end
        RSpec.describe Flags do
          it "asserts one negative and one zero matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_negative, be_zero)
          end
        end
      SPEC
      assert_equal true, [-1, 0].size == 2 && [-1, 0].any?(&:negative?) && [-1, 0].any?(&:zero?)
      neg_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_neg_zero, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", neg_zero_row["status"]
      refute_equal "missing_example", neg_zero_row["status"]
      assert_equal "contain_negative_zero", neg_zero_row["domain"]
      refute_equal "contain_positive_zero", neg_zero_row["domain"]
      refute_equal "contain_zero_zero", neg_zero_row["domain"]
      refute_equal "collection", neg_zero_row["domain"]
      assert_equal ["contain_negative_zero"], neg_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[-1, 0]], neg_zero_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[-1, 0]], neg_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, neg_zero_row["normative_approved"]
      refute_equal [-1, 0], neg_zero_row.dig("training_examples", 0, "output")

      spec_neg_zero_rev = File.join(dir, "contain_exactly_neg_zero_reversed_spec.rb")
      File.write(spec_neg_zero_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0, -1]
          end
        end
        RSpec.describe Flags do
          it "asserts one zero and one negative matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_zero, be_negative)
          end
        end
      SPEC
      assert_equal true, [0, -1].any?(&:zero?) && [0, -1].any?(&:negative?)
      neg_zero_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_neg_zero_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", neg_zero_rev_row["status"]
      assert_equal "contain_negative_zero", neg_zero_rev_row["domain"]
      assert_equal [[0, -1]], neg_zero_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, neg_zero_rev_row["normative_approved"]
      refute_equal [0, -1], neg_zero_rev_row.dig("training_examples", 0, "output")

      spec_neg_zero_match = File.join(dir, "match_array_neg_zero_spec.rb")
      File.write(spec_neg_zero_match, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1, 0]
          end
        end
        RSpec.describe Flags do
          it "matches one negative and one zero matcher" do
            expect(Flags.ok?(1)).to match_array([be_negative, be_zero])
          end
        end
      SPEC
      assert_equal true, [-1, 0].any?(&:negative?) && [-1, 0].any?(&:zero?)
      neg_zero_match_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_neg_zero_match, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", neg_zero_match_row["status"]
      assert_equal "contain_negative_zero", neg_zero_match_row["domain"]
      refute_equal "collection", neg_zero_match_row["domain"]
      assert_equal [[-1, 0]], neg_zero_match_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, neg_zero_match_row["normative_approved"]

      spec_zero_neg_zero = File.join(dir, "zero_contain_exactly_neg_zero_spec.rb")
      File.write(spec_zero_neg_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0, 0]
          end
        end
        RSpec.describe Flags do
          it "claims one negative and one zero matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_negative, be_zero)
          end
        end
      SPEC
      refute [0, 0].any?(&:negative?)
      zero_neg_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_zero_neg_zero, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", zero_neg_zero_row["status"]
      refute_equal "contain_negative_zero", zero_neg_zero_row["domain"]
      assert_equal "test_failed", zero_neg_zero_row["status"]
      assert_equal false, zero_neg_zero_row["normative_approved"]

      spec_mixed_neg_zero_lit = File.join(dir, "contain_exactly_mixed_negative_zero_literal_spec.rb")
      File.write(spec_mixed_neg_zero_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1, 0]
          end
        end
        RSpec.describe Flags do
          it "asserts a literal and a zero matcher" do
            expect(Flags.ok?(1)).to contain_exactly(-1, be_zero)
          end
        end
      SPEC
      assert_equal true, [-1, 0].include?(-1) && [-1, 0].any?(&:zero?)
      mixed_neg_zero_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_neg_zero_lit, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_neg_zero_lit_row["status"]
      refute_equal "missing_example", mixed_neg_zero_lit_row["status"]
      assert_equal "contain_literal_zero", mixed_neg_zero_lit_row["domain"]
      refute_equal "contain_negative_zero", mixed_neg_zero_lit_row["domain"]
      refute_equal "collection", mixed_neg_zero_lit_row["domain"]
      assert_equal ["contain_literal_zero"], mixed_neg_zero_lit_row["training_examples"].map { |row| row["parity"] }
      assert_equal [-1], mixed_neg_zero_lit_row["training_examples"].map { |row| row["literal"] }
      assert_equal [[-1, 0]], mixed_neg_zero_lit_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, mixed_neg_zero_lit_row["normative_approved"]
      refute_equal [-1, 0], mixed_neg_zero_lit_row.dig("training_examples", 0, "output")

      spec_even_zero = File.join(dir, "contain_exactly_even_zero_spec.rb")
      File.write(spec_even_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [2, 0]
          end
        end
        RSpec.describe Flags do
          it "asserts one even and one zero matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_even, be_zero)
          end
        end
      SPEC
      even_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_even_zero, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", even_zero_row["status"]
      refute_equal "missing_example", even_zero_row["status"]
      assert_equal "contain_even_zero", even_zero_row["domain"]
      refute_equal "contain_odd_zero", even_zero_row["domain"]
      refute_equal "contain_even_even", even_zero_row["domain"]
      refute_equal "contain_zero_zero", even_zero_row["domain"]
      refute_equal "collection", even_zero_row["domain"]
      assert_equal ["contain_even_zero"], even_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[2, 0]], even_zero_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[2, 0]], even_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, even_zero_row["normative_approved"]
      refute_equal [2, 0], even_zero_row.dig("training_examples", 0, "output")

      spec_even_zero_dup = File.join(dir, "contain_exactly_even_zero_dup_spec.rb")
      File.write(spec_even_zero_dup, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0, 0]
          end
        end
        RSpec.describe Flags do
          it "asserts two zeros for even and zero matchers" do
            expect(Flags.ok?(1)).to contain_exactly(be_even, be_zero)
          end
        end
      SPEC
      even_zero_dup_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_even_zero_dup, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", even_zero_dup_row["status"]
      assert_equal "contain_even_zero", even_zero_dup_row["domain"]
      refute_equal "contain_zero_zero", even_zero_dup_row["domain"]
      assert_equal [[0, 0]], even_zero_dup_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, even_zero_dup_row["normative_approved"]
      refute_equal [0, 0], even_zero_dup_row.dig("training_examples", 0, "output")

      spec_even_zero_rev = File.join(dir, "contain_exactly_even_zero_reversed_spec.rb")
      File.write(spec_even_zero_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0, 2]
          end
        end
        RSpec.describe Flags do
          it "asserts one zero and one even matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_zero, be_even)
          end
        end
      SPEC
      even_zero_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_even_zero_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", even_zero_rev_row["status"]
      assert_equal "contain_even_zero", even_zero_rev_row["domain"]
      assert_equal [[0, 2]], even_zero_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, even_zero_rev_row["normative_approved"]
      refute_equal [0, 2], even_zero_rev_row.dig("training_examples", 0, "output")

      spec_even_zero_match = File.join(dir, "match_array_even_zero_spec.rb")
      File.write(spec_even_zero_match, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [2, 0]
          end
        end
        RSpec.describe Flags do
          it "matches one even and one zero matcher" do
            expect(Flags.ok?(1)).to match_array([be_even, be_zero])
          end
        end
      SPEC
      even_zero_match_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_even_zero_match, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", even_zero_match_row["status"]
      assert_equal "contain_even_zero", even_zero_match_row["domain"]
      refute_equal "collection", even_zero_match_row["domain"]
      assert_equal [[2, 0]], even_zero_match_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, even_zero_match_row["normative_approved"]

      spec_odd_even_zero = File.join(dir, "odd_contain_exactly_even_zero_spec.rb")
      File.write(spec_odd_even_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 0]
          end
        end
        RSpec.describe Flags do
          it "claims one even and one zero matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_even, be_zero)
          end
        end
      SPEC
      odd_even_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_odd_even_zero, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", odd_even_zero_row["status"]
      refute_equal "contain_even_zero", odd_even_zero_row["domain"]
      assert_equal "test_failed", odd_even_zero_row["status"]
      assert_equal false, odd_even_zero_row["normative_approved"]

      spec_mixed_even_zero_lit = File.join(dir, "contain_exactly_mixed_even_zero_literal_spec.rb")
      File.write(spec_mixed_even_zero_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [2, 0]
          end
        end
        RSpec.describe Flags do
          it "asserts a literal and a zero matcher" do
            expect(Flags.ok?(1)).to contain_exactly(2, be_zero)
          end
        end
      SPEC
      mixed_even_zero_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_even_zero_lit, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_even_zero_lit_row["status"]
      refute_equal "missing_example", mixed_even_zero_lit_row["status"]
      assert_equal "contain_literal_zero", mixed_even_zero_lit_row["domain"]
      refute_equal "contain_even_zero", mixed_even_zero_lit_row["domain"]
      refute_equal "collection", mixed_even_zero_lit_row["domain"]
      assert_equal ["contain_literal_zero"], mixed_even_zero_lit_row["training_examples"].map { |row| row["parity"] }
      assert_equal [2], mixed_even_zero_lit_row["training_examples"].map { |row| row["literal"] }
      assert_equal [[2, 0]], mixed_even_zero_lit_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, mixed_even_zero_lit_row["normative_approved"]
      refute_equal [2, 0], mixed_even_zero_lit_row.dig("training_examples", 0, "output")

      spec_odd_zero = File.join(dir, "contain_exactly_odd_zero_spec.rb")
      File.write(spec_odd_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 0]
          end
        end
        RSpec.describe Flags do
          it "asserts one odd and one zero matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_odd, be_zero)
          end
        end
      SPEC
      assert_equal true, [1, 0].size == 2 && [1, 0].any?(&:odd?) && [1, 0].any?(&:zero?)
      odd_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_odd_zero, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", odd_zero_row["status"]
      refute_equal "missing_example", odd_zero_row["status"]
      assert_equal "contain_odd_zero", odd_zero_row["domain"]
      refute_equal "contain_negative_zero", odd_zero_row["domain"]
      refute_equal "contain_positive_zero", odd_zero_row["domain"]
      refute_equal "collection", odd_zero_row["domain"]
      assert_equal ["contain_odd_zero"], odd_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, 0]], odd_zero_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, 0]], odd_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, odd_zero_row["normative_approved"]
      refute_equal [1, 0], odd_zero_row.dig("training_examples", 0, "output")

      spec_odd_zero_rev = File.join(dir, "contain_exactly_odd_zero_reversed_spec.rb")
      File.write(spec_odd_zero_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0, -1]
          end
        end
        RSpec.describe Flags do
          it "asserts one zero and one odd matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_zero, be_odd)
          end
        end
      SPEC
      assert_equal true, [0, -1].any?(&:zero?) && [0, -1].any?(&:odd?)
      odd_zero_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_odd_zero_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", odd_zero_rev_row["status"]
      assert_equal "contain_odd_zero", odd_zero_rev_row["domain"]
      assert_equal [[0, -1]], odd_zero_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, odd_zero_rev_row["normative_approved"]
      refute_equal [0, -1], odd_zero_rev_row.dig("training_examples", 0, "output")

      spec_odd_zero_match = File.join(dir, "match_array_odd_zero_spec.rb")
      File.write(spec_odd_zero_match, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 0]
          end
        end
        RSpec.describe Flags do
          it "matches one odd and one zero matcher" do
            expect(Flags.ok?(1)).to match_array([be_odd, be_zero])
          end
        end
      SPEC
      assert_equal true, [1, 0].any?(&:odd?) && [1, 0].any?(&:zero?)
      odd_zero_match_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_odd_zero_match, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", odd_zero_match_row["status"]
      assert_equal "contain_odd_zero", odd_zero_match_row["domain"]
      refute_equal "collection", odd_zero_match_row["domain"]
      assert_equal [[1, 0]], odd_zero_match_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, odd_zero_match_row["normative_approved"]

      spec_zero_odd_zero = File.join(dir, "zero_contain_exactly_odd_zero_spec.rb")
      File.write(spec_zero_odd_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0, 0]
          end
        end
        RSpec.describe Flags do
          it "claims one odd and one zero matcher" do
            expect(Flags.ok?(1)).to contain_exactly(be_odd, be_zero)
          end
        end
      SPEC
      refute [0, 0].any?(&:odd?)
      zero_odd_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_zero_odd_zero, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", zero_odd_zero_row["status"]
      refute_equal "contain_odd_zero", zero_odd_zero_row["domain"]
      assert_equal "test_failed", zero_odd_zero_row["status"]
      assert_equal false, zero_odd_zero_row["normative_approved"]

      spec_mixed_odd_zero_lit = File.join(dir, "contain_exactly_mixed_odd_zero_literal_spec.rb")
      File.write(spec_mixed_odd_zero_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 0]
          end
        end
        RSpec.describe Flags do
          it "asserts a literal and a zero matcher" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_zero)
          end
        end
      SPEC
      assert_equal true, [1, 0].include?(1) && [1, 0].any?(&:zero?)
      mixed_odd_zero_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_odd_zero_lit, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_odd_zero_lit_row["status"]
      refute_equal "missing_example", mixed_odd_zero_lit_row["status"]
      assert_equal "contain_literal_zero", mixed_odd_zero_lit_row["domain"]
      refute_equal "contain_odd_zero", mixed_odd_zero_lit_row["domain"]
      refute_equal "collection", mixed_odd_zero_lit_row["domain"]
      assert_equal ["contain_literal_zero"], mixed_odd_zero_lit_row["training_examples"].map { |row| row["parity"] }
      assert_equal [1], mixed_odd_zero_lit_row["training_examples"].map { |row| row["literal"] }
      assert_equal [[1, 0]], mixed_odd_zero_lit_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, mixed_odd_zero_lit_row["normative_approved"]
      refute_equal [1, 0], mixed_odd_zero_lit_row.dig("training_examples", 0, "output")

      spec_mixed_odd_lit = File.join(dir, "contain_exactly_mixed_odd_literal_spec.rb")
      File.write(spec_mixed_odd_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 3]
          end
        end
        RSpec.describe Flags do
          it "asserts a literal and an odd matcher" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_odd)
          end
        end
      SPEC
      assert_equal true, [1, 3].include?(1) && 3.odd?
      mixed_odd_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_odd_lit, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_odd_lit_row["status"]
      refute_equal "missing_example", mixed_odd_lit_row["status"]
      assert_equal "contain_literal_odd", mixed_odd_lit_row["domain"]
      refute_equal "contain_odd_odd", mixed_odd_lit_row["domain"]
      refute_equal "collection", mixed_odd_lit_row["domain"]
      assert_equal ["contain_literal_odd"], mixed_odd_lit_row["training_examples"].map { |row| row["parity"] }
      assert_equal [1], mixed_odd_lit_row["training_examples"].map { |row| row["literal"] }
      assert_equal [[1, 3]], mixed_odd_lit_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, mixed_odd_lit_row["normative_approved"]
      refute_equal [1, 3], mixed_odd_lit_row.dig("training_examples", 0, "output")

      spec_mixed_odd_overlap = File.join(dir, "contain_exactly_mixed_odd_overlap_spec.rb")
      File.write(spec_mixed_odd_overlap, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts a duplicated odd literal" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_odd)
          end
        end
      SPEC
      mixed_odd_overlap_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_odd_overlap, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_odd_overlap_row["status"]
      assert_equal "contain_literal_odd", mixed_odd_overlap_row["domain"]
      assert_equal [[1, 1]], mixed_odd_overlap_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, mixed_odd_overlap_row["normative_approved"]

      spec_mixed_odd_float = File.join(dir, "contain_exactly_mixed_odd_float_spec.rb")
      File.write(spec_mixed_odd_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 1.0]
          end
        end
        RSpec.describe Flags do
          it "asserts a literal and an odd matcher with a float literal" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_odd)
          end
        end
      SPEC
      mixed_odd_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_odd_float, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", mixed_odd_float_row["status"]
      assert_equal "missing_example", mixed_odd_float_row["status"]
      assert_equal false, mixed_odd_float_row["normative_approved"]

      spec_mixed_odd_not = File.join(dir, "not_contain_exactly_mixed_odd_literal_spec.rb")
      File.write(spec_mixed_odd_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 2]
          end
        end
        RSpec.describe Flags do
          it "rejects a literal and an odd matcher" do
            expect(Flags.ok?(1)).not_to contain_exactly(1, be_odd)
          end
        end
      SPEC
      mixed_odd_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_odd_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", mixed_odd_not_row["status"]
      assert_equal "missing_example", mixed_odd_not_row["status"]
      assert_equal false, mixed_odd_not_row["normative_approved"]

      spec_mixed_even_odd_lit = File.join(dir, "contain_exactly_mixed_even_odd_literal_spec.rb")
      File.write(spec_mixed_even_odd_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [2, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts an even literal and an odd matcher" do
            expect(Flags.ok?(1)).to contain_exactly(2, be_odd)
          end
        end
      SPEC
      mixed_even_odd_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_even_odd_lit, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_even_odd_lit_row["status"]
      assert_equal "contain_literal_odd", mixed_even_odd_lit_row["domain"]
      assert_equal [2], mixed_even_odd_lit_row["training_examples"].map { |row| row["literal"] }
      assert_equal false, mixed_even_odd_lit_row["normative_approved"]

      spec_mixed_neg_odd_lit = File.join(dir, "contain_exactly_mixed_negative_odd_literal_spec.rb")
      File.write(spec_mixed_neg_odd_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1, 3]
          end
        end
        RSpec.describe Flags do
          it "asserts a negative literal and an odd matcher" do
            expect(Flags.ok?(1)).to contain_exactly(-1, be_odd)
          end
        end
      SPEC
      mixed_neg_odd_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_neg_odd_lit, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_neg_odd_lit_row["status"]
      assert_equal "contain_literal_odd", mixed_neg_odd_lit_row["domain"]
      assert_equal [-1], mixed_neg_odd_lit_row["training_examples"].map { |row| row["literal"] }
      assert_equal false, mixed_neg_odd_lit_row["normative_approved"]

      spec_mixed_pos_lit = File.join(dir, "contain_exactly_mixed_positive_literal_spec.rb")
      File.write(spec_mixed_pos_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 2]
          end
        end
        RSpec.describe Flags do
          it "asserts a literal and a positive matcher" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_positive)
          end
        end
      SPEC
      assert_equal true, [1, 2].include?(1) && 2.positive?
      mixed_pos_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_pos_lit, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_pos_lit_row["status"]
      refute_equal "missing_example", mixed_pos_lit_row["status"]
      assert_equal "contain_literal_positive", mixed_pos_lit_row["domain"]
      refute_equal "contain_positive_positive", mixed_pos_lit_row["domain"]
      refute_equal "collection", mixed_pos_lit_row["domain"]
      assert_equal ["contain_literal_positive"], mixed_pos_lit_row["training_examples"].map { |row| row["parity"] }
      assert_equal [1], mixed_pos_lit_row["training_examples"].map { |row| row["literal"] }
      assert_equal [[1, 2]], mixed_pos_lit_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, mixed_pos_lit_row["normative_approved"]
      refute_equal [1, 2], mixed_pos_lit_row.dig("training_examples", 0, "output")

      spec_mixed_pos_overlap = File.join(dir, "contain_exactly_mixed_positive_overlap_spec.rb")
      File.write(spec_mixed_pos_overlap, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts a duplicated positive literal" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_positive)
          end
        end
      SPEC
      mixed_pos_overlap_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_pos_overlap, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_pos_overlap_row["status"]
      assert_equal "contain_literal_positive", mixed_pos_overlap_row["domain"]
      assert_equal [[1, 1]], mixed_pos_overlap_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, mixed_pos_overlap_row["normative_approved"]

      spec_mixed_pos_float = File.join(dir, "contain_exactly_mixed_positive_float_spec.rb")
      File.write(spec_mixed_pos_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 2.0]
          end
        end
        RSpec.describe Flags do
          it "asserts a literal and a positive matcher with a float member" do
            expect(Flags.ok?(1)).to contain_exactly(1, be_positive)
          end
        end
      SPEC
      mixed_pos_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_pos_float, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", mixed_pos_float_row["status"]
      assert_equal "missing_example", mixed_pos_float_row["status"]
      assert_equal false, mixed_pos_float_row["normative_approved"]

      spec_mixed_pos_not = File.join(dir, "not_contain_exactly_mixed_positive_literal_spec.rb")
      File.write(spec_mixed_pos_not, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 0]
          end
        end
        RSpec.describe Flags do
          it "rejects a literal and a positive matcher" do
            expect(Flags.ok?(1)).not_to contain_exactly(1, be_positive)
          end
        end
      SPEC
      mixed_pos_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_pos_not, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", mixed_pos_not_row["status"]
      assert_equal "missing_example", mixed_pos_not_row["status"]
      assert_equal false, mixed_pos_not_row["normative_approved"]

      spec_mixed_zero_pos_lit = File.join(dir, "contain_exactly_mixed_zero_positive_literal_spec.rb")
      File.write(spec_mixed_zero_pos_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts a zero literal and a positive matcher" do
            expect(Flags.ok?(1)).to contain_exactly(0, be_positive)
          end
        end
      SPEC
      mixed_zero_pos_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_zero_pos_lit, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_zero_pos_lit_row["status"]
      assert_equal "contain_literal_positive", mixed_zero_pos_lit_row["domain"]
      assert_equal [0], mixed_zero_pos_lit_row["training_examples"].map { |row| row["literal"] }
      assert_equal false, mixed_zero_pos_lit_row["normative_approved"]

      spec_mixed_neg_pos_lit = File.join(dir, "contain_exactly_mixed_negative_positive_literal_spec.rb")
      File.write(spec_mixed_neg_pos_lit, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1, 2]
          end
        end
        RSpec.describe Flags do
          it "asserts a negative literal and a positive matcher" do
            expect(Flags.ok?(1)).to contain_exactly(-1, be_positive)
          end
        end
      SPEC
      mixed_neg_pos_lit_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_mixed_neg_pos_lit, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", mixed_neg_pos_lit_row["status"]
      assert_equal "contain_literal_positive", mixed_neg_pos_lit_row["domain"]
      assert_equal [-1], mixed_neg_pos_lit_row["training_examples"].map { |row| row["literal"] }
      assert_equal false, mixed_neg_pos_lit_row["normative_approved"]

      spec_be_nil = File.join(dir, "be_nil_spec.rb")
      File.write(spec_be_nil, <<~'SPEC')
        class Flags
          def self.ok?(code)
            nil
          end
        end
        RSpec.describe Flags do
          it "asserts nil only" do
            expect(Flags.ok?(1)).to be_nil
          end
        end
      SPEC
      be_nil_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_be_nil, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", be_nil_row["status"]
      refute_equal "missing_example", be_nil_row["status"]
      assert_equal "nil", be_nil_row["domain"]
      refute_equal "lookup", be_nil_row["domain"]
      assert_equal ["be_nil"], be_nil_row["training_examples"].map { |row| row["parity"] }
      assert_equal [nil], be_nil_row["training_examples"].map { |row| row["observed"] }
      refute_equal [nil], be_nil_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, be_nil_row["normative_approved"]
      refute_equal nil, be_nil_row.dig("training_examples", 0, "output")

      spec_false_be_nil = File.join(dir, "false_be_nil_spec.rb")
      File.write(spec_false_be_nil, <<~'SPEC')
        class Flags
          def self.ok?(code)
            false
          end
        end
        RSpec.describe Flags do
          it "claims nil" do
            expect(Flags.ok?(1)).to be_nil
          end
        end
      SPEC
      false_be_nil_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_false_be_nil, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", false_be_nil_row["status"]
      refute_equal "nil", false_be_nil_row["domain"]
      assert_equal "test_failed", false_be_nil_row["status"]
      assert_equal false, false_be_nil_row["normative_approved"]

      spec_not_be_nil = File.join(dir, "not_be_nil_spec.rb")
      File.write(spec_not_be_nil, <<~'SPEC')
        class Flags
          def self.ok?(code)
            false
          end
        end
        RSpec.describe Flags do
          it "asserts not nil" do
            expect(Flags.ok?(1)).not_to be_nil
          end
        end
      SPEC
      not_be_nil_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_be_nil, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_be_nil_row["status"]
      refute_equal "nil", not_be_nil_row["domain"]
      assert_equal "non_nil", not_be_nil_row["domain"]
      assert_equal "non_nil_predicate", not_be_nil_row["output_interpretation"]
      assert_equal [true], not_be_nil_row.dig("candidates", 0, "outputs")
      assert_equal [false], not_be_nil_row.fetch("training_examples").map { |row| row.fetch("observed") }
      assert_equal false, not_be_nil_row["normative_approved"]

      spec_truthy = File.join(dir, "be_truthy_unspecified_spec.rb")
      File.write(spec_truthy, <<~'SPEC')
        class Flags
          def self.ok?(code)
            1
          end
        end
        RSpec.describe Flags do
          it "asserts truthiness only" do
            expect(Flags.ok?(1)).to be_truthy
          end
        end
      SPEC
      truthy_unspecified_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_truthy, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", truthy_unspecified_row["status"]
      assert_equal "truthy", truthy_unspecified_row["domain"]
      refute_equal "nil", truthy_unspecified_row["domain"]
      refute_equal "non_nil", truthy_unspecified_row["domain"]
      assert_equal "truthy_predicate", truthy_unspecified_row["output_interpretation"]
      refute_equal 1, truthy_unspecified_row.dig("training_examples", 0, "output")
      assert_equal false, truthy_unspecified_row["normative_approved"]

      spec_be_falsey = File.join(dir, "be_falsey_spec.rb")
      File.write(spec_be_falsey, <<~'SPEC')
        class Flags
          def self.ok?(code)
            false
          end
        end
        RSpec.describe Flags do
          it "asserts falsey only" do
            expect(Flags.ok?(1)).to be_falsey
          end
        end
      SPEC
      be_falsey_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_be_falsey, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", be_falsey_row["status"]
      refute_equal "missing_example", be_falsey_row["status"]
      assert_equal "falsey", be_falsey_row["domain"]
      refute_equal "nil", be_falsey_row["domain"]
      refute_equal "lookup", be_falsey_row["domain"]
      assert_equal ["be_falsey"], be_falsey_row["training_examples"].map { |row| row["parity"] }
      assert_equal [false], be_falsey_row["training_examples"].map { |row| row["observed"] }
      refute_equal [false], be_falsey_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, be_falsey_row["normative_approved"]
      refute_equal false, be_falsey_row.dig("training_examples", 0, "output")

      spec_nil_falsey = File.join(dir, "nil_be_falsey_spec.rb")
      File.write(spec_nil_falsey, <<~'SPEC')
        class Flags
          def self.ok?(code)
            nil
          end
        end
        RSpec.describe Flags do
          it "asserts falsey for nil" do
            expect(Flags.ok?(1)).to be_falsey
          end
        end
      SPEC
      nil_falsey_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_nil_falsey, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", nil_falsey_row["status"]
      assert_equal "falsey", nil_falsey_row["domain"]
      refute_equal "nil", nil_falsey_row["domain"]
      assert_equal [nil], nil_falsey_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, nil_falsey_row["normative_approved"]
      refute_equal nil, nil_falsey_row.dig("training_examples", 0, "output")

      spec_zero_falsey = File.join(dir, "zero_be_falsey_spec.rb")
      File.write(spec_zero_falsey, <<~'SPEC')
        class Flags
          def self.ok?(code)
            0
          end
        end
        RSpec.describe Flags do
          it "claims falsey for zero" do
            expect(Flags.ok?(1)).to be_falsey
          end
        end
      SPEC
      zero_falsey_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_zero_falsey, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", zero_falsey_row["status"]
      refute_equal "falsey", zero_falsey_row["domain"]
      assert_equal "test_failed", zero_falsey_row["status"]
      assert_equal false, zero_falsey_row["normative_approved"]

      spec_not_falsey = File.join(dir, "not_be_falsey_spec.rb")
      File.write(spec_not_falsey, <<~'SPEC')
        class Flags
          def self.ok?(code)
            1
          end
        end
        RSpec.describe Flags do
          it "asserts not falsey" do
            expect(Flags.ok?(1)).not_to be_falsey
          end
        end
      SPEC
      not_falsey_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_falsey, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_falsey_row["status"]
      assert_equal "truthy", not_falsey_row["domain"]
      refute_equal "falsey", not_falsey_row["domain"]
      assert_equal "truthy_predicate", not_falsey_row["output_interpretation"]
      refute_equal 1, not_falsey_row.dig("training_examples", 0, "output")
      assert_equal false, not_falsey_row["normative_approved"]

      spec_match_array = File.join(dir, "match_array_matcher_spec.rb")
      File.write(spec_match_array, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [2, 1]
          end
        end
        RSpec.describe Flags do
          it "asserts one odd and one even matcher" do
            expect(Flags.ok?(1)).to match_array([be_odd, be_even])
          end
        end
      SPEC
      assert_equal true, [2, 1].size == 2 && [2, 1].any?(&:odd?) && [2, 1].any?(&:even?)
      match_array_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_match_array, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", match_array_row["status"]
      assert_equal "contain_odd_even", match_array_row["domain"]
      refute_equal "collection", match_array_row["domain"]
      assert_equal ["contain_odd_even"], match_array_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[2, 1]], match_array_row["training_examples"].map { |row| row["observed"] }
      refute_equal [2, 1], match_array_row.dig("training_examples", 0, "output")
      assert_equal false, match_array_row["normative_approved"]

      spec_match_array_dup = File.join(dir, "match_array_two_odds_spec.rb")
      File.write(spec_match_array_dup, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 3]
          end
        end
        RSpec.describe Flags do
          it "asserts two odd matchers" do
            expect(Flags.ok?(1)).to match_array([be_odd, be_odd])
          end
        end
      SPEC
      assert_equal true, [1, 3].all?(&:odd?)
      match_array_dup_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_match_array_dup, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", match_array_dup_row["status"]
      assert_equal "contain_odd_odd", match_array_dup_row["domain"]
      refute_equal "contain_odd_even", match_array_dup_row["domain"]
      assert_equal ["contain_odd_odd"], match_array_dup_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, 3]], match_array_dup_row["training_examples"].map { |row| row["observed"] }
      refute_equal [1, 3], match_array_dup_row.dig("training_examples", 0, "output")
      assert_equal false, match_array_dup_row["normative_approved"]

      spec_exclude = File.join(dir, "exclude_spec.rb")
      File.write(spec_exclude, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 3]
          end
        end
        RSpec.describe Flags do
          it "asserts two is absent" do
            expect(Flags.ok?(1)).not_to include(2)
          end
        end
      SPEC
      refute_equal true, [1, 3].include?(2)
      assert_equal true, [1, 3].include?(1)
      exclude_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_exclude, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", exclude_row["status"]
      refute_equal "missing_example", exclude_row["status"]
      assert_equal "exclude", exclude_row["domain"]
      refute_equal "lookup", exclude_row["domain"]
      refute_equal "include", exclude_row["domain"]
      assert_equal [[2]], exclude_row["training_examples"].map { |row| row["excluded"] }
      assert_equal [[1, 3]], exclude_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, 3]], exclude_row["training_examples"].map { |row| row["excluded"] }
      assert_equal false, exclude_row["normative_approved"]
      refute_equal [1, 3], exclude_row.dig("training_examples", 0, "output")

      spec_exclude_failed = File.join(dir, "exclude_failed_spec.rb")
      File.write(spec_exclude_failed, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 3]
          end
        end
        RSpec.describe Flags do
          it "claims one is absent" do
            expect(Flags.ok?(1)).not_to include(1)
          end
        end
      SPEC
      refute_equal false, [1, 3].include?(1)
      exclude_failed_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_exclude_failed, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", exclude_failed_row["status"]
      assert_equal "test_failed", exclude_failed_row["status"]
      assert_empty exclude_failed_row["training_examples"]
      assert_equal false, exclude_failed_row["normative_approved"]

      spec_hash_not = File.join(dir, "hash_not_include_spec.rb")
      File.write(spec_hash_not, <<~'SPEC')
        class Flags
          def self.ok?(code) = { a: 1 }
        end
        RSpec.describe Flags do
          it "asserts a missing key is absent" do
            expect(Flags.ok?(1)).not_to include(:z)
          end
        end
      SPEC
      refute_equal true, { a: 1 }.include?(:z)
      hash_not_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_hash_not, "rspec", "Flags", "ok?")
      tagged_z = { "type" => "symbol", "name" => "z" }
      observed_hash_not = { "type" => "hash", "entries" => [{ "key" => { "type" => "symbol", "name" => "a" }, "value" => 1 }] }
      assert_equal "candidates_generated", hash_not_row["status"]
      refute_equal "missing_example", hash_not_row["status"]
      assert_equal "hash_keys", hash_not_row["domain"]
      refute_equal "exclude", hash_not_row["domain"]
      refute_equal "lookup", hash_not_row["domain"]
      assert_equal [[tagged_z]], hash_not_row["training_examples"].map { |row| row["excluded_keys"] }
      assert_equal [observed_hash_not], hash_not_row["training_examples"].map { |row| row["observed"] }
      refute_equal [observed_hash_not], hash_not_row["training_examples"].map { |row| row["excluded_keys"] }
      assert_equal false, hash_not_row["normative_approved"]
      refute_equal({ "a" => 1 }, hash_not_row.dig("training_examples", 0, "output"))

      spec_not_odd = File.join(dir, "not_include_odd_spec.rb")
      File.write(spec_not_odd, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [2, 4]
          end
        end
        RSpec.describe Flags do
          it "asserts no odd members" do
            expect(Flags.ok?(1)).not_to include(be_odd)
          end
        end
      SPEC
      refute_equal true, [2, 4].any?(&:odd?)
      assert_equal true, [1, 3].any?(&:odd?)
      not_odd_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_odd, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_odd_row["status"]
      refute_equal "missing_example", not_odd_row["status"]
      assert_equal "exclude_odd", not_odd_row["domain"]
      refute_equal "include_odd", not_odd_row["domain"]
      refute_equal "lookup", not_odd_row["domain"]
      assert_equal ["no_odd"], not_odd_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[2, 4]], not_odd_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[2, 4]], not_odd_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, not_odd_row["normative_approved"]
      refute_equal [2, 4], not_odd_row.dig("training_examples", 0, "output")

      spec_not_odd_even = File.join(dir, "not_include_odd_even_spec.rb")
      File.write(spec_not_odd_even, <<~'SPEC')
        class Flags
          def self.ok?(code)
            []
          end
        end
        RSpec.describe Flags do
          it "rejects odd and even integer members" do
            expect(Flags.ok?(1)).not_to include(be_odd, be_even)
          end
        end
      SPEC
      not_odd_even_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_odd_even, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_odd_even_row["status"]
      refute_equal "missing_example", not_odd_even_row["status"]
      assert_equal "exclude_odd_even", not_odd_even_row["domain"]
      refute_equal "exclude_odd", not_odd_even_row["domain"]
      refute_equal "include_odd_even", not_odd_even_row["domain"]
      assert_equal ["no_odd_even"], not_odd_even_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[]], not_odd_even_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[]], not_odd_even_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, not_odd_even_row["normative_approved"]
      refute_equal [], not_odd_even_row.dig("training_examples", 0, "output")

      spec_not_odd_even_nil = File.join(dir, "not_include_odd_even_nil_spec.rb")
      File.write(spec_not_odd_even_nil, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [nil]
          end
        end
        RSpec.describe Flags do
          it "allows a nil member" do
            expect(Flags.ok?(1)).not_to include(be_odd, be_even)
          end
        end
      SPEC
      not_odd_even_nil_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_odd_even_nil, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_odd_even_nil_row["status"]
      assert_equal "exclude_odd_even", not_odd_even_nil_row["domain"]
      assert_equal [[nil]], not_odd_even_nil_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, not_odd_even_nil_row["normative_approved"]
      refute_equal [nil], not_odd_even_nil_row.dig("training_examples", 0, "output")

      spec_odd_not_odd_even = File.join(dir, "odd_not_include_odd_even_spec.rb")
      File.write(spec_odd_not_odd_even, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1]
          end
        end
        RSpec.describe Flags do
          it "claims no odd or even integer members" do
            expect(Flags.ok?(1)).not_to include(be_odd, be_even)
          end
        end
      SPEC
      odd_not_odd_even_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_odd_not_odd_even, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", odd_not_odd_even_row["status"]
      refute_equal "exclude_odd_even", odd_not_odd_even_row["domain"]
      assert_equal "test_failed", odd_not_odd_even_row["status"]
      assert_equal false, odd_not_odd_even_row["normative_approved"]

      spec_not_pos_neg = File.join(dir, "not_include_pos_neg_spec.rb")
      File.write(spec_not_pos_neg, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0]
          end
        end
        RSpec.describe Flags do
          it "rejects positive and negative members" do
            expect(Flags.ok?(1)).not_to include(be_positive, be_negative)
          end
        end
      SPEC
      not_pos_neg_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_pos_neg, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_pos_neg_row["status"]
      refute_equal "missing_example", not_pos_neg_row["status"]
      assert_equal "exclude_positive_negative", not_pos_neg_row["domain"]
      refute_equal "exclude_positive", not_pos_neg_row["domain"]
      refute_equal "exclude_odd_even", not_pos_neg_row["domain"]
      assert_equal ["no_positive_negative"], not_pos_neg_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[0]], not_pos_neg_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[0]], not_pos_neg_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, not_pos_neg_row["normative_approved"]
      refute_equal [0], not_pos_neg_row.dig("training_examples", 0, "output")

      spec_not_pos_neg_empty = File.join(dir, "not_include_pos_neg_empty_spec.rb")
      File.write(spec_not_pos_neg_empty, <<~'SPEC')
        class Flags
          def self.ok?(code)
            []
          end
        end
        RSpec.describe Flags do
          it "allows an empty array" do
            expect(Flags.ok?(1)).not_to include(be_negative, be_positive)
          end
        end
      SPEC
      not_pos_neg_empty_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_pos_neg_empty, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_pos_neg_empty_row["status"]
      assert_equal "exclude_positive_negative", not_pos_neg_empty_row["domain"]
      assert_equal [[]], not_pos_neg_empty_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, not_pos_neg_empty_row["normative_approved"]
      refute_equal [], not_pos_neg_empty_row.dig("training_examples", 0, "output")

      spec_pos_not_pos_neg = File.join(dir, "pos_not_include_pos_neg_spec.rb")
      File.write(spec_pos_not_pos_neg, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1]
          end
        end
        RSpec.describe Flags do
          it "claims no positive or negative members" do
            expect(Flags.ok?(1)).not_to include(be_positive, be_negative)
          end
        end
      SPEC
      pos_not_pos_neg_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_pos_not_pos_neg, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", pos_not_pos_neg_row["status"]
      refute_equal "exclude_positive_negative", pos_not_pos_neg_row["domain"]
      assert_equal "test_failed", pos_not_pos_neg_row["status"]
      assert_equal false, pos_not_pos_neg_row["normative_approved"]

      spec_not_even_zero = File.join(dir, "not_include_even_zero_spec.rb")
      File.write(spec_not_even_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1]
          end
        end
        RSpec.describe Flags do
          it "rejects even and zero members" do
            expect(Flags.ok?(1)).not_to include(be_even, be_zero)
          end
        end
      SPEC
      not_even_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_even_zero, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_even_zero_row["status"]
      refute_equal "missing_example", not_even_zero_row["status"]
      assert_equal "exclude_even_zero", not_even_zero_row["domain"]
      refute_equal "exclude_even", not_even_zero_row["domain"]
      refute_equal "exclude_zero", not_even_zero_row["domain"]
      refute_equal "exclude_odd_even", not_even_zero_row["domain"]
      refute_equal "exclude_positive_negative", not_even_zero_row["domain"]
      assert_equal ["no_even_zero"], not_even_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1]], not_even_zero_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1]], not_even_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, not_even_zero_row["normative_approved"]
      refute_equal [1], not_even_zero_row.dig("training_examples", 0, "output")

      spec_not_even_zero_empty = File.join(dir, "not_include_even_zero_empty_spec.rb")
      File.write(spec_not_even_zero_empty, <<~'SPEC')
        class Flags
          def self.ok?(code)
            []
          end
        end
        RSpec.describe Flags do
          it "allows an empty array" do
            expect(Flags.ok?(1)).not_to include(be_zero, be_even)
          end
        end
      SPEC
      not_even_zero_empty_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_even_zero_empty, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_even_zero_empty_row["status"]
      assert_equal "exclude_even_zero", not_even_zero_empty_row["domain"]
      assert_equal [[]], not_even_zero_empty_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, not_even_zero_empty_row["normative_approved"]
      refute_equal [], not_even_zero_empty_row.dig("training_examples", 0, "output")

      spec_not_even_zero_float = File.join(dir, "not_include_even_zero_float_spec.rb")
      File.write(spec_not_even_zero_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [2.0]
          end
        end
        RSpec.describe Flags do
          it "allows a nonzero float member" do
            expect(Flags.ok?(1)).not_to include(be_even, be_zero)
          end
        end
      SPEC
      not_even_zero_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_even_zero_float, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_even_zero_float_row["status"]
      assert_equal "exclude_even_zero", not_even_zero_float_row["domain"]
      assert_equal [[2.0]], not_even_zero_float_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, not_even_zero_float_row["normative_approved"]
      refute_equal [2.0], not_even_zero_float_row.dig("training_examples", 0, "output")

      spec_zero_not_even_zero = File.join(dir, "zero_not_include_even_zero_spec.rb")
      File.write(spec_zero_not_even_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0]
          end
        end
        RSpec.describe Flags do
          it "claims no even or zero members" do
            expect(Flags.ok?(1)).not_to include(be_even, be_zero)
          end
        end
      SPEC
      zero_not_even_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_zero_not_even_zero, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", zero_not_even_zero_row["status"]
      refute_equal "exclude_even_zero", zero_not_even_zero_row["domain"]
      assert_equal "test_failed", zero_not_even_zero_row["status"]
      assert_equal false, zero_not_even_zero_row["normative_approved"]

      spec_even_not_even_zero = File.join(dir, "even_not_include_even_zero_spec.rb")
      File.write(spec_even_not_even_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [2]
          end
        end
        RSpec.describe Flags do
          it "claims no even or zero members on an even array" do
            expect(Flags.ok?(1)).not_to include(be_even, be_zero)
          end
        end
      SPEC
      even_not_even_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_even_not_even_zero, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", even_not_even_zero_row["status"]
      refute_equal "exclude_even_zero", even_not_even_zero_row["domain"]
      assert_equal "test_failed", even_not_even_zero_row["status"]
      assert_equal false, even_not_even_zero_row["normative_approved"]

      spec_not_odd_zero = File.join(dir, "not_include_odd_zero_spec.rb")
      File.write(spec_not_odd_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [2]
          end
        end
        RSpec.describe Flags do
          it "rejects odd and zero members" do
            expect(Flags.ok?(1)).not_to include(be_odd, be_zero)
          end
        end
      SPEC
      not_odd_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_odd_zero, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_odd_zero_row["status"]
      refute_equal "missing_example", not_odd_zero_row["status"]
      assert_equal "exclude_odd_zero", not_odd_zero_row["domain"]
      refute_equal "exclude_odd", not_odd_zero_row["domain"]
      refute_equal "exclude_zero", not_odd_zero_row["domain"]
      refute_equal "exclude_even_zero", not_odd_zero_row["domain"]
      refute_equal "exclude_odd_even", not_odd_zero_row["domain"]
      assert_equal ["no_odd_zero"], not_odd_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[2]], not_odd_zero_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[2]], not_odd_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, not_odd_zero_row["normative_approved"]
      refute_equal [2], not_odd_zero_row.dig("training_examples", 0, "output")

      spec_not_odd_zero_empty = File.join(dir, "not_include_odd_zero_empty_spec.rb")
      File.write(spec_not_odd_zero_empty, <<~'SPEC')
        class Flags
          def self.ok?(code)
            []
          end
        end
        RSpec.describe Flags do
          it "allows an empty array" do
            expect(Flags.ok?(1)).not_to include(be_zero, be_odd)
          end
        end
      SPEC
      not_odd_zero_empty_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_odd_zero_empty, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_odd_zero_empty_row["status"]
      assert_equal "exclude_odd_zero", not_odd_zero_empty_row["domain"]
      assert_equal [[]], not_odd_zero_empty_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, not_odd_zero_empty_row["normative_approved"]
      refute_equal [], not_odd_zero_empty_row.dig("training_examples", 0, "output")

      spec_not_odd_zero_float = File.join(dir, "not_include_odd_zero_float_spec.rb")
      File.write(spec_not_odd_zero_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1.0]
          end
        end
        RSpec.describe Flags do
          it "allows a nonzero float member" do
            expect(Flags.ok?(1)).not_to include(be_odd, be_zero)
          end
        end
      SPEC
      not_odd_zero_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_odd_zero_float, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_odd_zero_float_row["status"]
      assert_equal "exclude_odd_zero", not_odd_zero_float_row["domain"]
      assert_equal [[1.0]], not_odd_zero_float_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, not_odd_zero_float_row["normative_approved"]
      refute_equal [1.0], not_odd_zero_float_row.dig("training_examples", 0, "output")

      spec_zero_not_odd_zero = File.join(dir, "zero_not_include_odd_zero_spec.rb")
      File.write(spec_zero_not_odd_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0]
          end
        end
        RSpec.describe Flags do
          it "claims no odd or zero members" do
            expect(Flags.ok?(1)).not_to include(be_odd, be_zero)
          end
        end
      SPEC
      zero_not_odd_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_zero_not_odd_zero, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", zero_not_odd_zero_row["status"]
      refute_equal "exclude_odd_zero", zero_not_odd_zero_row["domain"]
      assert_equal "test_failed", zero_not_odd_zero_row["status"]
      assert_equal false, zero_not_odd_zero_row["normative_approved"]

      spec_odd_not_odd_zero = File.join(dir, "odd_not_include_odd_zero_spec.rb")
      File.write(spec_odd_not_odd_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1]
          end
        end
        RSpec.describe Flags do
          it "claims no odd or zero members on an odd array" do
            expect(Flags.ok?(1)).not_to include(be_odd, be_zero)
          end
        end
      SPEC
      odd_not_odd_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_odd_not_odd_zero, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", odd_not_odd_zero_row["status"]
      refute_equal "exclude_odd_zero", odd_not_odd_zero_row["domain"]
      assert_equal "test_failed", odd_not_odd_zero_row["status"]
      assert_equal false, odd_not_odd_zero_row["normative_approved"]

      spec_not_pos_zero = File.join(dir, "not_include_pos_zero_spec.rb")
      File.write(spec_not_pos_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1]
          end
        end
        RSpec.describe Flags do
          it "rejects positive and zero members" do
            expect(Flags.ok?(1)).not_to include(be_positive, be_zero)
          end
        end
      SPEC
      not_pos_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_pos_zero, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_pos_zero_row["status"]
      refute_equal "missing_example", not_pos_zero_row["status"]
      assert_equal "exclude_positive_zero", not_pos_zero_row["domain"]
      refute_equal "exclude_positive", not_pos_zero_row["domain"]
      refute_equal "exclude_zero", not_pos_zero_row["domain"]
      refute_equal "exclude_odd_zero", not_pos_zero_row["domain"]
      refute_equal "exclude_positive_negative", not_pos_zero_row["domain"]
      assert_equal ["no_positive_zero"], not_pos_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[-1]], not_pos_zero_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[-1]], not_pos_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, not_pos_zero_row["normative_approved"]
      refute_equal [-1], not_pos_zero_row.dig("training_examples", 0, "output")

      spec_not_pos_zero_empty = File.join(dir, "not_include_pos_zero_empty_spec.rb")
      File.write(spec_not_pos_zero_empty, <<~'SPEC')
        class Flags
          def self.ok?(code)
            []
          end
        end
        RSpec.describe Flags do
          it "allows an empty array" do
            expect(Flags.ok?(1)).not_to include(be_zero, be_positive)
          end
        end
      SPEC
      not_pos_zero_empty_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_pos_zero_empty, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_pos_zero_empty_row["status"]
      assert_equal "exclude_positive_zero", not_pos_zero_empty_row["domain"]
      assert_equal [[]], not_pos_zero_empty_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, not_pos_zero_empty_row["normative_approved"]
      refute_equal [], not_pos_zero_empty_row.dig("training_examples", 0, "output")

      spec_not_pos_zero_float = File.join(dir, "not_include_pos_zero_float_spec.rb")
      File.write(spec_not_pos_zero_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1.0]
          end
        end
        RSpec.describe Flags do
          it "allows a negative float member" do
            expect(Flags.ok?(1)).not_to include(be_positive, be_zero)
          end
        end
      SPEC
      not_pos_zero_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_pos_zero_float, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_pos_zero_float_row["status"]
      assert_equal "exclude_positive_zero", not_pos_zero_float_row["domain"]
      assert_equal [[-1.0]], not_pos_zero_float_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, not_pos_zero_float_row["normative_approved"]
      refute_equal [-1.0], not_pos_zero_float_row.dig("training_examples", 0, "output")

      spec_zero_not_pos_zero = File.join(dir, "zero_not_include_pos_zero_spec.rb")
      File.write(spec_zero_not_pos_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0]
          end
        end
        RSpec.describe Flags do
          it "claims no positive or zero members" do
            expect(Flags.ok?(1)).not_to include(be_positive, be_zero)
          end
        end
      SPEC
      zero_not_pos_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_zero_not_pos_zero, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", zero_not_pos_zero_row["status"]
      refute_equal "exclude_positive_zero", zero_not_pos_zero_row["domain"]
      assert_equal "test_failed", zero_not_pos_zero_row["status"]
      assert_equal false, zero_not_pos_zero_row["normative_approved"]

      spec_pos_not_pos_zero = File.join(dir, "pos_not_include_pos_zero_spec.rb")
      File.write(spec_pos_not_pos_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1]
          end
        end
        RSpec.describe Flags do
          it "claims no positive or zero members on a positive array" do
            expect(Flags.ok?(1)).not_to include(be_positive, be_zero)
          end
        end
      SPEC
      pos_not_pos_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_pos_not_pos_zero, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", pos_not_pos_zero_row["status"]
      refute_equal "exclude_positive_zero", pos_not_pos_zero_row["domain"]
      assert_equal "test_failed", pos_not_pos_zero_row["status"]
      assert_equal false, pos_not_pos_zero_row["normative_approved"]

      spec_not_neg_zero = File.join(dir, "not_include_neg_zero_spec.rb")
      File.write(spec_not_neg_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1]
          end
        end
        RSpec.describe Flags do
          it "rejects negative and zero members" do
            expect(Flags.ok?(1)).not_to include(be_negative, be_zero)
          end
        end
      SPEC
      not_neg_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_neg_zero, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_neg_zero_row["status"]
      refute_equal "missing_example", not_neg_zero_row["status"]
      assert_equal "exclude_negative_zero", not_neg_zero_row["domain"]
      refute_equal "exclude_negative", not_neg_zero_row["domain"]
      refute_equal "exclude_zero", not_neg_zero_row["domain"]
      refute_equal "exclude_positive_zero", not_neg_zero_row["domain"]
      refute_equal "exclude_positive_negative", not_neg_zero_row["domain"]
      assert_equal ["no_negative_zero"], not_neg_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1]], not_neg_zero_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1]], not_neg_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, not_neg_zero_row["normative_approved"]
      refute_equal [1], not_neg_zero_row.dig("training_examples", 0, "output")

      spec_not_neg_zero_empty = File.join(dir, "not_include_neg_zero_empty_spec.rb")
      File.write(spec_not_neg_zero_empty, <<~'SPEC')
        class Flags
          def self.ok?(code)
            []
          end
        end
        RSpec.describe Flags do
          it "allows an empty array" do
            expect(Flags.ok?(1)).not_to include(be_zero, be_negative)
          end
        end
      SPEC
      not_neg_zero_empty_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_neg_zero_empty, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_neg_zero_empty_row["status"]
      assert_equal "exclude_negative_zero", not_neg_zero_empty_row["domain"]
      assert_equal [[]], not_neg_zero_empty_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, not_neg_zero_empty_row["normative_approved"]
      refute_equal [], not_neg_zero_empty_row.dig("training_examples", 0, "output")

      spec_not_neg_zero_float = File.join(dir, "not_include_neg_zero_float_spec.rb")
      File.write(spec_not_neg_zero_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1.0]
          end
        end
        RSpec.describe Flags do
          it "allows a positive float member" do
            expect(Flags.ok?(1)).not_to include(be_negative, be_zero)
          end
        end
      SPEC
      not_neg_zero_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_neg_zero_float, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_neg_zero_float_row["status"]
      assert_equal "exclude_negative_zero", not_neg_zero_float_row["domain"]
      assert_equal [[1.0]], not_neg_zero_float_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, not_neg_zero_float_row["normative_approved"]
      refute_equal [1.0], not_neg_zero_float_row.dig("training_examples", 0, "output")

      spec_zero_not_neg_zero = File.join(dir, "zero_not_include_neg_zero_spec.rb")
      File.write(spec_zero_not_neg_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0]
          end
        end
        RSpec.describe Flags do
          it "claims no negative or zero members" do
            expect(Flags.ok?(1)).not_to include(be_negative, be_zero)
          end
        end
      SPEC
      zero_not_neg_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_zero_not_neg_zero, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", zero_not_neg_zero_row["status"]
      refute_equal "exclude_negative_zero", zero_not_neg_zero_row["domain"]
      assert_equal "test_failed", zero_not_neg_zero_row["status"]
      assert_equal false, zero_not_neg_zero_row["normative_approved"]

      spec_neg_not_neg_zero = File.join(dir, "neg_not_include_neg_zero_spec.rb")
      File.write(spec_neg_not_neg_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1]
          end
        end
        RSpec.describe Flags do
          it "claims no negative or zero members on a negative array" do
            expect(Flags.ok?(1)).not_to include(be_negative, be_zero)
          end
        end
      SPEC
      neg_not_neg_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_neg_not_neg_zero, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", neg_not_neg_zero_row["status"]
      refute_equal "exclude_negative_zero", neg_not_neg_zero_row["domain"]
      assert_equal "test_failed", neg_not_neg_zero_row["status"]
      assert_equal false, neg_not_neg_zero_row["normative_approved"]

      spec_not_odd_pos = File.join(dir, "not_include_odd_pos_spec.rb")
      File.write(spec_not_odd_pos, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-2]
          end
        end
        RSpec.describe Flags do
          it "rejects odd and positive members" do
            expect(Flags.ok?(1)).not_to include(be_odd, be_positive)
          end
        end
      SPEC
      not_odd_pos_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_odd_pos, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_odd_pos_row["status"]
      refute_equal "missing_example", not_odd_pos_row["status"]
      assert_equal "exclude_odd_positive", not_odd_pos_row["domain"]
      refute_equal "exclude_odd", not_odd_pos_row["domain"]
      refute_equal "exclude_positive", not_odd_pos_row["domain"]
      refute_equal "exclude_negative_zero", not_odd_pos_row["domain"]
      refute_equal "exclude_odd_even", not_odd_pos_row["domain"]
      assert_equal ["no_odd_positive"], not_odd_pos_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[-2]], not_odd_pos_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[-2]], not_odd_pos_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, not_odd_pos_row["normative_approved"]
      refute_equal [-2], not_odd_pos_row.dig("training_examples", 0, "output")

      spec_not_odd_pos_empty = File.join(dir, "not_include_odd_pos_empty_spec.rb")
      File.write(spec_not_odd_pos_empty, <<~'SPEC')
        class Flags
          def self.ok?(code)
            []
          end
        end
        RSpec.describe Flags do
          it "allows an empty array" do
            expect(Flags.ok?(1)).not_to include(be_positive, be_odd)
          end
        end
      SPEC
      not_odd_pos_empty_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_odd_pos_empty, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_odd_pos_empty_row["status"]
      assert_equal "exclude_odd_positive", not_odd_pos_empty_row["domain"]
      assert_equal [[]], not_odd_pos_empty_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, not_odd_pos_empty_row["normative_approved"]
      refute_equal [], not_odd_pos_empty_row.dig("training_examples", 0, "output")

      spec_not_odd_pos_float = File.join(dir, "not_include_odd_pos_float_spec.rb")
      File.write(spec_not_odd_pos_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1.0]
          end
        end
        RSpec.describe Flags do
          it "allows a negative float member" do
            expect(Flags.ok?(1)).not_to include(be_odd, be_positive)
          end
        end
      SPEC
      not_odd_pos_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_odd_pos_float, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_odd_pos_float_row["status"]
      assert_equal "exclude_odd_positive", not_odd_pos_float_row["domain"]
      assert_equal [[-1.0]], not_odd_pos_float_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, not_odd_pos_float_row["normative_approved"]
      refute_equal [-1.0], not_odd_pos_float_row.dig("training_examples", 0, "output")

      spec_odd_not_odd_pos = File.join(dir, "odd_not_include_odd_pos_spec.rb")
      File.write(spec_odd_not_odd_pos, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1]
          end
        end
        RSpec.describe Flags do
          it "claims no odd or positive members" do
            expect(Flags.ok?(1)).not_to include(be_odd, be_positive)
          end
        end
      SPEC
      odd_not_odd_pos_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_odd_not_odd_pos, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", odd_not_odd_pos_row["status"]
      refute_equal "exclude_odd_positive", odd_not_odd_pos_row["domain"]
      assert_equal "test_failed", odd_not_odd_pos_row["status"]
      assert_equal false, odd_not_odd_pos_row["normative_approved"]

      spec_pos_not_odd_pos = File.join(dir, "pos_not_include_odd_pos_spec.rb")
      File.write(spec_pos_not_odd_pos, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [2]
          end
        end
        RSpec.describe Flags do
          it "claims no odd or positive members on a positive even array" do
            expect(Flags.ok?(1)).not_to include(be_odd, be_positive)
          end
        end
      SPEC
      pos_not_odd_pos_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_pos_not_odd_pos, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", pos_not_odd_pos_row["status"]
      refute_equal "exclude_odd_positive", pos_not_odd_pos_row["domain"]
      assert_equal "test_failed", pos_not_odd_pos_row["status"]
      assert_equal false, pos_not_odd_pos_row["normative_approved"]

      spec_not_odd_neg = File.join(dir, "not_include_odd_neg_spec.rb")
      File.write(spec_not_odd_neg, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [2]
          end
        end
        RSpec.describe Flags do
          it "rejects odd and negative members" do
            expect(Flags.ok?(1)).not_to include(be_odd, be_negative)
          end
        end
      SPEC
      not_odd_neg_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_odd_neg, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_odd_neg_row["status"]
      refute_equal "missing_example", not_odd_neg_row["status"]
      assert_equal "exclude_odd_negative", not_odd_neg_row["domain"]
      refute_equal "exclude_odd", not_odd_neg_row["domain"]
      refute_equal "exclude_negative", not_odd_neg_row["domain"]
      refute_equal "exclude_odd_positive", not_odd_neg_row["domain"]
      refute_equal "exclude_odd_even", not_odd_neg_row["domain"]
      assert_equal ["no_odd_negative"], not_odd_neg_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[2]], not_odd_neg_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[2]], not_odd_neg_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, not_odd_neg_row["normative_approved"]
      refute_equal [2], not_odd_neg_row.dig("training_examples", 0, "output")

      spec_not_odd_neg_empty = File.join(dir, "not_include_odd_neg_empty_spec.rb")
      File.write(spec_not_odd_neg_empty, <<~'SPEC')
        class Flags
          def self.ok?(code)
            []
          end
        end
        RSpec.describe Flags do
          it "allows an empty array" do
            expect(Flags.ok?(1)).not_to include(be_negative, be_odd)
          end
        end
      SPEC
      not_odd_neg_empty_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_odd_neg_empty, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_odd_neg_empty_row["status"]
      assert_equal "exclude_odd_negative", not_odd_neg_empty_row["domain"]
      assert_equal [[]], not_odd_neg_empty_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, not_odd_neg_empty_row["normative_approved"]
      refute_equal [], not_odd_neg_empty_row.dig("training_examples", 0, "output")

      spec_not_odd_neg_float = File.join(dir, "not_include_odd_neg_float_spec.rb")
      File.write(spec_not_odd_neg_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1.0]
          end
        end
        RSpec.describe Flags do
          it "allows a positive float member" do
            expect(Flags.ok?(1)).not_to include(be_odd, be_negative)
          end
        end
      SPEC
      not_odd_neg_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_odd_neg_float, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_odd_neg_float_row["status"]
      assert_equal "exclude_odd_negative", not_odd_neg_float_row["domain"]
      assert_equal [[1.0]], not_odd_neg_float_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, not_odd_neg_float_row["normative_approved"]
      refute_equal [1.0], not_odd_neg_float_row.dig("training_examples", 0, "output")

      spec_neg_not_odd_neg = File.join(dir, "neg_not_include_odd_neg_spec.rb")
      File.write(spec_neg_not_odd_neg, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1]
          end
        end
        RSpec.describe Flags do
          it "claims no odd or negative members" do
            expect(Flags.ok?(1)).not_to include(be_odd, be_negative)
          end
        end
      SPEC
      neg_not_odd_neg_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_neg_not_odd_neg, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", neg_not_odd_neg_row["status"]
      refute_equal "exclude_odd_negative", neg_not_odd_neg_row["domain"]
      assert_equal "test_failed", neg_not_odd_neg_row["status"]
      assert_equal false, neg_not_odd_neg_row["normative_approved"]

      spec_odd_not_odd_neg = File.join(dir, "odd_not_include_odd_neg_spec.rb")
      File.write(spec_odd_not_odd_neg, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1]
          end
        end
        RSpec.describe Flags do
          it "claims no odd or negative members on an odd array" do
            expect(Flags.ok?(1)).not_to include(be_odd, be_negative)
          end
        end
      SPEC
      odd_not_odd_neg_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_odd_not_odd_neg, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", odd_not_odd_neg_row["status"]
      refute_equal "exclude_odd_negative", odd_not_odd_neg_row["domain"]
      assert_equal "test_failed", odd_not_odd_neg_row["status"]
      assert_equal false, odd_not_odd_neg_row["normative_approved"]

      spec_not_even_pos = File.join(dir, "not_include_even_pos_spec.rb")
      File.write(spec_not_even_pos, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1]
          end
        end
        RSpec.describe Flags do
          it "rejects even and positive members" do
            expect(Flags.ok?(1)).not_to include(be_even, be_positive)
          end
        end
      SPEC
      not_even_pos_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_even_pos, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_even_pos_row["status"]
      refute_equal "missing_example", not_even_pos_row["status"]
      assert_equal "exclude_even_positive", not_even_pos_row["domain"]
      refute_equal "exclude_even", not_even_pos_row["domain"]
      refute_equal "exclude_positive", not_even_pos_row["domain"]
      refute_equal "exclude_odd_positive", not_even_pos_row["domain"]
      refute_equal "exclude_even_zero", not_even_pos_row["domain"]
      assert_equal ["no_even_positive"], not_even_pos_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[-1]], not_even_pos_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[-1]], not_even_pos_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, not_even_pos_row["normative_approved"]
      refute_equal [-1], not_even_pos_row.dig("training_examples", 0, "output")

      spec_not_even_pos_empty = File.join(dir, "not_include_even_pos_empty_spec.rb")
      File.write(spec_not_even_pos_empty, <<~'SPEC')
        class Flags
          def self.ok?(code)
            []
          end
        end
        RSpec.describe Flags do
          it "allows an empty array" do
            expect(Flags.ok?(1)).not_to include(be_positive, be_even)
          end
        end
      SPEC
      not_even_pos_empty_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_even_pos_empty, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_even_pos_empty_row["status"]
      assert_equal "exclude_even_positive", not_even_pos_empty_row["domain"]
      assert_equal [[]], not_even_pos_empty_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, not_even_pos_empty_row["normative_approved"]
      refute_equal [], not_even_pos_empty_row.dig("training_examples", 0, "output")

      spec_not_even_pos_float = File.join(dir, "not_include_even_pos_float_spec.rb")
      File.write(spec_not_even_pos_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1.0]
          end
        end
        RSpec.describe Flags do
          it "allows a negative float member" do
            expect(Flags.ok?(1)).not_to include(be_even, be_positive)
          end
        end
      SPEC
      not_even_pos_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_even_pos_float, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_even_pos_float_row["status"]
      assert_equal "exclude_even_positive", not_even_pos_float_row["domain"]
      assert_equal [[-1.0]], not_even_pos_float_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, not_even_pos_float_row["normative_approved"]
      refute_equal [-1.0], not_even_pos_float_row.dig("training_examples", 0, "output")

      spec_zero_not_even_pos = File.join(dir, "zero_not_include_even_pos_spec.rb")
      File.write(spec_zero_not_even_pos, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0]
          end
        end
        RSpec.describe Flags do
          it "claims no even or positive members" do
            expect(Flags.ok?(1)).not_to include(be_even, be_positive)
          end
        end
      SPEC
      zero_not_even_pos_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_zero_not_even_pos, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", zero_not_even_pos_row["status"]
      refute_equal "exclude_even_positive", zero_not_even_pos_row["domain"]
      assert_equal "test_failed", zero_not_even_pos_row["status"]
      assert_equal false, zero_not_even_pos_row["normative_approved"]

      spec_pos_not_even_pos = File.join(dir, "pos_not_include_even_pos_spec.rb")
      File.write(spec_pos_not_even_pos, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1]
          end
        end
        RSpec.describe Flags do
          it "claims no even or positive members on a positive array" do
            expect(Flags.ok?(1)).not_to include(be_even, be_positive)
          end
        end
      SPEC
      pos_not_even_pos_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_pos_not_even_pos, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", pos_not_even_pos_row["status"]
      refute_equal "exclude_even_positive", pos_not_even_pos_row["domain"]
      assert_equal "test_failed", pos_not_even_pos_row["status"]
      assert_equal false, pos_not_even_pos_row["normative_approved"]

      spec_not_even_neg = File.join(dir, "not_include_even_neg_spec.rb")
      File.write(spec_not_even_neg, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1]
          end
        end
        RSpec.describe Flags do
          it "rejects even and negative members" do
            expect(Flags.ok?(1)).not_to include(be_even, be_negative)
          end
        end
      SPEC
      not_even_neg_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_even_neg, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_even_neg_row["status"]
      refute_equal "missing_example", not_even_neg_row["status"]
      assert_equal "exclude_even_negative", not_even_neg_row["domain"]
      refute_equal "exclude_even", not_even_neg_row["domain"]
      refute_equal "exclude_negative", not_even_neg_row["domain"]
      refute_equal "exclude_odd_negative", not_even_neg_row["domain"]
      refute_equal "exclude_even_positive", not_even_neg_row["domain"]
      assert_equal ["no_even_negative"], not_even_neg_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1]], not_even_neg_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1]], not_even_neg_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, not_even_neg_row["normative_approved"]
      refute_equal [1], not_even_neg_row.dig("training_examples", 0, "output")

      spec_not_even_neg_empty = File.join(dir, "not_include_even_neg_empty_spec.rb")
      File.write(spec_not_even_neg_empty, <<~'SPEC')
        class Flags
          def self.ok?(code)
            []
          end
        end
        RSpec.describe Flags do
          it "allows an empty array" do
            expect(Flags.ok?(1)).not_to include(be_negative, be_even)
          end
        end
      SPEC
      not_even_neg_empty_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_even_neg_empty, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_even_neg_empty_row["status"]
      assert_equal "exclude_even_negative", not_even_neg_empty_row["domain"]
      assert_equal [[]], not_even_neg_empty_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, not_even_neg_empty_row["normative_approved"]
      refute_equal [], not_even_neg_empty_row.dig("training_examples", 0, "output")

      spec_not_even_neg_float = File.join(dir, "not_include_even_neg_float_spec.rb")
      File.write(spec_not_even_neg_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1.0]
          end
        end
        RSpec.describe Flags do
          it "allows a positive float member" do
            expect(Flags.ok?(1)).not_to include(be_even, be_negative)
          end
        end
      SPEC
      not_even_neg_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_not_even_neg_float, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", not_even_neg_float_row["status"]
      assert_equal "exclude_even_negative", not_even_neg_float_row["domain"]
      assert_equal [[1.0]], not_even_neg_float_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, not_even_neg_float_row["normative_approved"]
      refute_equal [1.0], not_even_neg_float_row.dig("training_examples", 0, "output")

      spec_zero_not_even_neg = File.join(dir, "zero_not_include_even_neg_spec.rb")
      File.write(spec_zero_not_even_neg, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0]
          end
        end
        RSpec.describe Flags do
          it "claims no even or negative members" do
            expect(Flags.ok?(1)).not_to include(be_even, be_negative)
          end
        end
      SPEC
      zero_not_even_neg_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_zero_not_even_neg, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", zero_not_even_neg_row["status"]
      refute_equal "exclude_even_negative", zero_not_even_neg_row["domain"]
      assert_equal "test_failed", zero_not_even_neg_row["status"]
      assert_equal false, zero_not_even_neg_row["normative_approved"]

      spec_neg_not_even_neg = File.join(dir, "neg_not_include_even_neg_spec.rb")
      File.write(spec_neg_not_even_neg, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1]
          end
        end
        RSpec.describe Flags do
          it "claims no even or negative members on a negative array" do
            expect(Flags.ok?(1)).not_to include(be_even, be_negative)
          end
        end
      SPEC
      neg_not_even_neg_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_neg_not_even_neg, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", neg_not_even_neg_row["status"]
      refute_equal "exclude_even_negative", neg_not_even_neg_row["domain"]
      assert_equal "test_failed", neg_not_even_neg_row["status"]
      assert_equal false, neg_not_even_neg_row["normative_approved"]

      spec_include_pos_neg = File.join(dir, "include_pos_neg_spec.rb")
      File.write(spec_include_pos_neg, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, -1]
          end
        end
        RSpec.describe Flags do
          it "includes a positive member and a negative member" do
            expect(Flags.ok?(1)).to include(be_positive, be_negative)
          end
        end
      SPEC
      include_pos_neg_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_pos_neg, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_pos_neg_row["status"]
      refute_equal "missing_example", include_pos_neg_row["status"]
      assert_equal "include_positive_negative", include_pos_neg_row["domain"]
      refute_equal "include_odd_even", include_pos_neg_row["domain"]
      refute_equal "include_positive", include_pos_neg_row["domain"]
      refute_equal "include_negative", include_pos_neg_row["domain"]
      refute_equal "contain_positive_negative", include_pos_neg_row["domain"]
      assert_equal ["positive_negative"], include_pos_neg_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, -1]], include_pos_neg_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, -1]], include_pos_neg_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, include_pos_neg_row["normative_approved"]
      refute_equal [1, -1], include_pos_neg_row.dig("training_examples", 0, "output")

      spec_include_pos_neg_rev = File.join(dir, "include_pos_neg_rev_spec.rb")
      File.write(spec_include_pos_neg_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1, 1, 0]
          end
        end
        RSpec.describe Flags do
          it "allows reversed matcher order and extra members" do
            expect(Flags.ok?(1)).to include(be_negative, be_positive)
          end
        end
      SPEC
      include_pos_neg_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_pos_neg_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_pos_neg_rev_row["status"]
      assert_equal "include_positive_negative", include_pos_neg_rev_row["domain"]
      assert_equal [[-1, 1, 0]], include_pos_neg_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, include_pos_neg_rev_row["normative_approved"]
      refute_equal [-1, 1, 0], include_pos_neg_rev_row.dig("training_examples", 0, "output")

      spec_include_pos_neg_float = File.join(dir, "include_pos_neg_float_spec.rb")
      File.write(spec_include_pos_neg_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1.0, -1.0]
          end
        end
        RSpec.describe Flags do
          it "allows positive and negative float members" do
            expect(Flags.ok?(1)).to include(be_positive, be_negative)
          end
        end
      SPEC
      include_pos_neg_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_pos_neg_float, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_pos_neg_float_row["status"]
      assert_equal "include_positive_negative", include_pos_neg_float_row["domain"]
      assert_equal [[1.0, -1.0]], include_pos_neg_float_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, include_pos_neg_float_row["normative_approved"]
      refute_equal [1.0, -1.0], include_pos_neg_float_row.dig("training_examples", 0, "output")

      spec_failed_include_pos_neg = File.join(dir, "failed_include_pos_neg_spec.rb")
      File.write(spec_failed_include_pos_neg, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1]
          end
        end
        RSpec.describe Flags do
          it "claims a positive member and a negative member" do
            expect(Flags.ok?(1)).to include(be_positive, be_negative)
          end
        end
      SPEC
      failed_include_pos_neg_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_failed_include_pos_neg, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", failed_include_pos_neg_row["status"]
      refute_equal "include_positive_negative", failed_include_pos_neg_row["domain"]
      assert_equal "test_failed", failed_include_pos_neg_row["status"]
      assert_equal false, failed_include_pos_neg_row["normative_approved"]

      spec_include_odd_pos_still = File.join(dir, "include_odd_pos_still_spec.rb")
      File.write(spec_include_odd_pos_still, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1]
          end
        end
        RSpec.describe Flags do
          it "stays unspecified when one member can satisfy both matchers" do
            expect(Flags.ok?(1)).to include(be_odd, be_positive)
          end
        end
      SPEC
      include_odd_pos_still_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_odd_pos_still, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_odd_pos_still_row["status"]
      refute_equal "include_positive_negative", include_odd_pos_still_row["domain"]
      assert_equal "missing_example", include_odd_pos_still_row["status"]
      assert_equal false, include_odd_pos_still_row["normative_approved"]

      spec_include_odd_zero = File.join(dir, "include_odd_zero_spec.rb")
      File.write(spec_include_odd_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 0]
          end
        end
        RSpec.describe Flags do
          it "includes an odd member and a zero member" do
            expect(Flags.ok?(1)).to include(be_odd, be_zero)
          end
        end
      SPEC
      include_odd_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_odd_zero, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_odd_zero_row["status"]
      refute_equal "missing_example", include_odd_zero_row["status"]
      assert_equal "include_odd_zero", include_odd_zero_row["domain"]
      refute_equal "include_odd", include_odd_zero_row["domain"]
      refute_equal "include_zero", include_odd_zero_row["domain"]
      refute_equal "include_positive_negative", include_odd_zero_row["domain"]
      refute_equal "contain_odd_zero", include_odd_zero_row["domain"]
      assert_equal ["odd_zero"], include_odd_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, 0]], include_odd_zero_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, 0]], include_odd_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, include_odd_zero_row["normative_approved"]
      refute_equal [1, 0], include_odd_zero_row.dig("training_examples", 0, "output")

      spec_include_odd_zero_rev = File.join(dir, "include_odd_zero_rev_spec.rb")
      File.write(spec_include_odd_zero_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0, -1]
          end
        end
        RSpec.describe Flags do
          it "allows reversed matcher order and a negative odd member" do
            expect(Flags.ok?(1)).to include(be_zero, be_odd)
          end
        end
      SPEC
      include_odd_zero_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_odd_zero_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_odd_zero_rev_row["status"]
      assert_equal "include_odd_zero", include_odd_zero_rev_row["domain"]
      assert_equal [[0, -1]], include_odd_zero_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, include_odd_zero_rev_row["normative_approved"]
      refute_equal [0, -1], include_odd_zero_rev_row.dig("training_examples", 0, "output")

      spec_include_odd_zero_float = File.join(dir, "include_odd_zero_float_spec.rb")
      File.write(spec_include_odd_zero_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 0.0]
          end
        end
        RSpec.describe Flags do
          it "allows a float zero member" do
            expect(Flags.ok?(1)).to include(be_odd, be_zero)
          end
        end
      SPEC
      include_odd_zero_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_odd_zero_float, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_odd_zero_float_row["status"]
      assert_equal "include_odd_zero", include_odd_zero_float_row["domain"]
      assert_equal [[1, 0.0]], include_odd_zero_float_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, include_odd_zero_float_row["normative_approved"]
      refute_equal [1, 0.0], include_odd_zero_float_row.dig("training_examples", 0, "output")

      spec_failed_include_odd_zero = File.join(dir, "failed_include_odd_zero_spec.rb")
      File.write(spec_failed_include_odd_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0]
          end
        end
        RSpec.describe Flags do
          it "claims an odd member and a zero member" do
            expect(Flags.ok?(1)).to include(be_odd, be_zero)
          end
        end
      SPEC
      failed_include_odd_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_failed_include_odd_zero, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", failed_include_odd_zero_row["status"]
      refute_equal "include_odd_zero", failed_include_odd_zero_row["domain"]
      assert_equal "test_failed", failed_include_odd_zero_row["status"]
      assert_equal false, failed_include_odd_zero_row["normative_approved"]

      spec_include_even_zero_still = File.join(dir, "include_even_zero_still_spec.rb")
      File.write(spec_include_even_zero_still, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0]
          end
        end
        RSpec.describe Flags do
          it "stays unspecified when one member can satisfy both matchers" do
            expect(Flags.ok?(1)).to include(be_even, be_zero)
          end
        end
      SPEC
      include_even_zero_still_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_even_zero_still, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_even_zero_still_row["status"]
      refute_equal "include_odd_zero", include_even_zero_still_row["domain"]
      assert_equal "missing_example", include_even_zero_still_row["status"]
      assert_equal false, include_even_zero_still_row["normative_approved"]

      spec_include_pos_zero = File.join(dir, "include_pos_zero_spec.rb")
      File.write(spec_include_pos_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 0]
          end
        end
        RSpec.describe Flags do
          it "includes a positive member and a zero member" do
            expect(Flags.ok?(1)).to include(be_positive, be_zero)
          end
        end
      SPEC
      include_pos_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_pos_zero, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_pos_zero_row["status"]
      refute_equal "missing_example", include_pos_zero_row["status"]
      assert_equal "include_positive_zero", include_pos_zero_row["domain"]
      refute_equal "include_positive", include_pos_zero_row["domain"]
      refute_equal "include_zero", include_pos_zero_row["domain"]
      refute_equal "include_odd_zero", include_pos_zero_row["domain"]
      refute_equal "contain_positive_zero", include_pos_zero_row["domain"]
      assert_equal ["positive_zero"], include_pos_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, 0]], include_pos_zero_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, 0]], include_pos_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, include_pos_zero_row["normative_approved"]
      refute_equal [1, 0], include_pos_zero_row.dig("training_examples", 0, "output")

      spec_include_pos_zero_rev = File.join(dir, "include_pos_zero_rev_spec.rb")
      File.write(spec_include_pos_zero_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0, 1, -1]
          end
        end
        RSpec.describe Flags do
          it "allows reversed matcher order and extra members" do
            expect(Flags.ok?(1)).to include(be_zero, be_positive)
          end
        end
      SPEC
      include_pos_zero_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_pos_zero_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_pos_zero_rev_row["status"]
      assert_equal "include_positive_zero", include_pos_zero_rev_row["domain"]
      assert_equal [[0, 1, -1]], include_pos_zero_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, include_pos_zero_rev_row["normative_approved"]
      refute_equal [0, 1, -1], include_pos_zero_rev_row.dig("training_examples", 0, "output")

      spec_include_pos_zero_float = File.join(dir, "include_pos_zero_float_spec.rb")
      File.write(spec_include_pos_zero_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1.0, 0.0]
          end
        end
        RSpec.describe Flags do
          it "allows positive and zero float members" do
            expect(Flags.ok?(1)).to include(be_positive, be_zero)
          end
        end
      SPEC
      include_pos_zero_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_pos_zero_float, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_pos_zero_float_row["status"]
      assert_equal "include_positive_zero", include_pos_zero_float_row["domain"]
      assert_equal [[1.0, 0.0]], include_pos_zero_float_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, include_pos_zero_float_row["normative_approved"]
      refute_equal [1.0, 0.0], include_pos_zero_float_row.dig("training_examples", 0, "output")

      spec_failed_include_pos_zero = File.join(dir, "failed_include_pos_zero_spec.rb")
      File.write(spec_failed_include_pos_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0]
          end
        end
        RSpec.describe Flags do
          it "claims a positive member and a zero member" do
            expect(Flags.ok?(1)).to include(be_positive, be_zero)
          end
        end
      SPEC
      failed_include_pos_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_failed_include_pos_zero, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", failed_include_pos_zero_row["status"]
      refute_equal "include_positive_zero", failed_include_pos_zero_row["domain"]
      assert_equal "test_failed", failed_include_pos_zero_row["status"]
      assert_equal false, failed_include_pos_zero_row["normative_approved"]

      spec_include_even_zero_still_pos_zero = File.join(dir, "include_even_zero_still_pos_zero_spec.rb")
      File.write(spec_include_even_zero_still_pos_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0]
          end
        end
        RSpec.describe Flags do
          it "stays unspecified when one member can satisfy both matchers" do
            expect(Flags.ok?(1)).to include(be_even, be_zero)
          end
        end
      SPEC
      include_even_zero_still_pos_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_even_zero_still_pos_zero, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_even_zero_still_pos_zero_row["status"]
      refute_equal "include_positive_zero", include_even_zero_still_pos_zero_row["domain"]
      assert_equal "missing_example", include_even_zero_still_pos_zero_row["status"]
      assert_equal false, include_even_zero_still_pos_zero_row["normative_approved"]

      spec_include_odd_neg_still = File.join(dir, "include_odd_neg_still_spec.rb")
      File.write(spec_include_odd_neg_still, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1]
          end
        end
        RSpec.describe Flags do
          it "stays unspecified when one member can satisfy both matchers" do
            expect(Flags.ok?(1)).to include(be_odd, be_negative)
          end
        end
      SPEC
      include_odd_neg_still_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_odd_neg_still, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_odd_neg_still_row["status"]
      assert_equal "missing_example", include_odd_neg_still_row["status"]
      assert_equal false, include_odd_neg_still_row["normative_approved"]

      spec_include_neg_zero = File.join(dir, "include_neg_zero_spec.rb")
      File.write(spec_include_neg_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1, 0]
          end
        end
        RSpec.describe Flags do
          it "includes a negative member and a zero member" do
            expect(Flags.ok?(1)).to include(be_negative, be_zero)
          end
        end
      SPEC
      include_neg_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_neg_zero, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_neg_zero_row["status"]
      refute_equal "missing_example", include_neg_zero_row["status"]
      assert_equal "include_negative_zero", include_neg_zero_row["domain"]
      refute_equal "include_negative", include_neg_zero_row["domain"]
      refute_equal "include_zero", include_neg_zero_row["domain"]
      refute_equal "include_positive_zero", include_neg_zero_row["domain"]
      refute_equal "contain_negative_zero", include_neg_zero_row["domain"]
      assert_equal ["negative_zero"], include_neg_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[-1, 0]], include_neg_zero_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[-1, 0]], include_neg_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, include_neg_zero_row["normative_approved"]
      refute_equal [-1, 0], include_neg_zero_row.dig("training_examples", 0, "output")

      spec_include_neg_zero_rev = File.join(dir, "include_neg_zero_rev_spec.rb")
      File.write(spec_include_neg_zero_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0, -1, 1]
          end
        end
        RSpec.describe Flags do
          it "allows reversed matcher order and extra members" do
            expect(Flags.ok?(1)).to include(be_zero, be_negative)
          end
        end
      SPEC
      include_neg_zero_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_neg_zero_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_neg_zero_rev_row["status"]
      assert_equal "include_negative_zero", include_neg_zero_rev_row["domain"]
      assert_equal [[0, -1, 1]], include_neg_zero_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, include_neg_zero_rev_row["normative_approved"]
      refute_equal [0, -1, 1], include_neg_zero_rev_row.dig("training_examples", 0, "output")

      spec_include_neg_zero_float = File.join(dir, "include_neg_zero_float_spec.rb")
      File.write(spec_include_neg_zero_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1.0, 0.0]
          end
        end
        RSpec.describe Flags do
          it "allows negative and zero float members" do
            expect(Flags.ok?(1)).to include(be_negative, be_zero)
          end
        end
      SPEC
      include_neg_zero_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_neg_zero_float, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_neg_zero_float_row["status"]
      assert_equal "include_negative_zero", include_neg_zero_float_row["domain"]
      assert_equal [[-1.0, 0.0]], include_neg_zero_float_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, include_neg_zero_float_row["normative_approved"]
      refute_equal [-1.0, 0.0], include_neg_zero_float_row.dig("training_examples", 0, "output")

      spec_failed_include_neg_zero = File.join(dir, "failed_include_neg_zero_spec.rb")
      File.write(spec_failed_include_neg_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0]
          end
        end
        RSpec.describe Flags do
          it "claims a negative member and a zero member" do
            expect(Flags.ok?(1)).to include(be_negative, be_zero)
          end
        end
      SPEC
      failed_include_neg_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_failed_include_neg_zero, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", failed_include_neg_zero_row["status"]
      refute_equal "include_negative_zero", failed_include_neg_zero_row["domain"]
      assert_equal "test_failed", failed_include_neg_zero_row["status"]
      assert_equal false, failed_include_neg_zero_row["normative_approved"]

      spec_include_odd_neg_still_neg_zero = File.join(dir, "include_odd_neg_still_neg_zero_spec.rb")
      File.write(spec_include_odd_neg_still_neg_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [-1]
          end
        end
        RSpec.describe Flags do
          it "stays unspecified when one member can satisfy both matchers" do
            expect(Flags.ok?(1)).to include(be_odd, be_negative)
          end
        end
      SPEC
      include_odd_neg_still_neg_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_odd_neg_still_neg_zero, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", include_odd_neg_still_neg_zero_row["status"]
      refute_equal "include_negative_zero", include_odd_neg_still_neg_zero_row["domain"]
      assert_equal "missing_example", include_odd_neg_still_neg_zero_row["status"]
      assert_equal false, include_odd_neg_still_neg_zero_row["normative_approved"]

      spec_include_pos_neg_zero = File.join(dir, "include_pos_neg_zero_spec.rb")
      File.write(spec_include_pos_neg_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, -1, 0]
          end
        end
        RSpec.describe Flags do
          it "includes a positive member, a negative member, and a zero member" do
            expect(Flags.ok?(1)).to include(be_positive, be_negative, be_zero)
          end
        end
      SPEC
      include_pos_neg_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_pos_neg_zero, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_pos_neg_zero_row["status"]
      refute_equal "missing_example", include_pos_neg_zero_row["status"]
      assert_equal "include_positive_negative_zero", include_pos_neg_zero_row["domain"]
      refute_equal "include_positive_negative", include_pos_neg_zero_row["domain"]
      refute_equal "include_positive_zero", include_pos_neg_zero_row["domain"]
      refute_equal "include_negative_zero", include_pos_neg_zero_row["domain"]
      assert_equal ["positive_negative_zero"], include_pos_neg_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, -1, 0]], include_pos_neg_zero_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, -1, 0]], include_pos_neg_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, include_pos_neg_zero_row["normative_approved"]
      refute_equal [1, -1, 0], include_pos_neg_zero_row.dig("training_examples", 0, "output")

      spec_include_pos_neg_zero_rev = File.join(dir, "include_pos_neg_zero_rev_spec.rb")
      File.write(spec_include_pos_neg_zero_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0, -1, 1]
          end
        end
        RSpec.describe Flags do
          it "allows reversed matcher order" do
            expect(Flags.ok?(1)).to include(be_zero, be_negative, be_positive)
          end
        end
      SPEC
      include_pos_neg_zero_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_pos_neg_zero_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_pos_neg_zero_rev_row["status"]
      assert_equal "include_positive_negative_zero", include_pos_neg_zero_rev_row["domain"]
      assert_equal [[0, -1, 1]], include_pos_neg_zero_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, include_pos_neg_zero_rev_row["normative_approved"]
      refute_equal [0, -1, 1], include_pos_neg_zero_rev_row.dig("training_examples", 0, "output")

      spec_include_pos_neg_zero_float = File.join(dir, "include_pos_neg_zero_float_spec.rb")
      File.write(spec_include_pos_neg_zero_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1.0, -1.0, 0.0]
          end
        end
        RSpec.describe Flags do
          it "allows positive, negative, and zero float members" do
            expect(Flags.ok?(1)).to include(be_positive, be_negative, be_zero)
          end
        end
      SPEC
      include_pos_neg_zero_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_pos_neg_zero_float, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_pos_neg_zero_float_row["status"]
      assert_equal "include_positive_negative_zero", include_pos_neg_zero_float_row["domain"]
      assert_equal [[1.0, -1.0, 0.0]], include_pos_neg_zero_float_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, include_pos_neg_zero_float_row["normative_approved"]
      refute_equal [1.0, -1.0, 0.0], include_pos_neg_zero_float_row.dig("training_examples", 0, "output")

      spec_failed_include_pos_neg_zero = File.join(dir, "failed_include_pos_neg_zero_spec.rb")
      File.write(spec_failed_include_pos_neg_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, -1]
          end
        end
        RSpec.describe Flags do
          it "claims a positive member, a negative member, and a zero member" do
            expect(Flags.ok?(1)).to include(be_positive, be_negative, be_zero)
          end
        end
      SPEC
      failed_include_pos_neg_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_failed_include_pos_neg_zero, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", failed_include_pos_neg_zero_row["status"]
      refute_equal "include_positive_negative_zero", failed_include_pos_neg_zero_row["domain"]
      assert_equal "test_failed", failed_include_pos_neg_zero_row["status"]
      assert_equal false, failed_include_pos_neg_zero_row["normative_approved"]

      spec_include_odd_even_zero = File.join(dir, "include_odd_even_zero_spec.rb")
      File.write(spec_include_odd_even_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 0]
          end
        end
        RSpec.describe Flags do
          it "includes an odd member, an even member, and a zero member" do
            expect(Flags.ok?(1)).to include(be_odd, be_even, be_zero)
          end
        end
      SPEC
      include_odd_even_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_odd_even_zero, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_odd_even_zero_row["status"], include_odd_even_zero_row.inspect
      refute_equal "missing_example", include_odd_even_zero_row["status"]
      assert_equal "include_odd_even_zero", include_odd_even_zero_row["domain"]
      refute_equal "include_odd_even", include_odd_even_zero_row["domain"]
      refute_equal "include_odd_zero", include_odd_even_zero_row["domain"]
      refute_equal "include_positive_negative_zero", include_odd_even_zero_row["domain"]
      assert_equal ["odd_even_zero"], include_odd_even_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal [[1, 0]], include_odd_even_zero_row["training_examples"].map { |row| row["observed"] }
      refute_equal [[1, 0]], include_odd_even_zero_row["training_examples"].map { |row| row["parity"] }
      assert_equal false, include_odd_even_zero_row["normative_approved"]
      refute_equal [1, 0], include_odd_even_zero_row.dig("training_examples", 0, "output")

      spec_include_odd_even_zero_rev = File.join(dir, "include_odd_even_zero_rev_spec.rb")
      File.write(spec_include_odd_even_zero_rev, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [0, 1]
          end
        end
        RSpec.describe Flags do
          it "allows reversed matcher order" do
            expect(Flags.ok?(1)).to include(be_zero, be_even, be_odd)
          end
        end
      SPEC
      include_odd_even_zero_rev_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_odd_even_zero_rev, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_odd_even_zero_rev_row["status"]
      assert_equal "include_odd_even_zero", include_odd_even_zero_rev_row["domain"]
      assert_equal [[0, 1]], include_odd_even_zero_rev_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, include_odd_even_zero_rev_row["normative_approved"]
      refute_equal [0, 1], include_odd_even_zero_rev_row.dig("training_examples", 0, "output")

      spec_include_odd_even_zero_float = File.join(dir, "include_odd_even_zero_float_spec.rb")
      File.write(spec_include_odd_even_zero_float, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 2, 0.0]
          end
        end
        RSpec.describe Flags do
          it "allows a float zero when an integer even member is present" do
            expect(Flags.ok?(1)).to include(be_odd, be_even, be_zero)
          end
        end
      SPEC
      include_odd_even_zero_float_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_odd_even_zero_float, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_odd_even_zero_float_row["status"]
      assert_equal "include_odd_even_zero", include_odd_even_zero_float_row["domain"]
      assert_equal [[1, 2, 0.0]], include_odd_even_zero_float_row["training_examples"].map { |row| row["observed"] }
      assert_equal false, include_odd_even_zero_float_row["normative_approved"]
      refute_equal [1, 2, 0.0], include_odd_even_zero_float_row.dig("training_examples", 0, "output")

      spec_failed_include_odd_even_zero = File.join(dir, "failed_include_odd_even_zero_spec.rb")
      File.write(spec_failed_include_odd_even_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 0.0]
          end
        end
        RSpec.describe Flags do
          it "claims an odd member, an even member, and a zero member" do
            expect(Flags.ok?(1)).to include(be_odd, be_even, be_zero)
          end
        end
      SPEC
      failed_include_odd_even_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_failed_include_odd_even_zero, "rspec", "Flags", "ok?")
      refute_equal "candidates_generated", failed_include_odd_even_zero_row["status"]
      refute_equal "include_odd_even_zero", failed_include_odd_even_zero_row["domain"]
      assert_equal "test_failed", failed_include_odd_even_zero_row["status"]
      assert_equal false, failed_include_odd_even_zero_row["normative_approved"]

      spec_include_odd_zero_still_odd_even_zero = File.join(dir, "include_odd_zero_still_odd_even_zero_spec.rb")
      File.write(spec_include_odd_zero_still_odd_even_zero, <<~'SPEC')
        class Flags
          def self.ok?(code)
            [1, 0.0]
          end
        end
        RSpec.describe Flags do
          it "still includes an odd member and a float zero" do
            expect(Flags.ok?(1)).to include(be_odd, be_zero)
          end
        end
      SPEC
      include_odd_zero_still_odd_even_zero_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_include_odd_zero_still_odd_even_zero, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", include_odd_zero_still_odd_even_zero_row["status"]
      assert_equal "include_odd_zero", include_odd_zero_still_odd_even_zero_row["domain"]
      refute_equal "include_odd_even_zero", include_odd_zero_still_odd_even_zero_row["domain"]
      assert_equal false, include_odd_zero_still_odd_even_zero_row["normative_approved"]

      spec_attr_matcher = File.join(dir, "attr_matcher_spec.rb")
      File.write(spec_attr_matcher, <<~'SPEC')
        class Flags
          def self.ok?(code)
            Struct.new(:size).new(2)
          end
        end
        RSpec.describe Flags do
          it "asserts an attribute matcher only" do
            expect(Flags.ok?(1)).to have_attributes(size: eq(2))
          end
        end
      SPEC
      assert_equal 2, Struct.new(:size).new(2).size
      refute_equal 3, Struct.new(:size).new(2).size
      attr_matcher_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_attr_matcher, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", attr_matcher_row["status"]
      assert_equal "have_attributes", attr_matcher_row["domain"]
      refute_equal "lookup", attr_matcher_row["domain"]
      assert_equal [{ "size" => 2 }], attr_matcher_row.dig("candidates", 0, "outputs")
      refute_equal Struct.new(:size).new(2), attr_matcher_row.dig("training_examples", 0, "observed")
      assert_equal false, attr_matcher_row["normative_approved"]
      assert_equal "lean_checked", attr_matcher_row["lean_status"]

      spec_positive = File.join(dir, "positive_spec.rb")
      File.write(spec_positive, <<~'SPEC')
        class Flags
          def self.ok?(code)
            1
          end
        end
        RSpec.describe Flags do
          it "asserts positivity only" do
            expect(Flags.ok?(1)).to be_positive
          end
        end
      SPEC
      assert_equal true, 1.positive?
      refute_equal true, 0.positive?
      positive_row = RailsFormal::AppRuleRecovery.recover_target(dir, spec_positive, "rspec", "Flags", "ok?")
      assert_equal "candidates_generated", positive_row["status"]
      refute_equal "missing_example", positive_row["status"]
      assert_equal "bounds", positive_row["domain"]
      refute_equal "lookup", positive_row["domain"]
      assert_equal [">"], positive_row["training_examples"].map { |row| row["operator"] }
      assert_equal [0], positive_row["training_examples"].map { |row| row["output"] }
      refute_equal [1], positive_row["training_examples"].map { |row| row["output"] }
      assert_equal false, positive_row["normative_approved"]
      refute_equal 1, positive_row.dig("training_examples", 0, "output")
    end
  end

  def test_hash_include_recovery_does_not_treat_observed_hash_as_specified
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "attrs_spec.rb")
      File.write(spec, <<~'SPEC')
        class Attrs
          def self.for(code) = { a: 1, b: 2 }
        end
        RSpec.describe Attrs do
          it "asserts keys only" do
            expect(Attrs.for(1)).to include(:a)
          end
        end
      SPEC
      independent = { a: 1, b: 2 }
      assert_equal true, independent.include?(:a)
      refute_equal({ a: 1 }, independent)

      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Attrs", "for")
      tagged_a = { "type" => "symbol", "name" => "a" }
      observed_hash = { "type" => "hash", "entries" => [
        { "key" => tagged_a, "value" => 1 },
        { "key" => { "type" => "symbol", "name" => "b" }, "value" => 2 }
      ] }
      assert_equal "candidates_generated", recovered["status"]
      refute_equal "missing_example", recovered["status"]
      assert_equal "hash_keys", recovered["domain"]
      refute_equal "lookup", recovered["domain"]
      assert_equal [[tagged_a]], recovered["training_examples"].map { |row| row["keys"] }
      assert_equal [observed_hash], recovered["training_examples"].map { |row| row["observed"] }
      refute_equal [observed_hash], recovered["training_examples"].map { |row| row["keys"] }
      assert_equal false, recovered["normative_approved"]
    end
  end

  def test_hash_include_pair_recovery_does_not_treat_observed_hash_as_specified
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "pair_attrs_spec.rb")
      File.write(spec, <<~'SPEC')
        class Attrs
          def self.for(code) = { a: 1, b: 2 }
        end
        RSpec.describe Attrs do
          it "asserts one pair only" do
            expect(Attrs.for(1)).to include(a: 1)
          end
        end
      SPEC
      independent = { a: 1, b: 2 }
      assert_equal 1, independent[:a]
      refute_equal({ a: 1 }, independent)

      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Attrs", "for")
      tagged_a = { "type" => "symbol", "name" => "a" }
      observed_hash = { "type" => "hash", "entries" => [
        { "key" => tagged_a, "value" => 1 },
        { "key" => { "type" => "symbol", "name" => "b" }, "value" => 2 }
      ] }
      assert_equal "candidates_generated", recovered["status"]
      refute_equal "missing_example", recovered["status"]
      assert_equal "hash_keys", recovered["domain"]
      refute_equal "lookup", recovered["domain"]
      assert_equal [[{ "key" => tagged_a, "value" => 1 }]], recovered["training_examples"].map { |row| row["pairs"] }
      assert_equal [observed_hash], recovered["training_examples"].map { |row| row["observed"] }
      refute_equal [observed_hash], recovered["training_examples"].map { |row| row["pairs"] }
      assert_equal false, recovered["normative_approved"]
    end
  end

  def test_symbol_eq_recovery_does_not_treat_symbol_as_string
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "status_spec.rb")
      File.write(spec, <<~'SPEC')
        class Status
          def self.for(code) = :ok
        end
        RSpec.describe Status do
          it "returns a symbol" do
            expect(Status.for(1)).to eq(:ok)
          end
        end
      SPEC
      independent = :ok
      assert_equal :ok, independent
      refute_equal "ok", independent

      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Status", "for")
      refute_equal "ok", recovered.dig("training_examples", 0, "output")
      assert_equal false, recovered["normative_approved"]
      if recovered["status"] == "candidates_generated"
        assert_equal({ "type" => "symbol", "name" => "ok" }, recovered.dig("training_examples", 0, "output"))
      else
        refute_equal "candidates_generated", recovered["status"]
      end
    end
  end

  def test_table_driven_symbol_recovery_does_not_treat_symbol_as_string
    Dir.mktmpdir do |dir|
      spec = File.join(dir, "table_status_spec.rb")
      File.write(spec, <<~'SPEC')
        class Status
          def self.kind(value) = value
        end
        RSpec.describe Status do
          it "uses each row" do
            [[:ok, :ok], ["ok", "ok"]].each do |input, expected|
              expect(Status.kind(input)).to eq(expected)
            end
          end
        end
      SPEC
      independent = Class.new { def self.kind(value) = value }
      assert_equal :ok, independent.kind(:ok)
      refute_equal "ok", independent.kind(:ok)

      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, spec, "rspec", "Status", "kind")
      outputs = Array(recovered["training_examples"]).map { |row| row["output"] }
      refute_equal ["ok"], outputs
      refute_includes outputs, "ok" unless outputs.include?({ "type" => "symbol", "name" => "ok" })
      assert_equal false, recovered["normative_approved"]
      if recovered["status"] == "candidates_generated"
        assert_includes outputs, { "type" => "symbol", "name" => "ok" }
        assert_includes outputs, "ok"
      else
        refute_equal "candidates_generated", recovered["status"]
      end
    end
  end

  def test_unless_symbol_recovery_does_not_treat_a_failed_string_check_as_success
    Dir.mktmpdir do |dir|
      path = File.join(dir, "unless_symbol_test.rb")
      File.write(path, <<~'RUBY')
        class Status
          def self.kind(value) = value
        end
        unless Status.kind(:ok) == "ok"
          raise "string should not match symbol return"
        end
      RUBY
      independent = Class.new { def self.kind(value) = value }
      refute_equal "ok", independent.kind(:ok)

      recovered = RailsFormal::AppRuleRecovery.recover_target(dir, path, "minitest", "Status", "kind")
      refute_equal "candidates_generated", recovered["status"]
      refute_equal ["ok"], Array(recovered["training_examples"]).map { |row| row["output"] }
      assert_equal false, recovered["normative_approved"]
      refute_equal "passed", recovered["status"]
    end
  end

  def test_capability_boundary_summary_partitions_targets_and_unproved_boundaries
    Dir.mktmpdir do |dir|
      %w[Gemfile Gemfile.lock].each { |file| FileUtils.cp(File.join(EXAMPLE, file), dir) }
      %w[config db spec].each { |folder| FileUtils.mkdir_p(File.join(dir, folder)) }
      File.write(File.join(dir, "config/environment.rb"), <<~'APP')
        require "active_record"
        ActiveRecord::Base.establish_connection(ENV.fetch("DATABASE_URL"))
        class Item < ActiveRecord::Base
          validates :sku, numericality: { only_integer: :dynamic }
        end
        class Price
          def self.cents(units) = units * 4 - 3
        end
      APP
      File.write(File.join(dir, "db/schema.rb"), <<~'SCHEMA')
        ActiveRecord::Schema.define { create_table(:items) { |t| t.integer :sku } }
      SCHEMA
      File.write(File.join(dir, "spec/price_spec.rb"), <<~'SPEC')
        class Price
          def self.cents(units) = units * 4 - 3
        end
        RSpec.describe Price do
          it "prices units" do
            expect(Price.cents(0)).to eq(-3)
          end
          it "keeps an unsupported matcher visible" do
            expect(Price.cents(1)).to satisfy { |value| value == 1 }
          end
        end
      SPEC

      out, err, status = recover(dir)
      refute_empty out, err
      report = JSON.parse(out)
      summary = report.fetch("capability_boundary_summary")
      assert_equal 1, summary.fetch("schema_version")
      assert_equal false, summary.fetch("normative_approved")
      assert_equal [
        "arbitrary_rails_application_verification",
        "automatic_normative_business_rule_approval",
        "full_cruby_c_vm_semantics",
        "unmodeled_callbacks_and_external_side_effects"
      ], summary.fetch("unproved_boundaries")

      assert_includes summary.fetch("unsupported"), "Item"
      refute_includes summary.fetch("proved_in_lean"), "Item"
      refute_includes summary.fetch("matched_on_probes"), "Item"
      refute_empty summary.fetch("proved_in_lean")
      refute_empty summary.fetch("unapproved_hypotheses")
      refute_empty summary.fetch("unknown")
      assert_equal summary.fetch("proved_in_lean").sort.uniq, summary.fetch("proved_in_lean")
      assert_equal summary.fetch("unsupported").sort.uniq, summary.fetch("unsupported")
      assert_equal summary.fetch("unknown").sort.uniq, summary.fetch("unknown")
      %w[proved_in_lean matched_on_probes].each do |key|
        assert_empty summary.fetch(key) & summary.fetch("unsupported"), key
        assert_empty summary.fetch(key) & summary.fetch("unknown"), key
      end
      assert_empty summary.fetch("unsupported") & summary.fetch("unknown")

      model_ids = Array(report.dig("model_replay", "models")).map { |row| row["model"] }.compact
      assert_empty model_ids - (summary.fetch("matched_on_probes") + summary.fetch("unsupported") + summary.fetch("unknown"))

      counts = summary.fetch("coverage_counts")
      assert_equal summary.fetch("proved_in_lean").length, counts.fetch("proved_in_lean_count")
      assert_equal summary.fetch("matched_on_probes").length, counts.fetch("matched_on_probes_count")
      assert_equal summary.fetch("unapproved_hypotheses").length, counts.fetch("unapproved_hypotheses_count")
      assert_equal summary.fetch("unsupported").length, counts.fetch("unsupported_count")
      assert_equal summary.fetch("unknown").length, counts.fetch("unknown_count")

      consistency = report.fetch("cross_layer_consistency")
      assert_equal false, consistency.fetch("normative_approved")
      assert_includes consistency.fetch("unsupported"), "Item"
      refute_includes consistency.fetch("consistent_proved"), "Item"
      assert_empty consistency.fetch("consistent_proved") & summary.fetch("unsupported")
      assert_empty consistency.fetch("consistent_proved") & summary.fetch("unknown")
      assert_empty consistency.fetch("consistent_proved") & consistency.fetch("conflict_detected")
      refute_empty consistency.fetch("unknown")
      consistency.fetch("unknown").each do |id|
        refute_includes consistency.fetch("consistent_proved"), id
      end

      queue = report.fetch("review_queue")
      refute_empty queue
      assert queue.all? { |row| row.fetch("normative_approved") == false }
      assert_equal queue.sort_by { |row| [row["target_id"], row["reason"], row["status"]] }, queue
      unsupported_entry = queue.find { |row| row["target_id"] == "Item" }
      refute_nil unsupported_entry
      assert_equal "unsupported_boundary", unsupported_entry.fetch("reason")
      assert_equal false, unsupported_entry.fetch("normative_approved")
      consistency.fetch("unknown").each do |id|
        assert(queue.any? { |row| row["target_id"] == id && row["reason"] == "ambiguity_or_unknown" })
      end
      assert_equal 1, status.exitstatus
    end
  end

  def test_cross_layer_consistency_and_review_queue_on_normal_recovery_report
    Dir.mktmpdir do |dir|
      %w[Gemfile Gemfile.lock].each { |file| FileUtils.cp(File.join(EXAMPLE, file), dir) }
      %w[config db spec].each { |folder| FileUtils.mkdir_p(File.join(dir, folder)) }
      File.write(File.join(dir, "config/environment.rb"), <<~'APP')
        require "active_record"
        ActiveRecord::Base.establish_connection(ENV.fetch("DATABASE_URL"))
        class Widget < ActiveRecord::Base
          validates :units, numericality: { only_integer: true, greater_than: 0 }
        end
        class Price
          def self.cents(units) = units * 4 - 3
        end
      APP
      File.write(File.join(dir, "db/schema.rb"), <<~'SCHEMA')
        ActiveRecord::Schema.define { create_table(:widgets) { |t| t.integer :units, null: false } }
      SCHEMA
      File.write(File.join(dir, "spec/price_spec.rb"), <<~'SPEC')
        class Price
          def self.cents(units) = units * 4 - 3
        end
        RSpec.describe Price do
          it "prices units" do
            expect(Price.cents(0)).to eq(-3)
            expect(Price.cents(1)).to eq(1)
          end
        end
      SPEC

      out, err, status = recover(dir)
      assert_equal 0, status.exitstatus, "#{err}\n#{out}"
      report = JSON.parse(out)
      summary = report.fetch("capability_boundary_summary")
      counts = summary.fetch("coverage_counts")
      assert_equal summary.fetch("proved_in_lean").length, counts.fetch("proved_in_lean_count")
      assert_equal summary.fetch("matched_on_probes").length, counts.fetch("matched_on_probes_count")
      assert_equal summary.fetch("unapproved_hypotheses").length, counts.fetch("unapproved_hypotheses_count")
      assert_equal summary.fetch("unsupported").length, counts.fetch("unsupported_count")
      assert_equal summary.fetch("unknown").length, counts.fetch("unknown_count")

      consistency = report.fetch("cross_layer_consistency")
      assert_equal false, consistency.fetch("normative_approved")
      assert_empty consistency.fetch("consistent_proved") & summary.fetch("unsupported")
      assert_empty consistency.fetch("consistent_proved") & summary.fetch("unknown")
      assert_empty consistency.fetch("consistent_proved") & summary.fetch("unapproved_hypotheses")
      assert_empty consistency.fetch("consistent_proved") & consistency.fetch("conflict_detected")
      assert_equal summary.fetch("unsupported").sort, consistency.fetch("unsupported")
      assert_equal summary.fetch("unknown").sort, consistency.fetch("unknown")
      assert_equal consistency.fetch("consistent_proved").sort.uniq, consistency.fetch("consistent_proved")

      queue = report.fetch("review_queue")
      assert queue.all? { |row| row.fetch("normative_approved") == false }
      assert_equal queue.sort_by { |row| [row["target_id"], row["reason"], row["status"]] }, queue
      summary.fetch("unapproved_hypotheses").each do |id|
        assert(queue.any? { |row| row["target_id"] == id && row["reason"] == "normative_approval_required" })
      end
    end
  end

  def test_cross_layer_consistency_and_review_queue_keep_unsupported_unknown_and_conflicts_out_of_proved
    path = "spec/a_spec.rb"
    proved_id = "#{path}#Clean.match"
    hypothesis_id = "#{path}#Policy.ok?"
    conflict_target_id = "#{path}#Conflict.choose"
    unsupported_id = "#{path}#Unsupported.skip"
    unknown_id = "#{path}#Unknown.run"
    summary = {
      "proved_in_lean" => [proved_id, hypothesis_id, unknown_id, conflict_target_id, unsupported_id, "Widget"],
      "matched_on_probes" => [],
      "unapproved_hypotheses" => [hypothesis_id, unknown_id],
      "unsupported" => [unsupported_id],
      "unknown" => [unknown_id, conflict_target_id]
    }
    replay = {
      "models" => [{
        "model" => "Widget", "status" => "counterexample",
        "association_deletion_probes" => [
          { "association" => "items", "status" => "counterexample" },
          { "association" => "logs", "status" => "matched", "matched" => false }
        ]
      }]
    }
    tests = [{
      "path" => path, "status" => "inventoried",
      "targets" => [
        { "class" => "Policy", "method" => "ok?", "status" => "candidates_generated",
          "ambiguity" => { "status" => "multiple_candidates", "witness_input" => [7] } },
        { "class" => "Conflict", "method" => "choose", "status" => "contradictory_expectations" },
        { "class" => "Unknown", "method" => "run", "status" => "unknown" },
        { "class" => "Unsupported", "method" => "skip", "status" => "unsupported_input" },
        { "class" => "Clean", "method" => "match", "status" => "candidates_generated" }
      ]
    }]

    consistency = RailsFormal::AppRuleRecovery.cross_layer_consistency(summary, replay, tests, [])
    assert_equal false, consistency.fetch("normative_approved")
    assert_equal [proved_id], consistency.fetch("consistent_proved")
    assert_equal [hypothesis_id], consistency.fetch("hypothesis_only_needs_review")
    assert_equal ["Widget", "Widget#items", "Widget#logs", conflict_target_id].sort,
                 consistency.fetch("conflict_detected")
    assert_equal [unsupported_id], consistency.fetch("unsupported")
    assert_equal [conflict_target_id, unknown_id].sort, consistency.fetch("unknown")
    [unsupported_id, unknown_id, conflict_target_id, hypothesis_id, "Widget"].each do |id|
      refute_includes consistency.fetch("consistent_proved"), id
    end

    queue = RailsFormal::AppRuleRecovery.build_review_queue(summary, consistency, tests, [], replay)
    assert queue.all? { |row| row.fetch("normative_approved") == false }
    assert_equal queue.sort_by { |row| [row["target_id"], row["reason"], row["status"]] }, queue
    hypothesis_entry = queue.find { |row| row["target_id"] == hypothesis_id }
    refute_nil hypothesis_entry
    assert_equal "normative_approval_required", hypothesis_entry.fetch("reason")
    assert_equal [7], hypothesis_entry.fetch("witness_input")
    conflict_entry = queue.find { |row| row["target_id"] == conflict_target_id && row["reason"] == "conflict_detected" }
    refute_nil conflict_entry
    assert_equal "contradictory_expectations", conflict_entry.fetch("status")
    unsupported_entry = queue.find { |row| row["target_id"] == unsupported_id }
    assert_equal "unsupported_boundary", unsupported_entry.fetch("reason")
    unknown_entry = queue.find { |row| row["target_id"] == unknown_id && row["reason"] == "ambiguity_or_unknown" }
    refute_nil unknown_entry
    assert_equal "unknown", unknown_entry.fetch("status")
    assert(queue.any? { |row| row["target_id"] == "Widget#items" && row["reason"] == "conflict_detected" })
    assert(queue.any? { |row| row["target_id"] == "Widget#logs" && row["reason"] == "conflict_detected" })
  end

  def test_export_review_bundle_is_deterministic_and_never_auto_approved
    report = {
      "kind" => "ruby_lemma_app_rule_recovery",
      "status" => "recovered_hypotheses",
      "normative_approved" => false,
      "capability_boundary_summary" => {
        "schema_version" => 1,
        "normative_approved" => false,
        "coverage_counts" => {
          "proved_in_lean_count" => 1,
          "matched_on_probes_count" => 2,
          "unapproved_hypotheses_count" => 1,
          "unsupported_count" => 1,
          "unknown_count" => 0
        },
        "unproved_boundaries" => [
          "arbitrary_rails_application_verification",
          "automatic_normative_business_rule_approval"
        ]
      },
      "review_queue" => [
        { "target_id" => "spec/price_spec.rb#Policy.ok?", "status" => "candidates_generated",
          "reason" => "normative_approval_required", "normative_approved" => false,
          "witness_input" => [7] },
        { "target_id" => "spec/price_spec.rb#Unsupported.skip", "status" => "unsupported_input",
          "reason" => "unsupported_boundary", "normative_approved" => false }
      ]
    }

    bundle = RailsFormal::AppRuleRecovery.export_review_bundle(report)
    assert_equal 1, bundle.fetch("schema_version")
    assert_equal "specyomi_human_review_bundle", bundle.fetch("kind")
    assert_equal false, bundle.fetch("normative_approved")
    assert_equal true, bundle.fetch("requires_human_signature")
    assert_equal Digest::SHA256.hexdigest(JSON.generate(report)), bundle.fetch("report_sha256")
    assert_equal report.dig("capability_boundary_summary", "coverage_counts"), bundle.fetch("coverage_counts")
    assert_equal report.dig("capability_boundary_summary", "unproved_boundaries"),
                 bundle.fetch("unproved_boundaries")

    items = bundle.fetch("review_items")
    assert_equal 2, items.length
    assert items.all? { |item| item.fetch("normative_approved") == false }
    assert items.all? { |item| item.fetch("approval_cli_action") == "requires_explicit_human_ed25519_approval" }
    assert_equal items.sort_by { |item| [item["target_id"].to_s, item["reason"].to_s, item["status"].to_s] }, items
    hypothesis_item = items.find { |item| item["target_id"] == "spec/price_spec.rb#Policy.ok?" }
    refute_nil hypothesis_item
    assert_equal "candidates_generated", hypothesis_item.fetch("status")
    assert_equal "normative_approval_required", hypothesis_item.fetch("reason")
    assert_equal [7], hypothesis_item.fetch("witness_input")
    unsupported_item = items.find { |item| item["target_id"] == "spec/price_spec.rb#Unsupported.skip" }
    refute_nil unsupported_item
    assert_equal "unsupported_boundary", unsupported_item.fetch("reason")
    refute unsupported_item.key?("witness_input")

    assert_equal bundle, RailsFormal::AppRuleRecovery.export_review_bundle(report)
    assert_equal JSON.generate(bundle), JSON.generate(RailsFormal::AppRuleRecovery.export_review_bundle(report))
    round_trip = JSON.parse(JSON.generate(bundle))
    assert_equal bundle, round_trip

    changed = JSON.parse(JSON.generate(report))
    changed["status"] = "incomplete"
    changed_bundle = RailsFormal::AppRuleRecovery.export_review_bundle(changed)
    refute_equal bundle.fetch("report_sha256"), changed_bundle.fetch("report_sha256")
    assert_equal false, changed_bundle.fetch("normative_approved")

    assert_raises(ArgumentError) { RailsFormal::AppRuleRecovery.export_review_bundle(nil) }
    assert_raises(ArgumentError) { RailsFormal::AppRuleRecovery.export_review_bundle([]) }
    assert_raises(ArgumentError) { RailsFormal::AppRuleRecovery.export_review_bundle("report") }
  end

  def test_signed_review_bundle_verification_accepts_only_bound_human_ed25519_approval
    report = {
      "kind" => "ruby_lemma_app_rule_recovery",
      "status" => "recovered_hypotheses",
      "normative_approved" => false,
      "capability_boundary_summary" => {
        "schema_version" => 1,
        "normative_approved" => false,
        "coverage_counts" => {
          "proved_in_lean_count" => 0,
          "matched_on_probes_count" => 0,
          "unapproved_hypotheses_count" => 1,
          "unsupported_count" => 0,
          "unknown_count" => 0
        },
        "unproved_boundaries" => ["automatic_normative_business_rule_approval"]
      },
      "review_queue" => [
        { "target_id" => "spec/price_spec.rb#Policy.ok?", "status" => "candidates_generated",
          "reason" => "normative_approval_required", "normative_approved" => false }
      ]
    }
    bundle = RailsFormal::AppRuleRecovery.export_review_bundle(report)
    assert_equal false, bundle.fetch("normative_approved")
    assert_equal true, bundle.fetch("requires_human_signature")
    keypair = RailsFormal::ApprovalCli.generate_keypair
    target_id = bundle.fetch("review_items").first.fetch("target_id")
    now = Time.utc(2026, 12, 24, 12, 0, 0)
    base_attrs = {
      approver: "human.reviewer",
      rationale: "Reviewed the recovered hypothesis evidence and approves this rule.",
      approved_at: "2026-12-24T00:00:00Z",
      decision_kind: "general_rule_approval",
      domain: "app_rule_recovery",
      subject_binding: { "report_sha256" => bundle.fetch("report_sha256") },
      approved_rule_id: target_id,
      approval_id: "approval-001"
    }
    sign = lambda do |overrides = {}|
      record = RailsFormal::ApprovalCli.build_record(**base_attrs.merge(overrides))
      RailsFormal::ApprovalCli.sign_record(record, private_key: keypair.fetch("private_key"))
    end
    verify = lambda do |candidate_bundle, record, public_key: keypair.fetch("public_key_pem")|
      RailsFormal::AppRuleRecovery.verify_signed_review_bundle(
        candidate_bundle, approval_record: record, public_key: public_key, now: now
      )
    end
    assert_rejected = lambda do |result, label|
      assert_equal false, result.fetch("verified"), "#{label}: #{result.inspect}"
      assert_equal false, result.fetch("normative_approved"), "#{label}: #{result.inspect}"
    end

    signed = sign.call
    verified = verify.call(bundle, signed)
    assert_equal true, verified.fetch("verified"), verified.inspect
    assert_equal true, verified.fetch("normative_approved")
    assert_equal "human.reviewer", verified.fetch("approver")
    assert_equal "approval-001", verified.fetch("approval_id")
    assert_equal target_id, verified.fetch("target_id")
    assert_equal bundle.fetch("report_sha256"), verified.fetch("report_sha256")
    assert_equal false, bundle.fetch("normative_approved")

    tampered_bundle = Marshal.load(Marshal.dump(bundle))
    tampered_bundle["report_sha256"] = Digest::SHA256.hexdigest("tampered report")
    assert_rejected.call(verify.call(tampered_bundle, signed), "tampered report digest")

    invalid_digest_bundle = Marshal.load(Marshal.dump(bundle))
    invalid_digest_bundle["report_sha256"] = "not-a-digest"
    assert_rejected.call(verify.call(invalid_digest_bundle, signed), "invalid report digest format")

    wrong_keypair = RailsFormal::ApprovalCli.generate_keypair
    assert_rejected.call(verify.call(bundle, signed, public_key: wrong_keypair.fetch("public_key_pem")), "wrong public key")

    %w[ci agent].each do |bot|
      bot_record = sign.call(approver: bot)
      assert_rejected.call(verify.call(bundle, bot_record), "bot approver #{bot}")
    end

    unknown_target = sign.call(approved_rule_id: "spec/price_spec.rb#Unknown.method")
    assert_rejected.call(verify.call(bundle, unknown_target), "unknown target id")

    mismatched_binding = sign.call(subject_binding: { "report_sha256" => Digest::SHA256.hexdigest("other") })
    assert_rejected.call(verify.call(bundle, mismatched_binding), "mismatched subject binding")

    unsigned = RailsFormal::ApprovalCli.build_record(**base_attrs)
    refute unsigned.key?("signature")
    assert_rejected.call(verify.call(bundle, unsigned), "unsigned approval")

    assert_rejected.call(
      RailsFormal::AppRuleRecovery.verify_signed_review_bundle(
        nil, approval_record: signed, public_key: keypair.fetch("public_key_pem"), now: now
      ),
      "non-object bundle"
    )
  end

  def test_rails_example_recovery_review_bundle_stays_unapproved
    report = RailsFormal::AppRuleRecovery.recover(EXAMPLE)
    assert_equal "ruby_lemma_app_rule_recovery", report.fetch("kind")
    assert_equal false, report.fetch("normative_approved")
    assert_equal false, report.dig("capability_boundary_summary", "normative_approved")
    assert_equal false, report.dig("cross_layer_consistency", "normative_approved")
    assert report.fetch("review_queue").all? { |row| row.fetch("normative_approved") == false }
    bundle = RailsFormal::AppRuleRecovery.export_review_bundle(report)
    assert_equal "specyomi_human_review_bundle", bundle.fetch("kind")
    assert_equal false, bundle.fetch("normative_approved")
    assert_equal true, bundle.fetch("requires_human_signature")
    items = bundle.fetch("review_items")
    refute_empty items
    assert items.all? { |item| item.fetch("normative_approved") == false }
    assert items.all? { |item| item.fetch("approval_cli_action") == "requires_explicit_human_ed25519_approval" }
  end

  def test_diff_review_bundles_detects_changes_and_invalidates_prior_approvals
    report = {
      "kind" => "ruby_lemma_app_rule_recovery",
      "status" => "recovered_hypotheses",
      "normative_approved" => false,
      "capability_boundary_summary" => {
        "schema_version" => 1,
        "normative_approved" => false,
        "unproved_boundaries" => ["automatic_normative_business_rule_approval"]
      },
      "review_queue" => [
        { "target_id" => "spec/policy_spec.rb#Policy.keep", "status" => "candidates_generated",
          "reason" => "normative_approval_required", "normative_approved" => false },
        { "target_id" => "spec/policy_spec.rb#Policy.remove", "status" => "unsupported_input",
          "reason" => "unsupported_boundary", "normative_approved" => false },
        { "target_id" => "spec/policy_spec.rb#Policy.change", "status" => "candidates_generated",
          "reason" => "conflict_detected", "normative_approved" => false, "witness_input" => [1] }
      ]
    }
    bundle = RailsFormal::AppRuleRecovery.export_review_bundle(report)

    identical = RailsFormal::AppRuleRecovery.diff_review_bundles(bundle, bundle)
    assert_equal 1, identical.fetch("schema_version")
    assert_equal "specyomi_review_bundle_diff", identical.fetch("kind")
    assert_equal false, identical.fetch("normative_approved")
    assert_equal bundle.fetch("report_sha256"), identical.fetch("previous_report_sha256")
    assert_equal bundle.fetch("report_sha256"), identical.fetch("current_report_sha256")
    assert_equal false, identical.fetch("report_changed")
    assert_equal false, identical.fetch("prior_approvals_invalidated")
    assert_empty identical.fetch("added_items")
    assert_empty identical.fetch("removed_items")
    assert_empty identical.fetch("changed_items")
    assert_equal bundle.fetch("review_items"), identical.fetch("unchanged_items")

    digest_only = Marshal.load(Marshal.dump(bundle))
    digest_only["report_sha256"] = Digest::SHA256.hexdigest("different report")
    report_changed = RailsFormal::AppRuleRecovery.diff_review_bundles(bundle, digest_only)
    assert_equal true, report_changed.fetch("report_changed")
    assert_equal true, report_changed.fetch("prior_approvals_invalidated")
    assert_empty report_changed.fetch("added_items")
    assert_empty report_changed.fetch("removed_items")
    assert_empty report_changed.fetch("changed_items")
    assert_equal bundle.fetch("review_items"), report_changed.fetch("unchanged_items")
    assert_equal false, report_changed.fetch("normative_approved")

    item_changed = Marshal.load(Marshal.dump(bundle))
    items = item_changed.fetch("review_items")
    items.reject! { |item| item["target_id"] == "spec/policy_spec.rb#Policy.remove" }
    changed_item = items.find { |item| item["target_id"] == "spec/policy_spec.rb#Policy.change" }
    changed_item["status"] = "counterexample"
    items << {
      "target_id" => "spec/z_spec.rb#Zed.run", "status" => "unknown",
      "reason" => "ambiguity_or_unknown", "normative_approved" => false,
      "approval_cli_action" => "requires_explicit_human_ed25519_approval"
    }
    items << {
      "target_id" => "spec/a_spec.rb#Added.one", "status" => "unknown",
      "reason" => "ambiguity_or_unknown", "normative_approved" => false,
      "approval_cli_action" => "requires_explicit_human_ed25519_approval"
    }
    diff = RailsFormal::AppRuleRecovery.diff_review_bundles(bundle, item_changed)
    assert_equal false, diff.fetch("report_changed")
    assert_equal true, diff.fetch("prior_approvals_invalidated")
    assert_equal false, diff.fetch("normative_approved")
    assert_equal %w[spec/a_spec.rb#Added.one spec/z_spec.rb#Zed.run],
                 diff.fetch("added_items").map { |item| item.fetch("target_id") }
    assert_equal ["spec/policy_spec.rb#Policy.remove"],
                 diff.fetch("removed_items").map { |item| item.fetch("target_id") }
    assert_equal ["spec/policy_spec.rb#Policy.keep"],
                 diff.fetch("unchanged_items").map { |item| item.fetch("target_id") }
    assert_equal 1, diff.fetch("changed_items").length
    changed = diff.fetch("changed_items").first
    assert_equal "spec/policy_spec.rb#Policy.change", changed.fetch("target_id")
    assert_equal "conflict_detected", changed.fetch("reason")
    assert_equal "candidates_generated", changed.dig("previous", "status")
    assert_equal "counterexample", changed.dig("current", "status")

    malformed_bundles = [
      nil,
      [],
      "bundle",
      bundle.merge("kind" => "wrong_kind"),
      bundle.merge("schema_version" => 2),
      bundle.merge("report_sha256" => "not-a-digest"),
      bundle.merge("report_sha256" => "A" * 64),
      bundle.merge("review_items" => "not-an-array"),
      bundle.merge("review_items" => [{ "target_id" => "ok" }, "not-a-hash"])
    ]
    malformed_bundles.each do |malformed|
      assert_raises(ArgumentError) { RailsFormal::AppRuleRecovery.diff_review_bundles(malformed, bundle) }
      assert_raises(ArgumentError) { RailsFormal::AppRuleRecovery.diff_review_bundles(bundle, malformed) }
    end
  end

  def test_audit_capability_maturity_multi_model_separates_supported_and_unsupported
    report = {
      "kind" => "ruby_lemma_app_rule_recovery",
      "status" => "incomplete",
      "normative_approved" => false,
      "capability_boundary_summary" => {
        "schema_version" => 1,
        "normative_approved" => false,
        "proved_in_lean" => ["spec/policy_spec.rb#Policy.ok?", "spec/policy_spec.rb#Policy.ok?"],
        "matched_on_probes" => ["Widget", "Widget"],
        "unapproved_hypotheses" => ["spec/policy_spec.rb#Hypothesis.check"],
        "unsupported" => ["UnsupportedModel"],
        "unknown" => ["Unknown.run", "Unknown.run"],
        "unproved_boundaries" => ["b_boundary", "a_boundary", "a_boundary"]
      }
    }
    audit = RailsFormal::AppRuleRecovery.audit_capability_maturity(report)
    assert_equal 1, audit.fetch("schema_version")
    assert_equal "specyomi_capability_maturity_audit", audit.fetch("kind")
    assert_equal false, audit.fetch("normative_approved")
    assert_equal "incomplete", audit.fetch("recovery_status")
    assert_equal ["spec/policy_spec.rb#Policy.ok?"], audit.fetch("proved_in_lean")
    assert_equal ["Widget"], audit.fetch("matched_on_probes")
    assert_equal ["spec/policy_spec.rb#Hypothesis.check"], audit.fetch("unapproved_hypotheses")
    assert_equal ["UnsupportedModel"], audit.fetch("unsupported")
    assert_equal ["Unknown.run"], audit.fetch("unknown")
    assert_equal true, audit.fetch("has_unproved_or_unsupported")
    assert_equal %w[a_boundary b_boundary], audit.fetch("unproved_boundaries")
    counts = audit.fetch("counts")
    assert_equal 1, counts.fetch("proved_in_lean_count")
    assert_equal 1, counts.fetch("matched_on_probes_count")
    assert_equal 1, counts.fetch("unapproved_hypotheses_count")
    assert_equal 1, counts.fetch("unsupported_count")
    assert_equal 1, counts.fetch("unknown_count")
    assert_equal 2, counts.fetch("unproved_boundaries_count")
    buckets = %w[proved_in_lean matched_on_probes unapproved_hypotheses unsupported unknown].map { |key| audit.fetch(key) }
    buckets.combination(2).each { |left, right| assert_empty left & right }

    clean = RailsFormal::AppRuleRecovery.audit_capability_maturity(
      "kind" => "ruby_lemma_app_rule_recovery",
      "status" => "recovered_hypotheses",
      "capability_boundary_summary" => {
        "proved_in_lean" => ["spec/policy_spec.rb#Policy.ok?"],
        "matched_on_probes" => ["Widget"],
        "unproved_boundaries" => ["arbitrary_rails_application_verification"]
      }
    )
    assert_equal false, clean.fetch("normative_approved")
    assert_equal false, clean.fetch("has_unproved_or_unsupported")
    assert_empty clean.fetch("unapproved_hypotheses")
    assert_empty clean.fetch("unsupported")
    assert_empty clean.fetch("unknown")
    assert_equal ["arbitrary_rails_application_verification"], clean.fetch("unproved_boundaries")

    [nil, [], "report", {}, { "capability_boundary_summary" => [] }].each do |malformed|
      assert_raises(ArgumentError) { RailsFormal::AppRuleRecovery.audit_capability_maturity(malformed) }
    end
  end
end
