# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/generic_regression_generator"

class GenericRegressionGeneratorTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  G = RailsFormal::GenericRegressionGenerator

  def test_generated_regression_test_actually_fails_on_upstream_before_and_passes_on_upstream_after
    upstream_dir = File.join(ROOT, "external_evaluations", "phase1_repro", "lobsters_defect_12", "upstream")
    before_path = File.join(upstream_dir, "keystore_before.rb")
    after_path = File.join(upstream_dir, "keystore_after.rb")

    spec = {
      "test_class_name" => "LobstersKeystoreCounterexampleTest",
      "test_method_name" => "test_minimal_counterexample_zero_delta",
      "target_class" => "Keystore",
      "target_method" => "incremented_value_for",
      "schema_ruby" => <<~'RUBY',
        create_table "keystores", force: :cascade do |t|
          t.string "key", limit: 50, default: "", null: false
          t.bigint "value"
          t.index ["key"], name: "key", unique: true
        end
      RUBY
      "initial_db_setup_ruby" => <<~'RUBY',
        Keystore.delete_all
        Keystore.put("user:1:stories_deleted", 0)
      RUBY
      "operation_ruby" => <<~'RUBY',
        ret = Keystore.incremented_value_for("user:1:stories_deleted", 0)
        persisted = Keystore.value_for("user:1:stories_deleted")
        [ret, persisted]
      RUBY
      "observed_expression" => "result",
      "expected_value" => [0, 0]
    }

    res = G.generate_and_verify(
      spec: spec,
      before_source_path: before_path,
      after_source_path: after_path,
      repo_root: ROOT
    )

    assert_equal true, res["fails_before_and_passes_after"], res.inspect
    assert_equal false, res.dig("before_run", "passed")
    refute_equal 0, res.dig("before_run", "exit_code")
    assert_includes res.dig("before_run", "stdout_summary"), "1 failures"
    assert_equal true, res.dig("after_run", "passed")
    assert_equal 0, res.dig("after_run", "exit_code")
    assert_includes res.dig("after_run", "stdout_summary"), "0 failures"
  end
end
