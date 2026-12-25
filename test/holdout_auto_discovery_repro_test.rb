# frozen_string_literal: true

require "minitest/autorun"
require "json"
require_relative "../lib/rails_formal/holdout_auto_discovery_repro"

class HoldoutAutoDiscoveryReproTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)

  def test_prelocked_holdout_unknown_defect_auto_discovered_and_reproduced
    ev = RailsFormal::HoldoutAutoDiscoveryRepro.run(repo_root: REPO_ROOT, write_evidence: false)

    assert_equal "ConfirmedDefect", ev["classification"]
    assert_equal "unknown_auto_discovery_from_prelocked_holdout", ev["reproduction_category"]
    assert_equal true, ev["counted_as_unknown_auto_discovery"]
    assert_equal true, ev["source_authenticity_verified"]
    assert_operator ev.dig("autonomous_static_discovery", "match_count"), :>=, 1
    assert_equal({ "save_raises" => true }, ev.dig("counterexample_search", "minimal_counterexample", "minimized_input"))
    assert_equal false, ev.dig("counterexample_search", "minimal_counterexample", "observed", "record_timestamps_after")
    assert_equal true, ev.dig("normal_control", "passed")
    assert_equal true, ev.dig("generated_regression_run_on_upstream_source", "reproduces_failure_in_separate_process")
  end
end
