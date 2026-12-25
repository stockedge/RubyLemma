# frozen_string_literal: true

require "json"
require "minitest/autorun"
require_relative "../lib/rails_formal/ruby_mission_audit"

class RubyMissionAuditTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  A = RailsFormal::RubyMissionAudit

  def test_phase0_mission_state_covers_all_phases_with_valid_states_and_honest_blockers
    state = A.build_state(repo_root: ROOT, execute_baselines: false)
    assert_equal true, A.validate_state!(state)
    assert_equal "ruby_rails_ecosystem_only", state["mission_scope"]
    assert_equal true, state["non_ruby_languages_preserved_untouched"]
    assert state["feature_count"] >= 12

    by_id = state["features"].to_h { |f| [f["feature_id"], f] }
    assert by_id.key?("RUBY-VS-01")
    assert by_id.key?("RUBY-P2-CRUBY-YARV")
    assert by_id.key?("RUBY-P6-AR-SQL")
    assert_equal "blocked", by_id.fetch("RUBY-P11-COMPREHENSION")["status"]
  end
end
