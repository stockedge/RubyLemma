# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/gem_closure_classifier"

class GemClosureClassifierTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  C = RailsFormal::GemClosureClassifier

  def test_classifies_rails_example_gemfile_lock_closure_with_native_and_pure_ruby_gems
    report = C.analyze(app_root: File.join(ROOT, "rails_example"))
    assert report["total_gem_count"] >= 30, "expected >= 30 gems in rails_example/Gemfile.lock"
    assert report.dig("category_tally", "pure_ruby") >= 20
    assert report.dig("category_tally", "ruby_c") >= 2

    by_name = report["gems"].to_h { |g| [g["name"], g] }
    assert_equal "ruby_c", by_name.fetch("sqlite3")["category"]
    assert_equal "blocked", by_name.fetch("sqlite3")["proof_status"]
    assert_equal "pure_ruby", by_name.fetch("activerecord")["category"]
    assert_includes %w[direct transitive], by_name.fetch("activerecord")["reachability"]
  end
end
