# frozen_string_literal: true

require "json"
require "minitest/autorun"

# Verifies that the independent G4 review artifact is complete and internally
# consistent. It does not replace the review; it binds the reviewed verdicts to
# an executable check so the ledger can use test evidence for G4.
class G4ReviewTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  PATH = File.join(ROOT, "rails_formal/assurance/g4_review.json")

  def test_review_artifact_is_complete_and_consistent
    document = JSON.parse(File.read(PATH, encoding: "utf-8"))
    assert_equal "rails_formal_g4_review", document.fetch("kind")
    assert_equal "independent-g4-reviewer", document.dig("reviewer", "identity")
    issues = document.fetch("issues")
    assert_equal 10, issues.length

    verified = issues.select { |issue| issue.fetch("verdict") == "verified" }.map { |issue| issue.fetch("number") }.sort
    assert_equal [21, 31, 35, 49, 54, 60, 63], verified

    issues.each do |issue|
      assert_includes %w[verified rejected], issue.fetch("verdict")
      refute_empty issue.fetch("criteria")
      issue.fetch("criteria").each do |criterion|
        assert_includes %w[verified rejected], criterion.fetch("verdict")
        refute_empty criterion.fetch("reason").to_s
      end
      if issue.fetch("verdict") == "rejected"
        refute_empty issue.fetch("blockers")
        assert issue.fetch("criteria").any? { |criterion| criterion.fetch("verdict") == "rejected" }
      else
        assert issue.fetch("criteria").all? { |criterion| criterion.fetch("verdict") == "verified" }
      end
    end
  end
end
