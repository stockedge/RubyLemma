# frozen_string_literal: true

require "json"
require "minitest/autorun"

# Verifies the final independent G4 review artifact for #34.
class G4Review34Test < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  PATH = File.join(ROOT, "rails_formal/assurance/g4_review_34.json")

  def test_review_artifact_is_complete_and_verified
    document = JSON.parse(File.read(PATH, encoding: "utf-8"))
    assert_equal "rails_formal_g4_review", document.fetch("kind")
    assert_equal "independent-g4-reviewer-34", document.dig("reviewer", "identity")
    issue = document.fetch("issues").find { |row| row.fetch("number") == 34 }
    refute_nil issue
    assert_equal "verified", issue.fetch("verdict")
    assert_empty Array(issue["blockers"])
    assert_equal 14, issue.fetch("criteria").length
    assert issue.fetch("criteria").all? { |criterion| criterion.fetch("verdict") == "verified" }
    issue.fetch("criteria").each do |criterion|
      refute_empty criterion.fetch("reason").to_s
    end
  end
end
