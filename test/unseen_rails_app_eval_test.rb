# frozen_string_literal: true

require "minitest/autorun"
require "json"

class UnseenRailsAppEvalTest < Minitest::Test
  REPORT_PATH = File.expand_path("../rails_formal/evidence/work8_unseen_rails_spec_eval.json", __dir__)

  def test_unseen_rails_specs_evaluated_without_modifying_verifier
    assert File.file?(REPORT_PATH)
    doc = JSON.parse(File.read(REPORT_PATH, encoding: "utf-8"))

    assert_equal false, doc["verifier_modified_for_target"]
    assert_equal false, doc["counted_as_unknown_oss_defect_discovery"]
    assert_equal 2, doc.fetch("reports").length

    doc.fetch("reports").each do |r|
      assert_equal true, r["runtime_passed"], "#{r['spec_rel_path']} must pass in isolated RSpec"
      assert_operator r["total_expectations"], :>, 0
      assert_operator r["extracted_count"], :>, 0
      assert_equal 0, r["failed_expectations"]
    end
  end
end
