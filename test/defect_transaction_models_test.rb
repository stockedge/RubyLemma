# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/defect_transaction_models"

class DefectTransactionModelsTest < Minitest::Test
  def test_transaction_models
    report = DefectTransactionModels.run
    rows = report.fetch(:cases)
    assert_equal 72, rows.size
    assert_equal 5, rows.map { |r| r[:scenario] }.uniq.size
    assert_equal rows.size, rows.map { |r| [r[:scenario], r[:steps]] }.uniq.size
    assert_equal 6, rows.count { |r| r[:scenario] == "toctou_race" && r[:steps].size == 4 }
    assert_equal 4, rows.count { |r| r[:scenario] == "toctou_race" && r[:buggy] != r[:fixed] }
    rows.each do |r|
      assert_equal r[:model], r[:fixed], r.inspect
      assert_equal r[:expected_difference], r[:buggy] != r[:fixed], r.inspect
    end
  end
end
