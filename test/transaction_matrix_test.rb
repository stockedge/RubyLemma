# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/check_transaction_matrix"

class TransactionMatrixTest < Minitest::Test
  def commit_failure_observation
    {
      "classification" => "rolled_back",
      "failure_class" => "ActiveRecord::InvalidForeignKey",
      "initial_rows" => { "parents" => [], "children" => [] },
      "final_rows" => { "parents" => [], "children" => [] },
      "effects" => %w[begin write_parent write_child commit_attempt rollback]
    }
  end

  def test_commit_failure_validator_rejects_effect_order_and_partial_row_mutations
    assert TransactionMatrix.validate_commit_failure!(commit_failure_observation)

    reordered = commit_failure_observation.merge(
      "effects" => %w[begin write_parent write_child rollback commit_attempt]
    )
    assert_raises(ArgumentError) { TransactionMatrix.validate_commit_failure!(reordered) }

    partial = commit_failure_observation.merge(
      "final_rows" => { "parents" => [1], "children" => [] }
    )
    assert_raises(ArgumentError) { TransactionMatrix.validate_commit_failure!(partial) }
  end

  def after_commit_job_failure_observation
    {
      "classification" => "committed",
      "job_status" => "failed",
      "failure_class" => "RuntimeError",
      "initial_rows" => [],
      "final_rows" => [[1, "committed"]],
      "effects" => %w[begin write_row commit_attempt after_commit job_dispatch_attempt job_failure]
    }
  end

  def test_after_commit_job_failure_validator_rejects_premature_dispatch_and_false_rollback
    assert TransactionMatrix.validate_after_commit_job_failure!(after_commit_job_failure_observation)

    premature_dispatch = after_commit_job_failure_observation.merge(
      "effects" => %w[begin write_row job_dispatch_attempt commit_attempt after_commit job_failure]
    )
    assert_raises(ArgumentError) do
      TransactionMatrix.validate_after_commit_job_failure!(premature_dispatch)
    end

    false_rollback = after_commit_job_failure_observation.merge(
      "classification" => "rolled_back",
      "final_rows" => []
    )
    assert_raises(ArgumentError) do
      TransactionMatrix.validate_after_commit_job_failure!(false_rollback)
    end
  end
end
