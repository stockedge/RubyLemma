# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/defect_concurrent_approval"

class DefectConcurrentApprovalTest < Minitest::Test
  def test_worker_errors_and_duplicate_replies_are_not_detections
    queue = Queue.new
    queue << [0, SQLite3::BusyException.new("database is locked")]
    assert_raises(SQLite3::BusyException) { DefectConcurrentApproval.collect(queue, [0, 1]) }
    2.times { queue << [0, :ready] }
    assert_raises(RuntimeError) { DefectConcurrentApproval.collect(queue, [0, 1]) }
  end

  def test_two_connections_and_durable_state
    report = DefectConcurrentApproval.run
    runs = report.fetch(:runs)
    assert_equal 16, runs.length
    assert_equal 16, runs.map { |r| r.values_at(:mode, :balance, :schedule) }.uniq.size
    runs.each do |r|
      assert_equal 2, r.fetch(:connections).uniq.length
      assert_equal 4, r.fetch(:events).length
      if r[:schedule] == "parallel"
        assert_equal [r[:balance]] * 2, r[:events].first(2).map { |e| e.fetch("observed_balance") }
      end
      state = r.fetch(:durable)
      assert_equal state[:approved], state[:audited]
      assert_equal r[:balance] - state[:approved].length, state[:balance]
    end
    fixed = runs.find { |r| r[:mode] == "fixed" && r[:balance] == 1 && r[:schedule] == "parallel" }
    assert_equal 1, fixed[:durable][:rejected].size
    assert_equal [1, 2], (fixed[:durable][:approved] + fixed[:durable][:rejected]).sort
    altered = fixed.merge(durable: fixed[:durable].merge(audited: fixed[:durable][:rejected]))
    assert_raises(RuntimeError) { DefectConcurrentApproval.check!(altered, {}) }
    failures = runs.select { |r| r[:durable][:balance].negative? }
    assert_equal 5, failures.size
    assert_equal ["buggy"], failures.map { |r| r[:mode] }.uniq
    assert_equal 1, failures.count { |r| r[:schedule] == "parallel" }
  end
end
