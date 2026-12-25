# frozen_string_literal: true

class LeaveTest
  def test_forbids_unauthorized_approval
    assert_equal 403, status
  end

  def test_calculates_leave_balance
    assert_equal 30, fee
  end

  def test_approves_leave_request_idempotently
    assert_equal 200, status
  end
end
