# frozen_string_literal: true

class MinitestExampleTest < Minitest::Test
  def test_approval_status
    assert_equal 200, response.status
    assert_includes response.headers, "x-request-id"
  end

  def test_raised_error
    assert_raises(ActiveRecord::RecordInvalid) { approve(owner: nil) }
  end

  def test_unsupported_assertion
    assert_respond_to response, :status
  end
end
