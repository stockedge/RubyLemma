require "minitest/autorun"
require "minitest/mock"

class MinitestMockContractTest < Minitest::Test
  def test_expected_call_is_consumed_and_verified
    mock = Minitest::Mock.new
    mock.expect(:lookup, :ok, [7])
    assert_equal :ok, mock.lookup(7)
    mock.verify
  end

  def test_wrong_arguments_raise_before_the_assertion_and_verification
    mock = Minitest::Mock.new
    mock.expect(:lookup, :ok, [7])
    assert_equal :ok, mock.lookup(8)
    mock.verify
  end

  def test_unconsumed_expectation_fails_during_verification
    mock = Minitest::Mock.new
    mock.expect(:lookup, :ok, [7])
    mock.verify
    assert true
  end
end
