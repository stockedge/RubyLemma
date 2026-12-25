# frozen_string_literal: true

require "minitest/autorun"
require_relative "ledger_account"

class NeutralLedgerAccountMinitest < Minitest::Test
  def setup
    @account = NeutralLedgerAccount.new(1_000)
  end

  def test_deposit_and_withdraw_expectations
    assert_equal 1_500, @account.deposit(500)
    refute_equal 0, @account.balance_yen
    assert_nil @account.last_note
  end

  def test_over_withdrawal_raises
    assert_raises(NeutralLedgerAccount::InsufficientFundsError) do
      @account.withdraw(2_000)
    end
  end
end
