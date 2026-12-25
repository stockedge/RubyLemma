# frozen_string_literal: true

# Neutral stateful ledger account fixture for Work 1 extended extractor.
class NeutralLedgerAccount
  class InsufficientFundsError < StandardError; end

  attr_reader :balance_yen, :last_note

  def initialize(initial_yen = 0)
    @balance_yen = initial_yen
    @last_note = nil
  end

  def deposit(amount_yen)
    raise ArgumentError, "amount must be positive" unless amount_yen.is_a?(Integer) && amount_yen.positive?

    @balance_yen += amount_yen
  end

  def withdraw(amount_yen)
    raise InsufficientFundsError, "insufficient funds" if amount_yen > @balance_yen

    @balance_yen -= amount_yen
  end

  def positive_balance?
    @balance_yen.positive?
  end
end
