# frozen_string_literal: true

require_relative "ledger_account"

RSpec.shared_examples "a non-negative balance invariant" do
  it "keeps balance non-negative" do
    expect(account.positive_balance?).to be_truthy
  end
end

RSpec.describe NeutralLedgerAccount do
  let(:initial_yen) { 1_000 }
  subject(:account) { described_class.new(initial_yen) }

  before do
    account.deposit(500)
  end

  include_examples "a non-negative balance invariant"

  it "increases balance via change matcher and keeps last_note nil" do
    expect { account.deposit(200) }.to change { account.balance_yen }.by(200)
    expect(account.last_note).to eq(nil)
    expect(account.positive_balance?).to be_truthy
  end

  it "raises InsufficientFundsError on over-withdrawal" do
    expect { account.withdraw(5_000) }.to raise_error(NeutralLedgerAccount::InsufficientFundsError)
  end
end
