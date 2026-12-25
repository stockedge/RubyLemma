# frozen_string_literal: true

# Neutral integer amount approval rule (JPY) for Work 1 (#200 W-RF03.1).
class NeutralAmountApprovalRule
  MAX_AUTO_APPROVAL_YEN = 100_000

  def self.approvable?(amount_yen)
    return false unless amount_yen.is_a?(Integer)

    amount_yen >= 0 && amount_yen <= MAX_AUTO_APPROVAL_YEN
  end
end
