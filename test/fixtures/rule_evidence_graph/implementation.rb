# frozen_string_literal: true

# Neutral implementation fixture for business rule BR1.
def within_balance?(used, total)
  used <= total
end
