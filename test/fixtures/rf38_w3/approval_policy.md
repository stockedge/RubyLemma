# Neutral approval policy fixture

This is a synthetic, publicly shareable policy used only to exercise the
RF38.W3 mutation-evidence connection. It contains no customer or internal data.

1. A request is denied when `blocked` is true.
2. A request is denied when `requester_id == approver_id`.
3. A request is denied when `amount_cents` is negative.
4. A request is approved exactly when it is not denied and
   `amount_cents <= limit_cents`.
