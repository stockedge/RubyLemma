# Neutral leave policy fixture

This is a synthetic, publicly shareable policy used only to exercise the
independent-oracle adapter. It contains no customer or internal data.

1. Only the request owner may approve or reject a request.
2. A request is accepted when `used + requested <= total`; otherwise it is
   rejected without changing `used`.
3. A request may only be approved after it has been submitted, and only once.
4. An approved request records `request_update`, `audit_insert`, and
   `transaction_commit`, in that order after the read effects.
5. A rejected request records `transaction_rollback` instead of a commit.
6. The converter preserves actor and request argument positions.
