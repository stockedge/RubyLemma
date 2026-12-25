# W-RF02.2 neutral priority-defect fixtures

These fixtures contain only neutral artificial examples for issue #199
W-RF02.2: tenant isolation, authorization, scope/NULL, boundary values,
double approval, transaction rollback, idempotency, concurrency,
post-commit job enqueue, and cache invalidation.

- `neutral_feature_app/app.rb` implements the neutral feature behaviors used by
  the independent Minitest file `test/priority_defect_features_test.rb`.
- `reviewer_keys.json` is a neutral test-only HMAC key for verifying the signed
  normative approvals in `rails_formal/defects/priority_classes.json`. It is
  not real key material or a production approval secret.

No customer, employer, or proprietary source, names, or data are included.
