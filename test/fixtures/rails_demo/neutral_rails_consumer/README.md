# Neutral Rails consumer fixture

This is an independent, neutral Rails-style consumer app for Issue #198 W-RF01.3.
It models two tenants (`tenant_a`, `tenant_b`), two roles (`member`, `manager`),
request creation, approval, idempotent sync, and isolated database updates.

`Gemfile.lock` is fixed to the neutral Rails 8.0.5.2 dependency graph. The demo
runtime executes the consumer only inside an isolated copy with an isolated
database and network disabled by default. It never handles production data,
customer data, or secrets.
