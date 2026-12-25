# OSEM `registration_possible?` scoped check

This evaluation targets only `Event#registration_possible?` from
`openSUSE/osem` revision `88e51877fd10fe6c5c6818ecfaac07b315ec88de`.
It does not claim whole-repository Rails-to-Quint refinement.

The existing focused OSEM examples (`bundle exec rspec spec/models/event_spec.rb:175`) pass: 6 examples, 0 failures. The probe then called the actual Rails method for 192 inputs: all six event states
(`new`, `withdrawn`, `unconfirmed`, `confirmed`, `canceled`, `rejected`), both
`require_registration` values, limits `nil/0/1/2`, and registration counts
`0..3`. It replaced only the `registrations.count` source with a fixed value;
the method body came from OSEM's loaded `Event` class. Generated Quint tests
assert each observed return value. Lean proves, for arbitrary natural-number
limits/counts in this abstraction, that the abstract function is true exactly
when registration is required, state is confirmed, and either there is no limit
or the current count is below the limit.

Reproduce the live Rails-to-RubyCore/Quint/Lean evaluation from the OSEM checkout (with
its locked test bundle and isolated test DB). The checkout must be exactly the
revision above. Set `BUNDLE_PATH` if the bundle is installed outside Ruby's
default gem path; `OSEM_DB_HOST`, `OSEM_DB_PORT`, `OSEM_DB_USER`, and
`OSEM_DB_PASSWORD` are passed to the app's test database configuration.

```sh
mise exec ruby@3.4.13 -- env \
  BUNDLE_PATH=/path/to/installed/bundle \
  OSEM_DB_HOST=127.0.0.1 OSEM_DB_PORT=55432 \
  OSEM_DB_USER=postgres OSEM_DB_PASSWORD='<test-db-password>' \
  OSEM_ROOT=/path/to/osem OSEM_EVAL_OUTPUT=/tmp/osem-registration \
  ./external_evaluations/osem_registration_possible/run.sh
```

The isolated `osem_test` database must already be migrated. This runner reads
it through Rails and does not create, migrate, or delete databases.

The live runner additionally obtains the observations from OSEM Rails at
runtime. It extracts `Event#registration_possible?` from the pinned Git object
with Prism, substitutes the `registrations.count` association read with an
explicit input parameter, and asks RubyLean to emit the projected method's
Lean AST term. The term must match the checked-in projection artifact exactly.
`RubyCoreSemantics.lean` contains that emitted AST and proves by `rfl` that it
is definitionally equal to the AST used by the all-input RubyCore theorem. This
closes the source-body-to-modeled-AST structural connection for this pinned
method and this one explicit association substitution. The runner then
executes that projected body in RubyCore, requires RubyCore/CRuby agreement,
and compares both outputs to all Rails observations. Unsupported or changed
association dependencies and AST drift fail closed.

The normal repository gate validates the committed 192-row observation matrix,
regenerates the Quint model and checks it byte-for-byte, executes all 192 Quint
cases, and builds the Lean theorem. The live runner adds Rails and RubyCore
runtime checks against the pinned external checkout.

Observed live result on 2026-12-07: 192 Rails outputs, 192 Lean-checked input
observations, 192 Quint checks passed, and Lean kernel
accepted `registrationPossible_iff_spec` using only the standard `propext` axiom. The Lean theorem applies to all
`Nat` values and optional limits in the abstract model. The Ruby-to-abstraction
connection is tested on the finite matrix above. This does not model the real
ActiveRecord query, database concurrency, callbacks, controller behavior, or
all possible Ruby values; the rest of OSEM remains outside translator semantic
coverage.

Additionally, `RubyCoreSemantics.lean` proves that the extracted RubyCore AST
equals the abstract rule for every state, registration flag, optional Nat
limit, and Nat count, including every finite-limit comparison. The projection
equality theorem uses no axioms; the evaluator theorems use only the standard
`[propext, Classical.choice, Quot.sound]` set. This does not prove the meaning
of ActiveRecord's association query, database isolation/concurrency, callbacks,
controller behavior, or arbitrary Ruby/Rails/SQL execution.
