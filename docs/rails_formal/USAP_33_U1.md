# USAP.33.U1 trusted live fuzzing

`verification_plan` and `verification_ci` never execute Ruby from serialized
property fields by default. Trusted tooling can explicitly enable the
supplemental probe and provide its own trusted root:

```ruby
report = RailsFormal::VerificationPortfolio.verification_plan(
  registry,
  allow_live_fuzzing: true,
  live_fuzzing_root: File.expand_path("fixtures", __dir__)
)
```

Use the same two caller supplied keywords with `verification_ci` when the
supplemental observation is wanted there. The root is not read from the
registry. The source must resolve inside that root after symlink resolution.
Live fuzz results remain supplemental and do not change required method status
or strict CI status.

## USAP.33.U1 next slice: bounded integer abstract interpretation

The portfolio also has a suggestion-only `abstract_interpretation` method. A
trusted caller can opt into its current narrow executable slice:

```ruby
report = RailsFormal::VerificationPortfolio.verification_plan(
  registry,
  allow_live_abstract_interpretation: true
)
```

A property's `live_abstract_interpretation` config supplies an expression, its
single variable name, a closed integer `domain` of at most 10,001 values, a
closed `expected_interval`, and an `expectation_source` description. The
restricted `SpecExpression` IR accepts integer literals, that variable, unary
minus, addition, subtraction, and multiplication. The abstract interval
interpreter computes an interval; an independent concrete Ruby interpretation
of the parsed IR enumerates every value in the declared domain and checks
containment and reachability of both abstract extrema. The claimed interval
must also equal the concrete reachable extrema. A sound but wider abstract interval
is `unknown`, with unreachable abstract extrema reported and no input fabricated as a
counterexample. If the expected interval is wider than the concrete reachable range,
the report is also `unknown` and names each missing expected extremum alongside
`domain_exhausted: true`; it never attributes a missing extremum to an individual input.
Only a concrete output outside the expected interval is an expectation counterexample.
Supplied `observed_outputs` are rejected even when an expression is also present.
Parse errors and unsupported expression forms are rejected as `InvalidPlan` before
evaluation. Division, remainder,
comparisons, booleans, multiple variables, incomplete domains, and unsupported
forms are rejected. The result records
the expression digest, domain, abstract and concrete intervals, case count,
input digest, missing or unreachable extrema, and a concrete input only for a
concrete output that violates the expected interval.

This is bounded evidence over the declared finite domain, not a proof outside
it. `expectation_source` is provenance text and does not establish
organizational independence by itself.

The opt-in keyword is also available on `verification_ci`. Disabled properties
remain `not_run`; enabled results stay supplemental, never satisfy required
methods, and never promote strict CI. The threshold fuzz path and its root
validation are unchanged.

Focused regressions include forged `observed_outputs` rejection, unsupported and
malformed syntax, the `x - x` sound-overapproximation case, and missing expected
extrema after complete domain enumeration.
This does not prove organizational independence of the expected interval.
Larger domains, solver integration, independently reviewed oracle provenance,
and the #176/#177/#180 acceptance criteria remain open.

## Live symbolic execution for RF36 approval identity

The supplemental `symbolic_execution` method has an opt-in bounded slice for
`rf36_neutral_leave_approval_v1`. Call `verification_plan` or
`verification_ci` with `allow_live_symbolic_execution: true`. The registry may
provide only the property identifier and finite `actor_ids` / `requester_ids`
integer sets (1–32 unique values each). It cannot provide Ruby, SMT, a command,
or an implementation path. The runner checks the trusted root's
`test/fixtures/rf36/neutral_policy.rb` digest against this checkout's reviewed
source before invoking Z3 with internally generated SMT-LIB and a five-second
solver timeout.

One Ruby subprocess loads the digest-pinned fixture and evaluates every
configured manager/requester pair into its actual Boolean truth table. SMT uses
a symbolic lookup into that table and asks whether its output differs from the
independent identity-inequality oracle. Shared IDs alone do not establish a
disagreement. A SAT model must parse completely, remain in the configured
domain, report the same Boolean as the Ruby row, and then be rerun in a fresh
Ruby subprocess against the digest-pinned checkout fixture. The replay must
match the model and independently established oracle disagreement. Invalid,
out-of-domain, malformed, trailing-garbage, or spurious models are `unknown`.
Negative integer identities use SMT-LIB integer terms and are parsed back from
Z3's `(- n)` model form. UNSAT is checked against the complete
Ruby-evaluated pair table, so it becomes a counterexample if any implementation
output disagrees with the oracle, even when a solver reports UNSAT. The
`independent_oracle_denied` witness field is derived from the oracle's actual
Boolean result. Solver absence, timeouts, source mismatch, invalid Ruby outputs,
or malformed solver output never pass. Results remain supplemental and do not
satisfy required methods or promote strict CI. This slice does not model tenant,
role, balance, database, or arbitrary Rails behavior.
