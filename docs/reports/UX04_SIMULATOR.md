# UX-04 executable specification simulator (#42)

The simulator is implemented by `RailsFormal::SpecViews::Simulator` and the
`tools/spec_views.rb simulate` command. It has three distinct evidence levels,
and it never upgrades one into another:

| Evidence level | How it is produced | What it means |
|---|---|---|
| `declared_model` | A Quint projection or a declared transition model | Expected/model behavior only. Rails is not executed. |
| `recorded_trace` / `recorded_fixture` | A checked-in trace or counterexample replay | A recorded observation. It is not evidence about the current implementation. |
| `live_rails` | `RailsFormal::ReplayEvidence.verify` re-executes a registered trusted runner | A fresh Rails/SQLite execution of the selected trace, bound to the current trace/model/implementation digests and commit. |

## Commands

```bash
# Interactive, real Quint projection: states, enabled actions, guarded transitions.
ruby tools/spec_views.rb simulate --quint rails_example/quint/rails_core.qnt
# In the REPL: enabled, do create, state, diff, scope, quit

# Recorded trace replay and counterexample explanation.
ruby tools/spec_views.rb simulate --trace test/fixtures/spec_views/trace.json \
  --counterexample test/fixtures/spec_views/async_counterexample.json \
  --script 'state,step,diff,explain,replay,scope'

# Live claim. The runner is executed again; the claim is not trusted by itself.
ruby tools/spec_views.rb simulate \
  --trace test/fixtures/spec_views/leave_itf.json \
  --live-replay /tmp/leave-live-claim.json \
  --script 'replay,scope'
```

A live claim names a registered runner and the selected input:

```json
{
  "runner": "rails_itf_replay",
  "trace": "test/fixtures/spec_views/leave_itf.json",
  "total_days": 4,
  "model": "rails_example/quint/rails_core.qnt",
  "commit": "<current git HEAD>",
  "trace_sha256": "<sha256 of the normalized trace>",
  "model_sha256": "<sha256 of the normalized model>",
  "implementation_sha256": "<sha256 of the normalized controller>",
  "initial_state": { "used": 0, "total": 4 }
}
```

The verifier re-runs `tools/replay_quint_trace.rb` against the current
workspace. It rejects or marks stale:

- hand-written provenance flags without a registered runner,
- a different trace or a different action/argument sequence,
- arbitrary trace/model/implementation hashes,
- a stale model or implementation commit,
- an execution that exits non-zero, times out, or has no observed steps,
- observed values that disagree with the decoded Quint/ITF trace.

`live` is true only when the fresh execution and every check succeeded. A
mismatch is shown as `status: mismatch` with the expected/observed values in
`comparison.mismatches`; a failed execution is `status: failed`; neither is a
successful simulation.

## Counterexamples and condition changes

`explain` prints the property, the concrete initial state, each action with its
inputs, the first violating state, and the changed business attributes. A
counterexample is called minimal only when a reverified minimization artifact
(`minimization.reverified`, integer `actions_removed`/`values_rewritten`) and a
reproduced replay are present. Otherwise `minimality.status` is `unverified`
and `minimal_actions` is null, even if the artifact contains a
`minimal_actions` hint. `RailsFormal::VerificationPortfolio.minimize_counterexample`
(#37) produces the accepted artifact shape.

Any `step`, `back`, `reset`, `do`/`apply`/`transition`, or `set` changes the
selected state/sequence and invalidates the old live replay. The next `replay`
returns `stale`; the scope states `replay_status: stale`,
`observed_behavior: not_observed`, and does not expose a live result until a
fresh claim is verified.

## Explicit boundaries

- Live replay covers one finite selected ITF trace on SQLite. It is not a proof
  over all traces and it does not prove Quint/Lean/Rails refinement.
- Rails callbacks, SQL isolation, jobs, queues, wall-clock deadlines, and
  external services are outside the simulator and the replay adapter.
- The #52 verified-execution-evidence path is not consumed while #52 is open;
  the implemented path is direct re-execution by the registered runner.
- Hosted-CI success and independent G2 review are separate merge/close gates.

Regression coverage: `test/review_42_simulator_test.rb` (real Quint ITF
generation, real Rails replay, forged/stale/failed negative cases, condition
invalidation, #37 minimization, CLI labeling) and the simulator cases in
`test/spec_views_test.rb`. Neutral fixtures only.
