# ruby-lean Lean 4.36.0 fork status

Updated 2026-12-06 from a private ruby-lean working checkout, branch
`codex-features`. This records verification on the current dirty checkout;
it does not certify a clean checkout, a pushed branch, or the separate public
Ruby-to-Lean compiler as semantically complete. Private application code is
outside this repository and the public compiler.

## Verified

- `make check` completed with `make check: ALL CHECKS PASSED` on the current
  checkout. The run used Ruby 4.0.5 and Python 3.12.16 via `mise`, explicitly
  selected Ruby 4.0.5 for `RUBY_ORACLE`/`DIFFTEST_RUBY`, and used the installed
  actionlint 1.7.12 binary. `UV_NATIVE_TLS=true` and temporary uv cache/tool
  directories were needed in this environment.
- The model package built (172 jobs), and all books built (2,210 jobs). The
  full books build log contained no `sorryAx`. The metatheory audit reported
  only `propext`, `Classical.choice`, and `Quot.sound`.
- The soundness check proved all 131/131 registered typing rules. Its real
  corpus run had 261 CRuby/model agreements and no disagreements; the checker
  accepted 140/268 corpus programs and rejected all 46 required negatives.
- The independent comparator accepted the three soundness theorems after
  updating `replay-mutual-siblings.patch` for Lean 4.36's `addDeclCore` API.
  This machine lacks `bwrap`; the comparator reported `--inadvisably-no-sandbox`,
  so process isolation against a malicious solution was not established.
- Desugar unit tests: 929 runs, 1,351 assertions, 0 failures, 0 errors, 0 skips.
  Desugar bootstrap coverage remained at 1,211/1,282.
- Difftest unit tests: 232 passed; line and branch coverage met their recorded
  baselines. Latest tier 0 ran 1,287 programs: 1,093 agreed, 188 were
  unsupported, 6 were not compared, and 0 disagreed. This improves the recorded
  minimum of 1,087 agreements and maximum of 194 unsupported cases.
- The minimized regression corpus and tier 3 adversarial corpus agreed with
  CRuby. Feature loading agreed in all three scenarios. FastPower agreed for
  160/160 runs; LoopSum returned 4,950 in both systems. Strict documentation
  build passed.
- Latest `make books` built all 2,213 jobs and the full log contained no
  `sorryAx`. The Kont framing proofs were rebuilt; `applyKont_frame` and
  `unwind_frame` depend only on `propext`, `Classical.choice`, and `Quot.sound`.
- The soundness gate was rerun after aligning the typechecker JSON decoder with
  RubyCore export versions 6 and 7: 131/131 typing rules proved, 261 CRuby/model
  corpus agreements, zero disagreements, and 46/46 required negative cases
  rejected. The checker accepted 140/268 corpus programs.
- Public compiler verification passed Lean builds, the theorem axiom audit
  (536 user theorems and 3,054 generated lemmas), Ruby importer checks (5,014
  assertions; 4,793 matching vectors), differential/security checks (23,596
  assertions; 2,233 fixed and 2,700 random vectors), Rails model integration
  (348 assertions), Quint replay (39 assertions), Rails formal examples (37
  assertions), and RubyCore bridge build (1,100 theorem declarations audited).
  After installing a Ruby-platform Rails bundle in `/private/tmp` (the lockfile
  also lists platform-specific gems), the complete `scripts/verify_all.sh` gate
  passed through its final `All local verification gates passed.` marker. This
  includes ActiveRecord authorization (7 tests, 37 assertions), leave effects
  (7 tests, 43 assertions), RSpec-to-Quint (41 tests, 478 assertions), six
  selected Rails/Quint scenario replays, Quint typecheck and verification,
  Rails rollback observation, ActionPack, and the 1,100-declaration RubyCore
  bridge audit. The same-department unauthorized replay passed again after the
  diagnostic fix in `tools/replay_leave_trace.rb`; failed Rails child processes
  now report their stderr/stdout and exit status instead of being misreported
  as an empty effect trace. `git diff --check` and the RubyLean snapshot digest
  verification also passed. The full run used Ruby 4.0.5 and `BUNDLE_FORCE_RUBY_PLATFORM=true`.
- After the scoped superclass-mismatch diagnostic fix, the full `make check`
  was rerun and ended with `make check: ALL CHECKS PASSED`. All 2,213 book
  targets built; no `sorryAx` was reported; soundness, comparator, unit,
  coverage, feature-loading, example, and strict documentation gates passed.
  The regression corpus and all 76 tier-3 cases passed (63 agreed, 13
  unsupported, 0 disagreed). This run also includes the `**nil` hash regression.
- The public integration gate was rerun afterward and passed the final
  `All local verification gates passed.` marker. Ruby import checks passed
  5,014 assertions (4,793 matching vectors); differential/security checks
  passed 23,596 assertions over 2,233 fixed and 2,700 random vectors; Rails
  integration passed 348 assertions; RSpec-to-Quint passed 41 tests/478
  assertions; Rails Formal produced a passed manifest; RubyCore bridge and
  dynamic bridge scans passed. `scripts/verify_ruby_lean_snapshot.py` verified
  digest `de7c8a86c184ecbd0ea13faa2f5bc77d784c2635a3ffff906249b109ad6cf937`,
  and `git diff --check` passed. These are current dirty-checkout results, not
  a clean-checkout or release claim.
- The local private clone confirms the ancestry `lean-4.36.0` (`e07a53c`) →
  `validate-one-wasm` (`38dab65`) → `codex-features` (`a784dfa`). Its working
  tree has additional uncommitted changes and is not byte-identical to
  `vendor/ruby-lean`; the branch name alone does not prove every dirty local
  change was imported.
- Rechecked the private branch against its current `main` (`8011467`). The three
  commits are still sequential, but `main` does not contain them yet. In
  particular, the top-level `return` unwinding change and its Lean theorem are
  absent from the branch's current `main`; this integration checkout already
  has that change in `Kont.lean`, and `lake env lean RubyCore/Interp/Kont.lean`
  accepts it. The qualified-class superclass diagnostic correction is also
  already present locally. These selected runtime deltas are not a wholesale
  import of the private branch, and local app code remains out of this repo.
- Rebuilt the vendored `rubycore` executable successfully (161 Lake jobs) and
  ran a top-level `return` inside `begin/ensure` through the CRuby-4.0 exporter
  and Lean runtime. Both emit `before\nensured\n`, stop before the following
  statement, and report result `42` with no exception. The isolated Python
  control test could not start because this environment lacks the `hypothesis`
  package; this does not affect the direct CRuby/Lean execution comparison.
- Extended public desugaring of explicit-subject case patterns to required,
  post, and local-rest array patterns; keyed hash patterns; nested literals,
  pins, captures, and guards. Custom `deconstruct` / `deconstruct_keys` calls
  retain their side effects, and invalid return types raise the Ruby TypeError.
  Find patterns, hash-rest patterns, nonlocal array-rest targets, alternation,
  and implicit `NoMatchingPatternError` remain explicitly unsupported. The
  desugar suite passed 1,051 tests / 1,562 assertions with 98.81% line and
  90.75% branch coverage; the saved minimum is 98.81% / 90.75%.
- Added a public synthetic regression and Tier 3 case-match corpus entry for
  custom deconstruction, pins, captures, rest entries, and invalid protocol
  returns. The RubyCore bridge fixture matched CRuby 4.0.10, including output,
  protocol call order, and TypeError text. Tier 3 replay compared 83 cases:
  71 agreed, 12 were explicitly unsupported, and 0 disagreed. The full public
  `scripts/verify_all.sh` gate also passed, including 546 audited theorem
  declarations, 5,014 importer assertions, 23,596 differential/security
  assertions, 348 Rails assertions, 42 RSpec-to-Quint tests / 480 assertions,
  Rails Formal manifest validation, and the 1,106-declaration RubyCore bridge
  audit. It ran with Ruby 4.0.5, `BUNDLE_FORCE_RUBY_PLATFORM=true`, and the
  local Lean/Rails gem bundles. `git diff --check` and snapshot verification
  passed after the changes.
- Rechecked the authenticated private remote on 2026-12-07. The requested chain
  is present and linear: `lean-4.36.0` (`e07a53c`) → `validate-one-wasm`
  (`38dab65`) → `codex-features` (`a784dfa`); each child is one commit ahead
  with no divergence. The `validate-one-wasm` commit changes only the JSON
  import/module declarations and its WASM documentation; it keeps Lean's full
  frontend out of `validate-one`, which is the key link-size fix. Those JSON
  declarations are already present in this public checkout. The later feature
  commit adds checker audit/generation changes, root-frame proof work, runtime
  adjustments, and differential fixtures. This makes the private branch a
  useful implementation and regression source, but not a safe wholesale merge
  into this separately evolved public checkout.
- The private clone's working tree currently has 62 modified/untracked paths
  beyond `codex-features`; those edits are outside the branch commit evidence
  and were not copied. The private branch reports native/WASM corpus agreement
  in its README, but this machine has neither WASI SDK nor wasmtime, so that
  binary-level claim was not independently reproduced here. The public
  `scripts/verify_all.sh` was rerun with the local Ruby/Rails bundles and exited
  successfully; `bash -n scripts/verify_all.sh`, `git diff --check`, and
  `scripts/verify_ruby_lean_snapshot.py` also passed.
- A fresh Level 3 coverage run over isolated remote default-branch snapshots
  finished with zero parse/setup or decoder errors. The scanner's summary mode now aggregates
  results as they finish rather than retaining every per-file result; its 12
  unit tests, Python compilation, and `git diff --check` pass. The full
  `scripts/verify_all.sh` then passed through its final `All local verification
  gates passed.` marker on this dirty checkout. That run included the 546
  theorem audit, 5,014 Ruby importer assertions, 23,596 differential/security
  assertions, 348 Rails integration assertions, 42 Rails Formal tests / 513
  assertions, the Rails/Quint replay pipeline, and RubyCore bridge checks. The
  verification script now runs Rails app subprocesses using the Ruby version
  pinned by `rails_example/Gemfile.lock`, while keeping compiler checks on Ruby
  4.0.10.

## 2026-12-07 incremental verification

- Extended `IntExpr` with division and modulo by positive integer literals,
  proving `intExpr_three_semantics` for both across static Core, generated
  Ruby, and booted RubyCore CESK. The runtime proofs use native `Integer#/`
  and `Integer#%` dispatch plus the positive-divisor quotient/remainder bridges.
  The smoke corpus exercises positive divisors 1, 2, and 3 with positive,
  negative, and nested numerators across the embedding and all three evaluators.
  Negative-divisor modulo now has a checked mismatch theorem, importer rejection,
  and signed RubyCore-vs-CRuby regression cases.
- `scripts/build_ruby_lean_bridge.sh` passed and audited all 1,192
  RubyLeanBridge theorem declarations against the standard-axiom allowlist.
  The complete `scripts/verify_all.sh` run then passed through
  `All local verification gates passed.` It included the 546 theorem audit,
  5,014 importer assertions, 23,596 differential/security assertions, 348
  Rails integration assertions, 42 RSpec-to-Quint tests / 513 assertions,
  seven Rails Formal scenarios, and CRuby/RubyCore signed-division fixtures.
  The Rails runtime trace checker compares request row identity, employee,
  idempotency key, approval actor, requested days, and approved IDs. All results
  are from the current dirty checkout; hosted CI and clean-checkout reproduction
  remain unverified.

## 2026-12-07 remainder property and private-branch verification

- Added `intExpr_modPositive_bounds`: for every closed integer-expression
  numerator and every natural literal selector (therefore a divisor of at
  least one), the proved remainder is nonnegative and strictly smaller than
  the divisor. The smoke file checks positive, negative, and nested numerators
  alongside the universal theorem. The bridge build audited all 1,226
  `RubyLeanBridge` declarations, and all eight smoke checks passed.
- Rechecked the private ruby-lean fork in an isolated temporary bare clone.
  Its branch ancestry is linear: `lean-4.36.0` (`e07a53c`) →
  `validate-one-wasm` (`38dab65`) → `codex-features` (`a784dfa`). The public
  checkout's source manifest identifies that final commit and its Lean source
  tree digest; `scripts/verify_ruby_lean_snapshot.py` verifies the local
  vendored tree against that digest. The private clone was not merged wholesale
  into the public compiler.
- After the new theorem and smoke check, the complete `scripts/verify_all.sh`
  gate passed. It included the 546 theorem audit, 5,026 Ruby importer
  assertions, 23,596 differential/security assertions, 348 Rails integration
  assertions, 42 RSpec-to-Quint tests / 513 assertions, 192 OSEM observations,
  seven Rails Formal artifacts, the RubyCore bridge axiom audit, and dynamic
  bridge checks. This is local evidence on the existing dirty worktree;
  hosted CI and clean-checkout reproduction remain outstanding.

## Remaining scope

- Integer division and modulo now have nested-expression three-layer theorems
  for positive integer-literal divisors. The `intExpr_three_semantics` proof
  and bridge smoke corpus cover static Core, generated Ruby, and booted CESK.
  Checked counterexamples for `5 / -2` (`-2` vs `-3`) and `5 % -2` (`1` vs
  `-1`) keep negative divisors rejected by the importer. Variable and
  nonpositive divisors remain outside its accepted range; zero division and
  modulo are rejected because the pure Lean primitives do not model Ruby's
  `ZeroDivisionError`. Signed CRuby/RubyCore cases run in
  `scripts/verify_all.sh`.

- The fork is still a separate Ruby execution semantics and type-soundness
  project. The public `ruby_lemma` now builds its RubyCore bridge
  against the vendored source snapshot by default, but this verification does
  not establish full semantic equivalence between its importer/compiler/runtime
  and `ruby-lean`.
- Rails/effect modeling and proof claims remain limited to the bounded examples
  and tests in the public compiler checkout. Production Rails behavior and
  unmodeled framework, database, network, concurrency, and deployment effects
  remain outside the verified boundary.
- The fork has not been pushed, and `make check` ran on a worktree with existing
uncommitted changes. Repeat it on a clean checkout before treating this as a
release or merge gate.

Keep private application source and artifacts outside this public compiler.
Validate each private target in its own checkout and retain only aggregate,
non-sensitive coverage results here.
