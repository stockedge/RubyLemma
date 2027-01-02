# USAP 36 U2 native comparison replay

`tools/usap36_u2_evidence.rb --reproduce-native` is a separate, opt-in local
replay for the existing RF36 native comparison. The original `--reproduce`
command remains the Ruby/Lean fixed-control replay.

The native command requires a clean checkout and executable Ruby, Lean, Rust,
and Quint toolchains. It records their versions and executable SHA-256 values,
checks all tracked RF36 comparison inputs against the checkout's `HEAD` before
and after execution, and runs `test/rf36_native_test.rb --seed 36`. The result
contains the Minitest counts, command output hashes, fixed and generated input
and output hashes, source and compiled Rust binary hashes, positive/negative
decision counts, and the four mutation witnesses. It also embeds the native
test report whose digest is echoed by the child test.

The evidence validator independently reconstructs each fixed and generated
TSV input from the reviewed expected calls and trace observations. It derives
each stdout digest from the complete decision vector, checks vector lengths
and allowed decision strings, and checks the same stdout binding for every
mutant. A valid-looking SHA-256 string alone is not accepted as evidence.

For a saved local observation, pass a new output directory outside the checkout.
The command writes `manifest.json`, `native_report.json`, `replay.stdout`, and
`replay.stderr` with SHA-256 values in the manifest. The manifest binds the
saved bytes to the checkout HEAD/tree, the named execution inputs, the tracked
local review packet, and measured tool identities. Recheck the saved packet
with:

```powershell
ruby tools/usap36_u2_evidence.rb --reproduce-native ..\rf36-native-observation
ruby tools/usap36_u2_evidence.rb --verify-native-observation ..\rf36-native-observation
```

The verifier rejects a changed output file, a different tracked packet, or a
checkout whose HEAD/tree/input digests differ. It validates the saved native
report against the current independent expectation. It does not rerun tools,
and the local manifest does not authenticate its runner or promote a gate.
Use a fresh directory for every capture; the writer refuses to overwrite an
existing output directory.

Example from a clean checkout with the tools installed:

```sh
LEAN_BIN=/absolute/path/to/lean \
RUSTC=/absolute/path/to/rustc \
QUINT_BIN=/absolute/path/to/quint \
ruby tools/usap36_u2_evidence.rb --reproduce-native
```

On Windows, set the same variables to the executable paths (including the
Quint `.cmd` shim when applicable) before running the command.

## Local D03 Rails-to-Lean cross-check

With the Rails example bundle installed and Lean 4.36.0 available, run from
the checkout root:

```sh
BUNDLE_GEMFILE=rails_example/Gemfile \
BUNDLE_PATH=/path/to/isolated/rails-bundle \
LEAN_BIN=/absolute/path/to/lean \
bundle exec ruby rails_example/test/active_record_request_test.rb
```

The Rails test checks the local application's configured SQLite schema, then
exercises 168 create decisions and 63 approval decisions through the Rails
router and ActiveRecord. It independently checks 201/403/422 status counts of
6/144/18 for create and 200/403/422 counts of 14/42/7 for approval, along with
request, usage, and audit state. For the same domain it checks 294 exact
observed status equations with Lean: 168 domain creates, 63 accepted setup
creates, and 63 approvals. The test first requires `LEAN_BIN --version` to
report 4.36.0 and then invokes `LEAN_BIN` on a temporary Lean file containing
`test/fixtures/rf36/RailsD03.lean` plus those status equations.

The pure model proves `Rf36RailsD03.create_created_iff` and
`Rf36RailsD03.approval_approved_iff`. Both report `propext`, `Classical.choice`
and `Quot.sound`. The Lean suite
`ruby test/rf36_lean_test.rb --seed 36` also checks theorem-use mutations and
all six required theorem dependency reports. One local run passed 5 tests and
89 assertions. The Rails-to-Lean run passed with
`create=168, approval=63, lean=294`, plus missing-index and missing-FK schema
controls.

This checks the selected finite domain against the pure decision model. It
does not prove that arbitrary Rails or Ruby programs refine the model.

RF36 local replay subprocesses have the following default deadlines:

- PBT target replay: 180 seconds.
- Minimum Rails and RSpec replays: 180 seconds each.
- Minimum witness search/replay and Rust reference compilation: 60 seconds
  each.

The U2 wrapper also places a 180-second deadline on the Lean-only replay and a
300-second deadline on the combined native replay. Tool version probes have a
10-second deadline. Set `RF36_U2_TIMEOUT_FACTOR` to an integer from `1` through
`10` to scale those wrapper deadlines under load; invalid values fail closed.
Each replay report records the resulting timeout. A timeout or caller
interruption kills and reaps the owned child process tree before the exception
leaves the runner (a private process group on Unix, `taskkill /T` on Windows).
The capture drains both output streams to EOF under the same deadline.
`test/usap36_u2_evidence_test.rb` checks large stdout/stderr, short-lived owned
children, and a Unix grandchild that ignores TERM; it confirms no process is
left running. This verifies wrapper cleanup, not every external tool's internal
cancellation behavior.

On a slow local host, set `RF36_LOCAL_TIMEOUT_FACTOR` to an integer from `1`
through `10` to scale these implicit deadlines. The default is `1`; invalid
values fail closed. Timeout errors identify the phase and effective limit.
Explicit timeout arguments remain unchanged. Other native-suite, evidence,
pinning, and unrelated command deadlines are not scaled. The PBT evidence
records its actual timeout and factor.

The report is marked `verified: false` and `normative_approved: false`. It is a
single-host finite comparison observation. It does not approve the independent
expectation, promote D06 or any other #161 gate, or change the #36/#84
diagnostic links. All D01-D15 statuses and existing proof/replay limits remain
unverified. The host clean-checkout replay must be rerun against the reviewed
implementation before this validator change can be treated as independently
replayed evidence.
