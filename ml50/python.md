# Python fee profile for #110

Run `lake build ML50`, then `ruby tools/ml50_python.rb` from the repository root.
Set PYTHON_BIN to CPython 3.12.10 if python3 resolves elsewhere. The runner
uses isolated mode and disables bytecode writes with `-I -B`.
Run `ruby test/ml50_sdk_test.rb -n /floor_division/` for the separate SDK checks.

The Ruby evidence checker recomputes every expected value with signed
`Integer#divmod` and reconstructs the first differing input and outcome
for each of the five mutations. The ordered input corpus, rejected edits,
guard probes, lowered IR, generated Lean and emitted Python are pinned.
Changes to these artifacts require reviewing the pins against the source
and the independent fee semantics. Each reverse guard result is recorded
in `guard_results`. These local checks do not authorize release.

The reference is the Python 3.12 [expression grammar and evaluation rules](https://docs.python.org/3.12/reference/expressions.html),
[built-in types](https://docs.python.org/3.12/library/stdtypes.html) and
[AST locations](https://docs.python.org/3.12/library/ast.html). The 3.12 runtime
matches the existing ML50 Python semantics profile. The newer catalog minimum
for the quickstart is a separate gate.

## Contract

The [fixture](../test/fixtures/ml50/python110/approval.py) accepts an exact boolean
active flag, signed integer amount, optional integer limit, list of integer
approvals, signed integer divisor and exact boolean bonus. The return is absent
unless active with at least one approval and a present limit at least as high
as the amount. If eligible, a zero divisor raises ZeroDivisionError. Otherwise
the fee is the floor quotient plus its associated remainder plus one for a bonus.
No machine overflow bound is imposed. The input generator samples signed 200-bit
amounts and includes small explicit boundaries. List contents are opaque to the
decision. Indexing is outside this profile.

The frontend records UTF-8 byte columns with one-based lines and lowers the
approved function shape to ML50.Expr. Presence is a derived binding. The
conjunction occurs only in condition position, so its operand value cannot
escape as a result. Arbitrary signatures, free names, side effects, decorators,
alternative control flow, floating division and unsupported operations are
rejected. The separate scalar SDK accepts integer // and % and rejects /.
It does not infer function-level or mixed numeric support from this profile.

## Evidence boundaries

The generated declaration source_matches checks definitional equality with
the exact term in [ML50.Python](../formal/ML50/Python.lean). The theorem
fee_correct quantifies over all typed inputs in this binding layout. The
reverse printer requires equality with this term and emits runtime checks
for erased types. The campaign compares both native executions and Lean with
a separate magnitude-based reference, then replays each mutant witness alone.
See [the replay](../audit/ml50-python-110.json) for inputs, outputs, mutants,
guard failures, proof statements, axioms and hashes.

The kernel proof covers the lowered term and the mathematical contract.
CPython parsing, annotation checks, lowering, reverse printing, native execution,
the independent oracle, runtime and operating system remain trusted or tested.
The fixture is repository code and the harness executes it locally.
This is a narrow function profile. Evidence signing, full shared gate integration,
hosted CI and catalog promotion remain outstanding.
