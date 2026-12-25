# Permission answers (#146)

Run `lake build --wfail ML50.Prolog` and `node tools/ml50_prolog.cjs`
with the SHA-512 pinned swipl-wasm 8.3.1 package in the workflow.
The engine reports SWI-Prolog 10.1.21. The WASM target and desktop
command-line target require separate execution evidence.

One clause per line. Each clause must parse to a variant of the corresponding
Lean-emitted term with identical vertex sharing for its variables. Reject
additional clauses and directives. Spans are one-based lines and half-open
zero-based ASCII columns. The accepted program is a fixed ordered fact
database and four clauses. Fresh query positions accept constants or
independent variables. Arbitrary Horn clauses, cycles, shared variables
between query arguments and non-ground negation are outside the subset.

Ownership precedes group grants. Bind the user and resource before checking
the absence of a denial. Preserve duplicate proofs and enumerate in program
order. The cut keeps the first successful proof after the caller's bindings.
The independent expected answer sequence is filtered for all 144 query
patterns. Compare both predicates on the original and emitted programs.

Local memory replay at base 9fddd4e used the pinned archive with Node 24.18.0.
Both runs matched the Lean enumeration. SHA-256 of the 144 LF-separated
result lines without final LF was
`0b18ba418f45052b7c8c3a38bbe5f540086af0586af79bcebc0cc70823e9f769`.
Removing the cut changed 17 rows, reversing denial changed 44, breaking
the join changed 32, an early cut changed 8 and replacing a grant changed
18. This is an unsigned observation. The proofs concern model soundness,
completeness relative to the candidate list, and cut projection. The
parser, interpreter and source correspondence are outside the proof.
