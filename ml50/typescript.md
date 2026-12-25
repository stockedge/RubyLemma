# TypeScript permission checks (#153)

Run `lake build --wfail ML50.TypeScript` and `node tools/ml50_typescript.cjs`
with Node 24.18.0 and TypeScript 5.9.3 on NODE_PATH. Both the TypeScript
Compiler API and tsc command-line driver compile in memory using ES2022,
CommonJS, strict checking and strictNullChecks. Require identical JavaScript
from the two paths. See [narrowing](https://www.typescriptlang.org/docs/handbook/2/narrowing.html).

The accepted source has one discriminated union, one function and a
decimal member threshold from 0 through 9999. The checker supplies field
types and half-open ASCII offsets in normalized source. The syntax gate
reconstructs the full input from the Lean-emitted alternate comparison
and rejects unrelated edits before execution. This exact subset is
separate from the expression adapter in #95.

After erasure, accept only nonnegative safe integer costs and member
balances. Classify missing and anonymous roles separately. Guest access
is denied. Require the member balance to cover cost plus threshold, with
the oracle using BigInt addition and the subject using Number subtraction.
Admin quota must be a BigInt and the active flag Boolean. Require an
active admin and quota of at least cost plus 9007199254740993. Restrict
the runtime object domain to the enumerated ordinary data, without getters
or proxies. The model maps malformed field combinations and invalid costs
to rejection. It proves the decision and range, assuming faithful mapping
of the inputs and exact safe-integer arithmetic. The checker, TypeScript
emitter, JS runtime, test oracle and host mappings remain outside Lean.

The in-memory run based on 9fddd4e used all 36 roles times 17 costs.
Both JS outputs matched the model and independent oracle. SHA-256 over
LF-separated decisions without trailing LF was
69cba0149e981bdb105e6ebb8b8c960c65b0febd7e05eb96c3dae3df7723ded2.
The seven mutants changed 8, 4, 46, 3, 27, 40 and 8 rows. To replay
index i, use role floor(i / 17) and cost i mod 17. Logs include hashes,
types, spans, counterexamples and axiom reports. A local run is unsigned.
