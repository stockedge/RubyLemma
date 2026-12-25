# ES2024 authorization profile for #115

Run `lake build ML50`, then `ruby tools/ml50_javascript.rb` in a clean
checkout with Node.js 24.18.0, Ruby and Python 3.12. Set ML50_TSC_JS to
the absolute path of `typescript/bin/tsc` from TypeScript 5.9.3.
The [frontend](../adapters/ml50/javascript/analyze.cjs) uses strict
checkJs, ES2024 and no emit. The [reviewed AST](../adapters/ml50/javascript/authorize.ast)
includes resolved identifiers, narrowed types, literal values and the
JSDoc function contract. The report stores half-open source offsets.
The five conjunction operands lower to an ordered list of typed guards.
Other shapes, compiler diagnostics, ambiguous types and source directives
outside the reviewed contract are rejected.

## Contract and domain

The [authorization function](../test/fixtures/ml50/javascript115/authorize.mjs)
follows the ECMAScript 2024 [abstract operations](https://tc39.es/ecma262/2024/multipage/abstract-operations.html)
and [expression evaluation rules](https://tc39.es/ecma262/2024/multipage/ecmascript-language-expressions.html).
Absent and revoked identifiers return distinct statuses. For present
identifiers, the active flag and strict identity must pass before examining
cost. Numeric identifiers are binary64 Number or arbitrary-precision BigInt.
A falsy cost denies access. A truthy cost is converted to BigInt and must be
nonnegative and within the BigInt quota. Conversion of the malformed string
`1.5` raises SyntaxError only if execution reaches that guard.

The wire encoding uses n followed by unsigned 64-bit IEEE bits, b followed
by a signed integer, and dedicated null and undefined tags. The test set
includes both zero signs, infinities, NaN payloads, subnormals and precision
loss near 2^53. The fee contract admits BigInt, null, undefined and the
seven exact strings in the fixture. General object coercion, arbitrary
numeric strings and Number-valued fees are outside the contract. The
reverse function guards each erased parameter before evaluating the policy.

## Proof and replay

[JavaScript.lean](../formal/ML50/JavaScript.lean) uses the shared binary64
classifier. It proves strict mixed-type rejection, NaN and signed-zero
cases, short-circuit behavior and the mathematical authorization condition
after successful conversion. The reverse printer requires the exact
guard plan certified by the kernel. Compiler attribution, extraction,
emission, wire decoding and engine execution are tested outside the proof.

The [clean replay](../audit/ml50-javascript-115.json) compares 468 explicit
cases and 512 generated cases with seed 115. A separate Python reference
decodes binary64 and checks identity with explicit type tags. Each of eight
single-site mutants is replayed on an individual witness. Eight out-of-domain
calls must throw TypeError in the guarded function. Issue condition bindings
are candidates for review. No hosted CI, independent approval or release
signature is claimed.
