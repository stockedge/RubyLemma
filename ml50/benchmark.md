# Incremental detection benchmark (#108)

Run `ruby test/ml50_benchmark_test.rb --seed 108` and
`ruby tools/ml50_benchmark.rb > benchmark-results.json` in the ML50
profile environment. The workflow pins Go, Node, Python and TypeScript.
The report records versions, exact commands, solver statements, axiom
checks, input and generated program hashes, elapsed times and witnesses.

## Population

The neutral request policy allows roles 1 and 2 and amounts from 1 to 750.
The fee is integer tenths plus 5 below 375 or 3 otherwise. Only role 2 can
approve amounts above 250. A declined request has zero net value even
when a fee was quoted. An approved request has net equal to amount plus fee.

There are four fields per language and three first-order mutants per field.
The denominator is 12 changes replicated in Ruby, Python, Go and TypeScript,
giving 48 mutant executions and 16 unmodified field controls per stage.
The languages share a policy and mutations, so these are dependent replicas.
A missed mutant stays in the denominator. An alarm on an unmodified field
is a false positive. A blocked language is conservatively counted as 16
unknown cases in the comparison. Other stages continue and the command exits
unsuccessfully. Durations include process startup, compilation and checking.
They do not measure human comprehension or maintenance costs.

## Order and interpretation

1. Four fixed smoke inputs establish a baseline.
2. Seed 108 selects 80 distinct role/amount pairs without replacement.
   Each output must meet the independent table-based policy.
3. A finite-state checker explores the four fields becoming visible in any
   order for each retained input in roles 0–3 and amounts 0–100. It checks
   each visible value, approval implying authorization, and consistency
   of the net with the fee and approval. Each graph has 16 reachable states
   and 32 edges. Native and SDK IR observations must agree first. This model
   covers immutable fields without concurrent writes.
4. Lean proves universal equivalence for the original parsed mathematical
   expressions and checks explicit counterexamples supplied in the plan for
   each mutant. These are confirmations with known witnesses. A failed proof
   is unknown. Kernel results do not cover native overflow or parser correctness.
5. Antigravity received the policy text without sources or tool access and
   supplied 16 vectors. The runner excludes those inputs from stages 1–3.
   This is a fixed public holdout, not a blinded external study. Some known
   theorem witnesses coincide with holdout inputs. No theorem witness is
   selected from the runtime measurement results.

For the first three stages, incremental counts exclude earlier discoveries.
Both confirmatory stages are compared separately with the union of the first
three stages. Their increments overlap and must never be summed. The pin
test checks the plan, mathematical reference and independent vectors.
No rows or languages are dropped for lack of a successful observation.
