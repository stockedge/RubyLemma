# Object aggregation (#148)

Run `lake build --wfail ML50.PowerShell`, `ruby test/ml50_powershell_test.rb`
and `ruby tools/ml50_powershell.rb` with pwsh 7.6.9.

The PowerShell parser reads the threshold's type and half-open offsets
from the AST. The source must match the entire LF-normalized ASCII
template with an integer threshold in 0..9999. The emitter reverses
the comparison and explicitly widens the literal. Only the checked-in
fixture and its emitted form are executed.

A batch has three elements. A null row counts as missing. A row with
a null Amount writes a nonterminating MissingAmount error. A stop
string terminates enumeration and vetoes approval. Other amounts are
Int32 values, two fixed decimal strings or Booleans. A signed Int64
accumulator suffices even at the extremes. The independent oracle
takes the prefix before the first stop, counts categories and sums the
valid values. The Lean model uses mathematical integers. Its proofs
cover partitioning, stop absorption and selected coercion boundaries.
They assume the specified pipeline behavior and conversion mapping.

At base 9fddd4e, in-memory Windows pwsh 7.6.9 runs of both functions
matched all 1331 observations. SHA-256 over LF-separated output without
a final LF was ed2f2c4a99ff164e4b0656946be16c1370c6ea21e8c9d1998fe25a517bd1df28.
The threshold was on line 32 at offsets [896,898). Mutant mismatch
counts were 72, 301, 1176, 1077, 331 and 301 in driver order. This
unsigned replay does not certify the Linux workflow or general scripts.
