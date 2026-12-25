# Haskell permission tree (#157)

Target 64-bit GHC 9.6.7 with Haskell2010. Run `lake build --wfail ML50.Haskell`,
`ruby test/ml50_haskell_test.rb` and `ruby tools/ml50_haskell.rb`.
The driver compiles both forms at -O0 and -O2 with Core lint and
[parser and simplifier dumps](https://downloads.haskell.org/ghc/9.6.7/docs/users_guide/flags.html).
It checks the fixed module template before compiling and records the
dump digests. Dump checks establish the presence of relevant definitions,
not a general translation from GHC Core.

The Points dictionary selects machine Int or unbounded Integer. Add one
before checking the threshold. Int conversion and addition wrap to signed
64 bits. A branch chooses one child. EitherOf demands its right child
only on false. The two bottom witnesses are a failing tree and a failing
score payload. Only the named ErrorCall counts. This does not equate a
timeout or an arbitrary exception with bottom.

The Lean model proves equivalence to scanning the selected leaves in
order. The Ruby oracle enumerates four demand paths over all ordered
pairs of 12 atoms for each dictionary. Replay a zero-based case number
as width, left atom, right atom and path in dimensions 2 by 12 by 12 by 4.
The in-memory model check matched 1152 rows. Native GHC execution and
five compiled mutants require separate logs. No runtime guarantee for
general recursion, user-provided dictionaries or sharing is inferred.
