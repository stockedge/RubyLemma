# GNU R vector aggregation (#118)

The `r452-vector/1` profile runs GNU R 4.5.2 with `--vanilla --slave`,
C locale and no default packages. Its only accepted program is the syntax
tree of [aggregate.R](../test/fixtures/ml50/r118/aggregate.R). Base R parse
checks the whole expression before evaluation and utils::getParseData
supplies one-based inclusive token coordinates. Names are bound by the
fixed function signature, local assignment and base environment. Comments,
additional expressions, changed operators and alternate bindings fail
the frontend check. Mutation execution is confined to the eight reviewed
edits in the test runner.

## Contract

Follow the R manual for [arithmetic](https://stat.ethz.ch/R-manual/R-patched/library/base/html/Arithmetic.html),
[missing values](https://stat.ethz.ch/R-manual/R-patched/library/base/html/NA.html),
[indexing](https://stat.ethz.ch/R-manual/R-patched/library/base/html/Extract.html)
and [summation](https://stat.ethz.ch/R-manual/R-patched/library/base/html/sum.html).

The harness supplies plain vectors of up to eight elements each. Inputs
x and y contain integers from -2147483647 through 2147483647 or integer NA.
The positive scalar integer k indexes the adjusted vector. The real vector
z contains finite doubles, NA or NaN. Classes, attributes, dispatch, other
subscripts and real arithmetic fall outside this contract.

If either integer vector is empty the result has length zero. Otherwise
repeat the shorter vector to the longer length. Warn for a partial final
cycle. Missing operands propagate and an unrepresentable sum becomes
missing with one overflow warning per operation. Compare seven fields
in order.

1. Sum of nonmissing adjusted elements, with empty sum zero.
2. Count of missing adjusted elements.
3. Element k or missing beyond the end.
4. Number of NA and NaN elements of z together.
5. Number of NaN elements alone.
6. Partial cycle warning flag.
7. Overflow warning flag.

Integral totals fit exactly in binary64. The comparison observes the
numeric total and abstracts over R's integer-to-double promotion. Warning
order, call stacks and NaN payloads are outside the observation.

## Replay

Run these commands in a clean checkout with the project Lean toolchain,
Ruby, Python 3.12 and R 4.5.2 on PATH under Linux.

```sh
lake build ML50
ruby tools/ml50_r.rb > .lake/r118-report.json
ruby test/ml50_r_test.rb
```

Windows uses WSL. Set ML50_WSL_R to the Linux absolute path of an
extracted Ubuntu r-base-core 4.5.2-1ubuntu2 and libblas3 runtime tree,
with usr/lib/R/etc/Renviron and repositories resolved inside the tree.
The default is .lake/r118/runtime. The recorded run used Python 3.12.10.

Six boundary inputs and 506 generated cases use seed 118. A separate
R process replays each distinguishing mutant. Ten invalid calls exercise
the generated function's type, length and index guards. Ruby independently
recomputes the archived values and warning flags.

Lean proves the plan identity and local arithmetic, propagation, recycling,
indexing, missingness and sum laws. It does not prove the parser bridge,
code generator, warning capture, or runtime implementation. The profile
does not claim general R translation or release approval.
