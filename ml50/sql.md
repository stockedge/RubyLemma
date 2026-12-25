# PostgreSQL permissions profile (#117)

`postgres18-permissions/1` accepts the reviewed SELECT in
`test/fixtures/ml50/sql117/permissions.sql`. SQLGlot 27.29.0 must reproduce
both the pinned PostgreSQL tree (including token offsets) and the normalized
source. Changing a binding, join kind, collation or expression requires a
new review. The typed columns come from the fixed input schema. No live
catalog, user SQL, DDL, implicit casts or arbitrary SQL round trips are supported.

The reference follows PostgreSQL 18 [joins and filtering](https://www.postgresql.org/docs/18/queries-table-expressions.html),
[aggregates](https://www.postgresql.org/docs/18/functions-aggregate.html),
[ordering](https://www.postgresql.org/docs/18/queries-order.html) and
[collation](https://www.postgresql.org/docs/18/collation.html).
Each case has two membership rows and three permissions. Role IDs and
weights are nullable int4, flags are nullable boolean, and scope is one of
`A Z a é` in UTF-8 with C collation. For each allowed permission with a
non-null role, count the active owners of that role. Add that multiplicity
to the scope count. For known weights also increment the known count and
add the weight times the multiplicity. Return NULL for an all-null sum.
Omit absent groups. Sort by decreasing count and then increasing scope bytes.
At most six contributions fit in int8 even at the int4 endpoints.

## Replay

Use a clean checkout, Python 3.12.10, the repository Lean toolchain and
PostgreSQL 18.7 binaries as an unprivileged user. On Windows the PostgreSQL
helper uses WSL. The default directory is `/usr/lib/postgresql/18/bin`.
Set `ML50_PG_BIN` in the helper environment to override it.

```sh
python -m pip install --only-binary=:all: --require-hashes --target .lake/sql117 -r adapters/ml50/sql/requirements.txt
lake build ML50
ruby tools/ml50_sql.rb > .lake/sql117-report.json
ruby test/ml50_sql_test.rb
```

The runner uses a fresh socket-only cluster and psql -XqAt. Seed 117
supplements three fixed cases with 253 generated cases. Eight query
mutants must disagree and reproduce in a second cluster. Six out-of-range
inputs exercise evaluated casts in the emitted query and require SQLSTATE
22003. These are witnesses, not a guarantee that PostgreSQL evaluates
casts on filtered rows. The Ruby test independently recomputes the archived
rows and exercises rejection of damaged evidence.

Lean checks the plan shape, SQL truth filtering, bag concatenation,
nullable sum and tie comparison. The join equivalence theorem shares the
grouping implementation with the specification. SQLGlot, the schema and
span mapping, grouping and sorting correctness, the SQL printer, runtime
casts and PostgreSQL execution remain outside the end-to-end proof.
The replay supplies differential evidence for this bounded subset only.
The Ruby checker recomputes all 2,560 result sets and the eight first
counterexamples. It reconstructs the helper output for both clusters,
including empty result delimiters and SQLSTATE diagnostics, and checks
the logged SHA-256 digests. These checks do not authenticate the runner.
