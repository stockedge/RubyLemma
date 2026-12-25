# Transact-SQL aggregate (#139)

Target SQL Server 2022 and sqlcmd. References for [NULL and UNKNOWN](https://learn.microsoft.com/en-us/sql/t-sql/language-elements/null-and-unknown-transact-sql?view=sql-server-ver16),
[ROUND](https://learn.microsoft.com/en-us/sql/t-sql/functions/round-transact-sql?view=sql-server-ver16),
[collations](https://learn.microsoft.com/en-us/sql/t-sql/statements/collations?view=sql-server-ver16)
and [XACT_ABORT](https://learn.microsoft.com/en-us/sql/t-sql/statements/set-xact-abort-transact-sql?view=sql-server-ver16).

The reviewed procedure compares NULL, A, a or B with A using Latin1_General_100
case-sensitive and case-insensitive collations. The output encodes true,
false and unknown as 1, 0 and -1. It rounds signed 32-bit thousandths to
cents using decimal arithmetic. An aggregate starts at 125 cents.
A second insert can deliberately violate the temporary table's primary key.
The handler records the error and transaction state before rollback.
The expected caught state is 1 with XACT_ABORT off and -1 with it on.

Run `lake build ML50.TSQL`, `ruby test/ml50_tsql_test.rb` and
`ruby tools/ml50_tsql.rb --model-only`. These check the 768-case model,
six rejected encodings and kernel declarations. This bounded model
does not establish a general SQL parser, transaction engine or collation
implementation.

The native path requires a SQL Server 2022 test instance configured in
ML50_SQLSERVER_TEST, integrated authentication and sqlcmd on PATH or
ML50_SQLCMD. Run `ruby tools/ml50_tsql.rb`. It creates session-scoped
temporary objects in tempdb, compares original and regenerated procedures
and replays eight mutations. A model-only pass leaves native status blocked.
