# Oracle PL/SQL approval (#136)

The target is Oracle Database 19c with SQL*Plus. Reference sections
cover [nulls](https://docs.oracle.com/en/database/oracle/oracle-database/19/sqlrf/Nulls.html),
[ROUND](https://docs.oracle.com/en/database/oracle/oracle-database/19/sqlrf/ROUND-number.html),
[SAVEPOINT](https://docs.oracle.com/en/database/oracle/oracle-database/19/sqlrf/SAVEPOINT.html)
and [ROLLBACK](https://docs.oracle.com/en/database/oracle/oracle-database/19/sqlrf/ROLLBACK.html).

The source is test/fixtures/ml50/plsql136/approve.sql. The digest pins
a local procedure with NUMBER(5,2), a named savepoint and two handlers.
Inputs encode a caller sentinel, a null, empty, nonempty or single-space
actor, and an optional integer number of thousandths. Round to cents
before checking precision. A rounded magnitude above 99999 cents raises
a value error. The policy accepts positive amounts up to 50000 cents.
Missing inputs take precedence over numeric conversion. Both exception
paths undo the staged insert while retaining the caller's row.

Run `lake build ML50.PLSQL`, `ruby test/ml50_plsql_test.rb` and
`ruby tools/ml50_plsql.rb --model-only`. The model checks 728 inputs,
six rejected encodings and the proof declarations. It models transaction
state as two rows. SQL execution, transaction isolation, conversion by
the engine and arbitrary PL/SQL syntax remain outside the proof.

Native status is blocked pending an Oracle test database. The batch
driver expects ML50_ORACLE_TEST_ALIAS to name a configured external
password store entry for an isolated test account and ML50_SQLPLUS to
point to SQL*Plus if it is not on PATH. Run `ruby tools/ml50_plsql.rb`.
The session creates a private temporary table, brackets each case with
a savepoint and exits with rollback. It checks source and regenerated
observations before replaying eight mutations. Native validation requires
a real Oracle session. No database credentials belong in the repository.
