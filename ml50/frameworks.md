# Framework fixture replay (#106)

The environment preparation commands are in
[the framework workflow](../.github/workflows/ml50-frameworks.yml).
The default cache is .lake/fw106. Set ML50_FRAMEWORK_CACHE to reuse a
prepared environment, ML50_RAILS_RUBY for the Rails Ruby executable and
GO_BIN for Go 1.22. Run the following from the repository root.

```sh
ruby test/ml50_extraction_test.rb --seed 106
ruby test/ml50_frameworks_test.rb --seed 106
ruby tools/ml50_frameworks.rb > frameworks-results.json
```

The runner validates a reviewed, line-ending-normalized source snapshot
before copying the seven applications into temporary directories.
Unreviewed changes, added dependencies, callback or SQL additions, and
missing files invalidate replay even if a new manifest has been generated.
Changes require fresh review of the fixture contract and the independent
expected expressions in FrameworkCoverage. The file inventory counts all
source files including files without rules. Extraction counts path and
expression pairs with multiplicity. Neither denominator is an execution
coverage claim.

Rails uses real routing, a policy and an in-memory ActiveRecord database.
The index checks the persisted record count. A zero-day request fails
model validation before dispatch. Django inserts a zero-day row directly
to exercise the view guard. FastAPI validates query values, separately
from the static model constraint. Spring injects its service through an
application context and uses MockMvc. Go uses httptest. Express uses
route-local JSON parsing. Express and ASP.NET run only on ephemeral
loopback ports. The ASP.NET probe replaces only the terminal host launch
in a temporary copy and starts Kestrel with the original registrations.

The runtime contract covers these exact fixtures. Framework callbacks,
ORM-generated SQL, dependency internals and production configuration are
trusted boundaries. The evidence records resolved versions, Spring jar
hashes, the probe and dependency fingerprints, commands and response
observations. Compare only reports with identical dependencies and code.
An outdated snapshot cannot authorize a changed application.
