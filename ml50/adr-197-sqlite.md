# W197.5 decision on SQLite integer observations

Keep both methods for development. Neither establishes generalization
under 197.G102. No SQLite body theorem has been checked for Ruby and
then reapplied to Python. The required body theorem count is unspecified,
so the report leaves proof reuse null. A matching integer or error only
supports an observation on the tested build.

## Fixed comparison

Use the [W197.4 plan](../test/fixtures/ml50/benchmark/sqlite-plan.json)
unchanged. Its SHA-256 is checked before execution. Both methods receive
the same SQL and two inputs without the expected answers. Compare exact
integer results or error messages and codes. Each of four fresh children
has ten seconds for communication and execution after process creation.
Run one trusted DLL per invocation on 64-bit Windows with CPython 3.11+
and Ruby on PATH. Keep the JSON private because it records local paths.

| Method | First consumer (Ruby) | Second consumer (Python) |
| --- | --- | --- |
| Handwritten | One integer abs rule and one overflow rule | Both rules reimplemented |
| Direct | One Fiddle adapter, no abs or overflow rules | One ctypes adapter, no abs or overflow rules |

The direct adapters each bind ten SQLite functions. They encode argument
and result types, statement lifetime, row count, integer decoding and
error handling. Both require explicit initialization. The model has no
database dependency and cannot establish library identity. Only the direct
path checks the loaded DLL. Compare the two methods solely on the shared
output contract. No binding proof, implementation cost in hours, dependency
upgrade cost or subsequent dependency cost has been measured.

## Reading results

Each row retains two slots even when a process fails or times out.
The elapsed time includes setup, process startup, I/O and result checks.
Peak working set is the Windows process high-water mark, including runtime
startup, read from the retained process handle after exit. A missing peak
fails the measurement without changing the observed answers. Timings are
single observations in fixed order and do not establish a speed ranking.

The controls have no defect labels. Misses and false positives are
unmeasured. This is development data already seen by the implementer.
For W197.4–5, freeze an independently held dependency revision, cases,
labels and budgets before access. Report misses, false positives and
unknowns by method and charge additional binding and proof work separately.
Keep #108 and #95 denominators unchanged.
