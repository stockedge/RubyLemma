# ML50 Lean module migration

## Effects and delivery

Import `ML50.Effects` for the ordered event interpreter. The model exposes
committed and pending rows separately. A failed second write can leave a
partial commit under autocommit. After a successful commit, a failed HTTP
request stops queue publication and a failed queue write preserves the HTTP
result. Pure calls return a value without changing the frame or event list.

Install the pinned Quint package with
`npm ci --prefix tools/quint --ignore-scripts --no-audit --no-fund` and the
SQLite adapter with `gem install sqlite3 -v 2.10.2 --no-document`. Run
`ruby test/ml50_effects_test.rb --seed 97` and `ruby tools/ml50_effects.rb`.
The replay validates every ITF state against an isolated database observed
through two SQLite connections, a fixed clock, a loopback service and a
Ruby queue. It retains both counterexamples with timestamp metadata removed.

Quint samples 40 executions of up to seven steps. The Lean prefix theorem
covers all four fault schedules in the atomic model. Neither result implies
eventual delivery. The model has no retry scheduler. Any liveness argument
would also require explicit recovery, queue availability and fairness
assumptions. No production database or remote service is contacted.

## Control flow

`ML50.ControlFlow` defines a structured loop in `ML50.ExtendedIR.CFG`.
The header has two integer parameters. A back edge supplies both updated
values. Each SSA binding introduces one fresh register for its continuation.
`Fin n` indexes only the registers available on that path. Tests and arithmetic
have distinct types. The compiler renames the guard, body, and post-loop
expression. The theorem `compile_loop` relates the source interpreter to the
SSA interpreter for every fuel budget and initial state. It covers fallthrough,
early method return and break. Fuel exhaustion yields `unknown` while the
guard still holds. The transfer example proves initialization, preservation,
decreasing rank, exit value and termination separately.

Run `ruby test/ml50_control_flow_test.rb --seed 96` and
`ruby tools/ml50_control_flow.rb`. The latter generates Lean from the Prism
trees in `test/fixtures/ml50/cfg`, checks the proof dependencies and compares
finite traces to Ruby. The counted domain is two integer parameters, one
while loop, scalar assignment, addition, subtraction, equality, less-than
and conditional exits. The translator rejects heap updates, aliasing and
unmodelled control flow. The infinite fixture runs only in the bounded model.
The Ruby parser and its translation into Lean are outside the kernel proof.

## Modules

Lake now resolves the ML50 library under `formal/`. Keep `import ML50` or
`import ML50.Core` in existing clients. Rebuild with `lake build ML50`.
Update direct file references from `ML50.lean` to `formal/ML50.lean` and from
`ml50/*.lean` to `formal/ML50/*.lean`. Registry and evidence files stay
under lowercase `ml50/`. Recompute any path-bound hashes before reuse.

For a minimal evaluator, import `ML50.Semantics`. It depends on the types in
`ML50.Syntax`. Named language configurations live in `ML50.Profiles`.
`ML50.Simulation` depends on semantics and accepts a relation from inputs
to observable outcomes. No source packet conversion is performed here.

The legacy `UnidirectionalPreserves` checks a predicate on successful
executions. To compare results, lift each evaluator with `runBehavior`
and supply an explicit nonempty list of environments and value predicate
to `RefinesOn`. Every target choice must occur in the source, the target
must have a choice, and all source choices must return valid values.
Use `EquivalentOn` for both inclusions. The typed self-equivalence theorem
covers only `HasType` expressions, unbounded integers, well-typed inputs
and sufficient fuel. It proves no cross-language compiler correctness.
Divergence is supplied by an external relation. Exhaustion never proves it.

Run `lake env lean test/ml50_simulation.lean` after the build and
`ruby test/ml50_test.rb --seed 3531` for the dependency and adapter checks.
The full project build is required for `lake env lean test/verify_proofs.lean`.

## Replaying the semantic observations

Run `ruby tools/ml50_profile_replay.rb audit/ml50-profile-90.json` from the project
root. For a live run, generate a new input with `ruby tools/ml50_profile_probe.rb`.
The replay compares the input digests, tool versions and results with the registered
profiles. Lean then checks a profile definition and seven closed propositions
per profile. The JSON output includes each proposition, its actual axioms and the
runtime version used for the observation. The native observations remain external
assumptions. This replay does not authenticate a submitted report.

Use `division_by_zero_outcome` for a profile-dependent result. The older
`div_by_zero_is_err` now requires evidence of integer division. The Number
fragment represents exact integer and half-integer division results, NaN and
infinities. It does not implement general binary64 rounding. For SQLite the
overflow probe represents the exact REAL value 2^63. For C and C++ the native
checks guard against undefined operations before execution. Lean checks the
corresponding evaluator errors. Short-circuit checks use an unbound variable
and a positive control that forces its lookup.

## SQLite relational fragment (#98)

Run `lake build ML50`, `ruby tools/ml50_relational.rb` and
`ruby test/ml50_relational_test.rb --seed 98` with the sqlite3 gem.
The two STRICT tables use unique integer primary keys and nullable integer
join keys. Each item has a nullable integer amount. The inner equijoin keeps
every matching pair. WHERE accepts only TRUE. The second query applies
`NOT (amount = 0)`, excluding UNKNOWN. Both sort by amount ASC NULLS FIRST,
then item and tag IDs ascending. COUNT(*) includes every pair, COUNT(amount)
ignores NULL and SUM returns NULL when no numeric value remains.

ML50.Relational proves selection pushdown from a Cartesian specification to
a nested join, sortedness, bag preservation and aggregate invariance under
permutation. Lean uses mathematical integers. The SQLite replay exhausts
two items and two tags with keys in {NULL, -1, 0} and amounts in
{NULL, -1, 0, 1}, keeping sums in range. The SQL parser, engine and query
templates remain trusted. No other dialect or overflow behavior is covered.

The replay uses a private in-memory database with BEGIN IMMEDIATE and
read_uncommitted=0. A separate file-backed test checks committed visibility
on a second connection, exclusion of a second writer and rollback after a
primary key violation. This test covers one schedule, without a general
concurrency proof.

## Memory and ownership (#99)

Run `ruby tools/ml50_memory.rb` with Lake, GCC, G++ and rustc, then
`ruby test/ml50_memory_test.rb --seed 99`. ML50.Memory tracks allocation
identity independently of physical addresses. An offset counts integer
elements. Access requires a live block, permission and an offset in
[0, size). Each cell starts uninitialized. Faults propagate through Except.
Invalid operations have no normal result. Free requires a base pointer
and invalidates all aliases, including those with a different offset.

The C fragment permits raw aliases of typed integer arrays and uses
malloc/free. The C++ probe uses new[]/delete[] for trivial integer arrays.
Native execution compares only defined operations. Negative traces run
inside Lean. No result is inferred from a native program exhibiting UB.

The Rust fragment assumes one owner and unforgeable handles. Shared loans
coexist and block owner mutation. An exclusive loan blocks owner access.
Loans apply to a whole allocation and end by explicit ticket release.
The native Box probe also checks diagnostic E0502 for overlapping borrows.
The model omits moves, reborrowing, lifetime inference, concurrency,
byte layout, pointer casts and allocation failures. The proofs describe
IR operations and assume valid pointer construction by the front end.

## Two-worker concurrency (#100)

Run `ruby tools/ml50_concurrency.rb > schedules.json` to regenerate the
Lean schedules and check each state with Ruby workers. Run
`ruby tools/ml50_concurrency.rb --replay schedules.json` to replay the saved
traces independently. The replay checks behavior and branch coverage.
It does not authenticate the issuer of the report.

Both workers increment one shared counter once. The plain profile models
two accesses with only program order. A conflicting pair from distinct
workers races even if the result happens to be 2. Simulated values describe
interleavings only and give no semantics to native C data races. Split SC
uses a sequentially consistent load and store, while fetchAddSC performs
one indivisible increment. In the lock profiles workers acquire both locks
before reading and release in reverse order after writing. A release
synchronizes with the next acquisition. Ordered workers both take lock 0
first. Inverted worker 1 takes lock 1 first.

The scheduler selects any enabled worker and never idles. The rank is the
number of remaining instructions, decreasing by one per successful step.
The respective bounds are 4, 4, 2, 12 and 12. No fairness assumption is
needed for these finite maximal executions. Each Ruby worker probes lock
availability with try_lock and immediately releases successful probes.
Queue synchronization controls replay only. Safety checks distinguish
unordered conflicts from lost updates on completion. Progress checks
distinguish completion from unfinished states without an enabled worker.
OS fairness, weak memory, compiler reordering and unbounded liveness are
outside this result.

## Numerical contracts (#101)

Install the reference runtime in a CPython 3.12 virtual environment with
`python -m pip install --only-binary=:all: --require-hashes -r tools/numeric/requirements.txt`.
The hashes cover Linux x86-64 and Windows AMD64. Set ML50_NUMERIC_PYTHON
to that environment's Python executable. Run `ruby tools/ml50_numeric.rb`
and `ruby test/ml50_numeric_test.rb --seed 101`.

Exact binary64 comparison uses all bits, including the sign of zero.
The bounded contract accepts finite nonzero values of the same sign
within a given number of representable steps. It rejects NaN, infinities
and zero. The runtime probes compare NaN by class only. The kernel
proofs cover the comparison contracts. Float arithmetic itself is tested
against Python and NumPy. Unconditional conversion to reals is rejected.

The currency fragment converts integer thousandths to cents using nearest
with ties to even. The sign of a rounded zero is retained in the replay.
The exact case and the half-cent error bound are proved separately for
all integer inputs. The Decimal comparison covers -2000 through 2000.

Broadcasting aligns axes from the right. Missing and singleton axes can
expand, including to a zero-length axis. Full scalar indexing supports
negative indices and computes row-major offsets. A successful offset
is proved smaller than the product of the dimensions. NumPy checks
all shape pairs through rank three with dimensions 0 through 3, and
all full indices from -4 through 3 per axis through rank two.

## Functional and logic fragments (#102)

Run `ruby tools/ml50_functional.rb` and
`ruby test/ml50_functional_test.rb --seed 102` with Node and SWI-Prolog.
SWIPL can specify a native executable. On Windows ML50_WSL_SWI can point
to the absolute Linux path of the extracted Ubuntu amd64 swi-prolog-core
package's usr directory under WSL.

Terms use de Bruijn indices. Closures retain their defining environment.
Delayed arguments retain the caller environment. The JavaScript emitter
uses lexical names by depth and rejects free indices. Strict application
passes values, call-by-name passes thunks and call-by-need memoizes each
thunk. For pure results both lazy targets use the by-name reference.
Separate tick counts check sharing. The fragment assumes safe natural
number arithmetic. The target harness rejects out-of-range sums.

The interpreter uses depth fuel 64 for replay. The explicit loop term
recurs with exactly one less fuel. Lean proves exhaustion for every fuel
and proves that a constant function can skip this argument. Only the
proved eager loop fixture maps exhaustion to a symbolic demand marker
in JavaScript. Other exhaustion or a process timeout fails the replay.
There is no general termination or compiler correctness claim.

The logic fragment joins two ordered edge goals on a shared variable.
The three facts range over all ordered triples of directed edges on three
nodes, including repeated facts. Each node is tried as the start.
SWI-Prolog findall preserves search order and duplicates. A separate
sort produces the answer set. Lean proves that answer normalization
preserves membership. The test excludes recursive rules, cut and
general term unification.

## Synchronous scan and dataflow (#103)

Run `ruby tools/ml50_synchronous.rb` and `ruby test/ml50_synchronous_test.rb --seed 103`
with Icarus Verilog and vvp. On Windows ML50_WSL_IV can point to the
absolute Linux path of the usr directory of the extracted Ubuntu amd64
iverilog package in WSL.

Each 6 ns scan samples reset, enable and data at 1 ns. The testbench flips
all pins at 2 ns except during initialization. At 3 ns the pipeline shifts
using the old first register and the sampled data. Reset dominates enable.
Disabled scans hold state. The timer counts consecutive high data samples
on enabled scans and saturates at two. The lamp retains its previous value
until publication at 5 ns. Observations at 6 ns include the stored image,
inverted pins and states before computation, after computation and after
publication. State bits from high to low encode first, second, two timer
bits and lamp. Time precision is 1 ps.

Lean proves the published transition agrees with tick from valid states
and that arbitrary input traces stay within four states from reset.
Simulation tries every four-scan trace and checks all 32 state/input pairs.
Four parallel mutant instances alter sampling, pipeline order, reset
priority or timer saturation. Each instance has one writer per register.
Nonblocking assignments and disjoint phases avoid scheduler races.
Unknown signals fail replay. The model excludes nondeterministic timing,
cross-clock behavior, metastability, synthesis and physical devices.
Simulation gives no PLC runtime or hardware certification.

## Guarded round trips (#104)

Run `ruby test/ml50_roundtrip_test.rb --seed 104` and
`ruby tools/ml50_roundtrip.rb` with the native profile toolchains.
ML50.RoundTrip lowers an arithmetic term into ML50.Expr and lifts exactly
the image of that translation. The two structural proofs yield separate
observational results for any semantic profile and fuel, including error
outcomes. The parser, wire transport and target text emitters are tested
by execution and remain outside the kernel proof.

The native contract allows integer unit in Fin 32, a positive integer qty
and an erased proof of qty ≤ unit. GuardedRoundTrip.guard! checks these
conditions before execution. Generated expressions require the attached
artifact contract when used outside this runner. Nulls, wrong runtime
types, out-of-range values, failed predicates, excessive expression size
and unsupported terms have distinct rejection codes. Prop witnesses cannot
be accessed as data. The wire fragment uses nonnegative decimal literals,
addition and multiplication. Each intermediate upper bound must fit
signed 32 bits. The adapter supports at most 31 nodes and 512 input bytes.

The Lean fixture lowers (unit + 3) * qty, then reads the reparsed target
back into Lean. The independent source fixture starts from unit * qty + qty
and is lifted before regeneration. All 496 valid rows run on each registered
bidirectional adapter. TypeScript executes through Node's type stripping.
SQLite is the only SQL dialect covered. Other registry entries remain
outside these two-direction claims.
