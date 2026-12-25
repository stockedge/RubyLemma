# Go authorization and fees (#123, #95)

The `go122-fee/1` profile uses Go 1.22.12 gc with GOARCH=386 and
GOARCH=amd64, CGO_ENABLED=0, GOTOOLCHAIN=local, GOWORK=off and -trimpath.
The runner executes both native binaries and checks strconv.IntSize before
accepting output. The host must support both architectures.

The [Go specification](https://go.dev/ref/spec) defines integer arithmetic,
interface comparisons, slicing and panic behavior. The frontend uses
go/parser, go/ast, go/types with per-target sizes, and
[go/ssa v0.24.0](https://pkg.go.dev/golang.org/x/tools@v0.24.0/go/ssa).
It checks the complete normalized [function source](../test/fixtures/ml50/go123/fee.go)
and SSA instruction digest, verifies all recorded half-open byte spans,
then lowers the typed update and slice offsets. Type errors, imports,
unreviewed control flow and changed alias relations fail closed. The
existing straight-line SDK adapter retains its own contract.

## Reference

An empty interface yields absent. A typed nil *Account and a string guest
yield invalid. An inactive account yields denied. None of these cases
evaluates a division. An active account adds seven to the middle cell
through a left slice. The first element of the overlapping right slice
observes the updated net. All storage is local to the call.

The reference uses signed two's-complement wrap at the target width.
Integer division truncates toward zero and the remainder has the
dividend's sign when nonzero. Dividing the minimum integer by minus one
returns that minimum with zero remainder. A zero divisor produces a
runtime panic. The driver only recovers a runtime integer division by
zero error. Other panics terminate the replay.

Per width, 350 fixed rows cross five actor cases, ten bases and seven
divisors. Seed 123 plus the width generates 162 more. Eight invalid calls
across both targets test input narrowing and actor bounds. Each of eight
mutations must disagree on both architectures and reproduce in new
executables. The emitted program replaces the shared cell with a local
scalar. Lean proves the shared read, wrap bounds, minimum division,
nil distinction, zero divisor behavior and reconstruction law.

## Shared policy

For #95 the driver maps role and amount eligibility to account activity.
On an eligible row, setting the base to amount minus seven restores the
amount before division by ten. Lean proves restoration on amounts 1–1000.
The driver applies the remaining fee and approval rules and compares the
ordered output with [the common Go fixture](../test/fixtures/ml50/policy/policy.go)
for all 5,015 role/amount pairs. Ruby independently checks the four
output digests. This supplies Go evidence for the multi-language gate.

## Replay

Set ML50_GO to the Go 1.22.12 executable or put it on PATH. The module
in adapters/ml50/go123 pins the SSA dependency. Use the project Lean
toolchain, Python 3.12 and Ruby.

```sh
lake build ML50
ruby tools/ml50_go.rb > .lake/go123-report.json
ruby test/ml50_go_fee_test.rb
ruby test/ml50_policy_test.rb --seed 95
```

The frontend, bridge driver, panic classification, emitted Go, compiler
and runtime remain outside the Lean kernel proof. Arbitrary slice
mutations, escaping references, concurrency and arbitrary interfaces
are outside this profile. The sample is not exhaustive over machine
integers.
