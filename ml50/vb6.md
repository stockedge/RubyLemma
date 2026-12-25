# Classic Visual Basic fee model (#131)

## Evidence boundary

The target is a licensed Windows Visual Basic 6.0 compiler and native
executable. See Microsoft's [VB6 support statement](https://learn.microsoft.com/en-us/previous-versions/visualstudio/visual-basic-6/visual-basic-6-support-policy).
The VB6 project and driver are pending their first licensed build.
A modern .NET compiler, VBA host or installed runtime DLL cannot establish
that the original or regenerated project compiles and runs under VB6.

Run `lake build ML50`, `ruby test/ml50_vb6_test.rb` and
`ruby tools/ml50_vb6.rb --model-only` for the kernel and arithmetic checks.
The model report always sets native_status to unverified. On a licensed
Windows host, set ML50_VB6_EXE to the full path to VB6.EXE and run
`ruby tools/ml50_vb6.rb`. This mode requires compilation and execution
of both modules, detects eight mutations and reruns their witnesses.
It fails on missing tools, timeouts and incomplete output. Native results
remain subject to review before release.

## Contract

The reviewed module is test/fixtures/ml50/vb6131/Fee.bas. Its Variant
input is Empty, Null, a Long or the specific string "not-a-number".
The two ByRef arguments are distinct variables of types Integer (16 bits)
and Long (32 bits). Other variants, locale-dependent numeric strings,
aliased arguments and arbitrary VB6 modules are outside this model.
The source digest locks the signature, control flow, conversion order
and exception handler. The emitter accepts the proven fee of 25 only.

The expected order is to increment attempts first. Counter overflow
leaves both references unchanged. Null returns 94, Empty contributes
zero and a nonnumeric string raises error 13. Conversion to Integer
precedes the negative-value check. A negative Integer returns 5.
Conversion overflow or a total above 32767 returns 6. Only success
assigns the total. Each model observation records the code and both
final references. The domain crosses 20 raw values, five totals and
six counters, with six additional rejected wire values. The Lean
theorems concern these rules, excluding parsing, native compilation,
the VB runtime and emitted-source equivalence.
