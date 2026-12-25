# C# 12 payroll profile for #114

Build with `lake build ML50` and replay with `ruby tools/ml50_csharp.rb`.
The driver uses Python 3.12, the .NET SDK 8.0.424 and runtime 8.0.30.
It builds the [Roslyn host](../adapters/ml50/csharp/Runner.csproj)
with SDK-local compiler assemblies and an empty package source list.
Compilation uses C# 12, nullable annotations, release optimization and
explicit checked and unchecked regions. The runner rejects diagnostics.
The [tree contract](../adapters/ml50/csharp/payroll.ast) fixes syntax,
tokens, types and resolved method symbols. The IR also records spans.
Only the omitted size inside [] has a zero-width source position.

## Rule

The [payroll fixture](../test/fixtures/ml50/csharp114/Payroll.cs) returns
null immediately for absent gross pay. Otherwise take the first non-null
adjustment in enumeration order, defaulting to zero. A zero adjustment
wins over any later amount. Sum the two decimal amounts, then round
to the nearest cent with ties to even. Increment the signed 32-bit revision.
At the maximum, strict mode raises OverflowException and unchecked mode
wraps to the minimum. The wire result is integer cents and revision.

The references are [FirstOrDefault](https://learn.microsoft.com/en-us/dotnet/api/system.linq.enumerable.firstordefault?view=net-8.0),
[midpoint rounding](https://learn.microsoft.com/en-us/dotnet/fundamentals/runtime-libraries/system-midpointrounding)
and [overflow contexts](https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/statements/checked-and-unchecked).
Each amount is an integral number of thousandths with magnitude at most
10^18 thousandths. The exact sum fits decimal and the rounded cents fit
Int64. Other scales, arbitrary decimal arithmetic and effectful iterators
are outside the profile. The reverse wrapper checks amounts, array presence,
integer bounds and strict-mode tags before narrowing.

## Evidence

The [Lean module](../formal/ML50/CSharpPayroll.lean) proves selection order,
nearest-cent distance and parity at ties for signed inputs, missing gross
priority, both increment boundaries and the ordinary payroll result.
The [clean replay](../audit/ml50-csharp-114.json) records 240 explicit rows
and 300 seeded rows. The reference computes cents with Python Decimal.
Seven mutations are compiled and replayed individually. Nine out-of-domain
inputs exercise reverse guards. Roslyn parsing, extraction, generated C#,
runtime decimal behavior and the harness remain outside the kernel proof.

The [profile evidence check](../lib/ml50/profile_evidence.rb) uses the
shared condition snapshot validator, proposition hashes and canonical
digests. It binds the five conditions per issue for #110 through #114 to
specific portions of each execution report. Run the five tools in the
same clean checkout to generate matching evidence. Each checks the commit
and tracked input contents before producing candidate bindings. The
[combined index](../audit/ml50-profile-bindings-114.json) preserves their
hashes and condition associations. This step grants no review, freshness,
signature, release or capability credit. Independent contract approval,
live snapshot validation and hosted CI remain outstanding.
