# Visual Basic 16.9 decision profile for #116

Build with `lake build ML50` and run `ruby tools/ml50_vb.rb` at the repository
root from a clean checkout. Use .NET SDK 8.0.424 with runtime 8.0.30,
Python 3.12 and Ruby. [Roslyn](../adapters/ml50/vb/Program.cs) compiles
VB.NET in memory with release optimization, integer overflow checks,
Option Strict On, Option Explicit On and Option Compare Binary. The host
uses invariant culture. [The typed tree](../adapters/ml50/vb/decision.ast)
pins the tokens, expression types and resolved operators. Source spans are
half-open offsets in LF-normalized ASCII text. Only the reviewed program
shape is accepted. Diagnostics, directives, alternative comparison modes
and silent narrowing are rejected.

## Decision and domain

For the [decision function](../test/fixtures/ml50/vb116/Decision.vb),
a Nothing or empty code gives missing. Other codes than OK and a Nothing
amount give deny before arithmetic. Add amount and adjustment as checked
Int32. Divide this total by two as Double and separately divide the same
total by the number of units as Integer with truncation toward zero.
Report the whole quotient and authorize only when the half is at least
2.5 and the quotient is positive. A zero unit count raises an exception.
The minimum integer divided by minus one overflows. A prior addition
overflow takes priority over both division outcomes.

The references are [Option Strict](https://learn.microsoft.com/en-us/dotnet/visual-basic/language-reference/statements/option-strict-statement),
[Option Compare](https://learn.microsoft.com/en-us/dotnet/visual-basic/language-reference/statements/option-compare-statement),
[integer division](https://learn.microsoft.com/en-us/dotnet/visual-basic/language-reference/operators/integer-division-operator)
and [floating division](https://learn.microsoft.com/en-us/dotnet/visual-basic/language-reference/operators/floating-point-division-operator).
The floating divisor is fixed at two. Every valid Int32 half fits exactly
in binary64. The Lean comparison uses scaled integers. Arbitrary floating
divisors, locale-sensitive collation and late binding are outside this profile.

## Evidence boundary

The [Lean model](../formal/ML50/VisualBasic.lean) verifies the plan, null
priority, case-sensitive example, exception precedence and ordinary result.
The reverse wrapper checks all three wider integer parameters before narrowing.
The wire encodes Nothing as an underscore and empty text as a hyphen. Other
code inputs in the replay are literal ASCII tokens. The [run](../audit/ml50-vb-116.json)
uses 432 explicit and 384 seeded inputs, six reverse rejection cases, two
compiler diagnostics, five rejected trees and eight separately rerun mutants.

The kernel checks the lowered decision plan. Roslyn attribution, translation,
native execution and reverse printing remain outside that proof. The common
condition hashes bind candidate evidence only. Independent review, a current
snapshot check, signing and hosted CI remain open.
