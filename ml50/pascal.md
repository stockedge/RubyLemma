# Checked invoice settlement (#120)

`fpc322-settlement/1` targets Free Pascal 3.2.2 on Linux x86-64 in Delphi
mode. The compiler receives `-n -Mdelphi -Cr -Co -O1` and the matching RTL
directory. The driver also sets R+ and Q+. The reference is the FPC
manual for [range checks](https://www.freepascal.org/docs-html/current/prog/progsu65.html),
[overflow checks](https://docs.freepascal.org/docs-html/current/prog/progsu64.html)
and [arithmetic operators](https://docs.freepascal.org/daily/doc/ref/refsu47.html).

The [function](../test/fixtures/ml50/pascal120/settle.pas) is parsed by a
closed sequence of typed grammar rules. Each node records its tokens and
zero-based half-open ASCII span. The record, enum, pointer and exception
bindings come from the [driver](../tools/ml50_pascal_driver.pas).
Only whitespace variation between tokens is supported. Unknown symbols,
additional statements, changes to the declaration or operators, compiler
directives and comments in the function are rejected. No general Pascal
parser, arbitrary pointer provenance, object dispatch or unchecked mode
is claimed.

## Settlement contract

1. A nil invoice returns nil. A suspended account returns blocked.
2. A regular invoice adds nine to the amount. A premium invoice deducts
   five. Signed Int64 overflow precedes all divisor checks.
3. Zero parts returns zero. The minimum Int64 divided by minus one is
   explicitly classified as overflow before native division.
4. Divide toward zero. The residue has the dividend's sign when nonzero.
   A share outside the signed SmallInt range raises a range error.
   Otherwise return the share and residue as signed decimal integers.

The generated function replaces the set test with a case statement.
Its input guard checks presence, enum ordinal and SmallInt bounds before
conversion. Amount is assumed to be an Int64 on the input wire.
The 420 boundary cases include both signs of divisor, nil, suspended
accounts and both endpoints of the target share. Seed 120 adds 300
distinct generated invoices. Eight changed programs must disagree with
the Python oracle, then reproduce on a second build. Ruby recomputes the
archive using integer remainder. Six invalid rows exercise both guards.

## Replay

On Linux install fp-compiler-3.2.2 and fp-units-rtl-3.2.2. Windows uses
WSL with the Ubuntu amd64 3.2.2+dfsg-49 packages in .lake/fpc120 or a
Linux directory supplied by ML50_FPC_PACKAGES. Package digests are
checked before extraction into a fresh temporary directory.

```sh
lake build ML50
ruby tools/ml50_pascal.rb > .lake/pascal120-report.json
ruby test/ml50_pascal_test.rb
```

Lean checks plan identity, nil and membership decisions, adjustment
bounds, the conditions for successful division and reconstruction of the
net amount. Source parsing, exception mapping, emitted code, the compiler
and RTL are outside the kernel proof.

## Delphi compatibility

The separate Embarcadero Delphi result is unverified. To establish it,
compile both functions with a Delphi console driver using the same
Int64, SmallInt, enum ordinals, range and overflow switches. Compare the
ordered outputs and exception classes on the archived domain and guard
rows. Record the compiler build, target, flags, source and executable
digests independently. Delphi mode in FPC supplies no Delphi credit.
