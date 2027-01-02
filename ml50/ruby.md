# Ruby leave and fee profile (#94, #95, #125)

`ruby40-leave/1` pins CRuby 4.0.10, Prism 1.8.2, RBS 3.10.0 and Date
3.5.1. The [fixture](../test/fixtures/ml50/ruby125/leave.rb) and its
[signature](../test/fixtures/ml50/ruby125/leave.rbs) reuse the existing
[PaidLeave](../import_examples/paid_leave.rb) logic. The frontend checks
Prism and RBS owner, method name, method kind and positional parameter
bindings. It rejects ambiguous overloads, a non-Integer approval signature,
dynamic sends, explicit raises and unresolved policy calls before checking
file hashes. It records signature strings, calls and half-open byte spans.
The four source and signature hashes restrict lowering to reviewed bodies
and types. This check does not infer arbitrary Ruby method types.

## Contract

The reference uses Ruby 4 [control expressions](https://docs.ruby-lang.org/en/4.0/syntax/control_expressions_rdoc.html),
[Integer](https://docs.ruby-lang.org/en/4.0/Integer.html) and
[Date](https://docs.ruby-lang.org/en/4.0/Date.html).

* Count both dates. A nonpositive interval is ineligible. Only Gregorian
  dates and whole days enter the profile.
* Cap remaining leave at a minimum of zero. The request must fit the
  balance. Nil and false disable requests. Zero and the empty string
  enable them.
* An employee approves amounts through 500. A manager overrides that
  method and approves any eligible request. Only approval debits leave.
* Quote five plus the floor of amount divided by ten, less two at and
  above 500. There is no fixed machine integer width.

The test crosses two receiver classes, five flags, seven date and balance
cases and twelve amounts, then adds 256 seed-125 generated rows. Python
calendar arithmetic supplies an independent reference. Eight changed
programs must disagree and reproduce in separate CRuby processes. The
generated Ruby code checks the closed receiver set, singleton methods,
parameter classes and Gregorian dates. Nine invalid calls exercise it.
Unreviewed RBS types, reflective calls, explicit raises and unknown methods
are rejected. The harness assumes fresh processes with no monkey patches.

## Compatibility evidence

The shared arithmetic subset enters both ML50::Adapters and the existing
ML50RubyAdapter LIR. The 268 distinct amounts are checked against CRuby
and the vendored RubyCore dynamic importer. RubyCore additionally runs
four truthiness cases and two dispatch cases. Date arithmetic and the full
leave routine are outside this RubyCore probe. The #95 bridge maps the
existing role and amount checks to a one-day request and compares all
5,015 policy rows in both source and generated Ruby.

Lean reuses rubyProfile, isTruthy and evalDiv. The theorems cover truth
values, floor division, fee form, receiver override, same-day and century
examples and the approved balance bound. General Gregorian equivalence,
dynamic lookup in arbitrary Ruby, the frontend and emitter remain outside
the proof. A local replay supplies no release approval.

## Bounded CRuby division source trace (#188 W188.1, W188.4)

`rails_formal/assurance/cruby_4_0_10_division_trace.json` pins the upstream
CRuby `v4.0.10` tag, commit and official release archive digest, plus SHA256
digests for the four source files used in this trace. In that tagged source,
`insns.def` routes `opt_div` through `vm_opt_div`; fixnum operands under the
operator redefinition guard use `rb_fix_div_fix`. A zero divisor returns the
fallback marker, and the ordinary `Integer /` implementation raises
`ZeroDivisionError`. The test runs the installed CRuby 4.0.10 executable,
checks that `-3 / 2` disassembles to `opt_div`, and observes `-3 / 2 == -2`,
`3 / -2 == -2`, `-3 / -2 == 1` and `1 / 0` raising `ZeroDivisionError`.
The runtime check requires `RUBY_REVISION` to equal the pinned source commit.
An offline recheck hashes the raw bytes of the four files in an extracted
official source tree; its negative control changes a temporary copy of
`numeric.c` and must reject it. Set `RUBY4_BIN` to the CRuby 4.0.10 executable
and `CRUBY_SOURCE_ROOT` to the extracted `ruby-4.0.10` directory when running
this test. Other negative controls reject altered manifest digests, arithmetic
results and opcode evidence.

This is a pinned source-path inventory and a finite observation of the local
CRuby executable. It does not reproduce a CRuby build or establish equivalence
between CRuby generated code/VM IR and the Lean model; JIT configurations,
other CRuby versions and arbitrary Integer operands are outside this check.
The upstream source is referenced by tag and digest, not vendored.

## Replay

```sh
RUBY4_BIN=/path/to/cruby-4.0.10 CRUBY_SOURCE_ROOT=/path/to/ruby-4.0.10 ruby test/cruby_division_trace_test.rb
lake build ML50 lean_ruby
(cd vendor/ruby-lean/ruby-lean && lake build rubycore)
ruby tools/ml50_ruby.rb > .lake/ruby125-report.json
ruby test/ml50_ruby_leave_test.rb
```

Use the pinned Ruby gems, Python 3.12 and the project Lean toolchain.
ML50_LEAN_RUBY and RUBYCORE_BIN can point to existing builds, as in the
recorded Windows replay. Their binary digests are recorded separately.
The clean checkout rebuilt the ML50 library and reused both executables.

## Issue #95 shared-policy consumer slice

`test/fixtures/ml50/dogfood/ruby` is a separate external-consumer fixture for
the current #95 policy: roles 1 and 2 with amounts 1 through 750 are allowed;
role 2 or an amount through 250 is approved; the fee uses a 375 threshold.
Two Ruby source modules have RBS signatures, and a Python 3.12 oracle checks
the complete role 0..3 by amount 0..751 domain from a copied temporary
consumer with a Ruby 4.0.10 Bundler lockfile. The consumer also invokes the
existing `ruby40-leave/1` CLI under that lockfile.

This policy deliberately remains separate from `ruby40-leave/1`: the older
leave profile approves employee amounts through 500 and accepts amounts up to
1000. For role 1 and amount 375, it returns approved/net 417 while the current
#95 policy requires rejected/net 0. The new fixture checks that this mismatch
does not get counted as a match. The four pure authorization/accounting
methods now use the existing Prism/RBS Ruby importer and Level 1 Lean output.
`test/ml50_ruby_dogfood_consumer_test.rb` elaborates the generated Lean and
compares all 3,008 rows in the role 0..3 by amount 0..751 domain with the
independent Python oracle, including fee and net. It also checks 256 probes
generated with seed 125 and 13 explicit edge inputs through CRuby, Python and
the generated Lean artifact, including negative values and Integers up to 101
digits. A test-generated Lean file
defines `RubyDogfood.SourceBinding.generated_eq_model` and
`generated_correct`, proving for every `Int` input that the exact generated
artifact equals `ML50.DogfoodPolicy.decide` and satisfies its universal
contract. The Lean theorem proves the importer-generated artifact; the
independent CRuby comparison is still finite and does not establish that Ruby
runtime behavior refines it for every input. Tenant and database properties
are outside this scalar policy.
