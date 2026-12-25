# SAS DATA step groups (#133)

The target is licensed SAS 9.4 with eight-byte IEEE binary64 numerics.
See [working with missing values](https://support.sas.com/documentation/cdl/en/lrcon/65287/HTML/default/p175x77t7k6kggn1io94yedqagl3.htm)
and [identifying BY groups](https://support.sas.com/documentation/cdl/en/lrcon/62955/HTML/default/a000761931.htm).
The native batch path has not yet been exercised with licensed SAS.

The reviewed program in test/fixtures/ml50/sas133/groups.sas reads
sorted integer group keys and a value. Its 28 missing codes are ordered
from ._ through ordinary missing and .A to .Z, below all numbers.
It emits the key, missing rank (28 for numbers), running balance,
missing count and first and last flags on every row. The retained
balance and missing count reset at each new key.

The integer model supports exact input magnitudes through 2^53.
An intermediate sum of magnitude 2^53 + 1 rounds to the adjacent
even endpoint. Larger magnitudes and fractional values are rejected.
The independent Ruby rule performs floating-point addition. The parity
of the endpoint matters for both signs. This scope excludes arbitrary
floating-point summation, user formats, macros and general DATA steps.
A source digest locks the reviewed statements and type assumptions.

Run `lake build ML50.SAS` and `ruby test/ml50_sas_test.rb`. The command
`ruby tools/ml50_sas.rb --model-only` records seed 133, 134 groups, 687 rows,
six rejected inputs, statements, axioms and regenerated code. Its
native status is blocked. The kernel proofs address the modeled state
transitions, predicates and restricted precision rule.

On a licensed host set ML50_SAS_EXE to the SAS executable and run
`ruby tools/ml50_sas.rb`. The batch driver uses -sysin, -log, -noterminal
and -nosplash and checks the version in the log. It requires the source
and regenerated steps to agree, then reruns each of eight mutations on
its first differing group. Compiler behavior, file input and numeric
formatting remain outside the kernel proofs.
