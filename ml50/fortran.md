# Fortran matrix profile (#124)

The `f2008-matrix/1` profile uses fparser 0.2.1 with the Fortran 2008
grammar and gfortran 15.2.0 on Linux amd64. It pins the normalized
[aggregate routine](../test/fixtures/ml50/fortran124/aggregate.f90).
The frontend records statement types, inclusive one-based line spans
and normalized syntax, then extracts the shape, divisor and limit.
It rejects altered kinds, unbound indices and unreviewed operations.
Only the reviewed pure subroutine is supported.

The reference follows the GNU Fortran documentation for
[ISO_FORTRAN_ENV](https://gcc.gnu.org/onlinedocs/gfortran/ISO_005fFORTRAN_005fENV.html),
[RESHAPE](https://gcc.gnu.org/onlinedocs/gfortran/RESHAPE.html),
[SUM](https://gcc.gnu.org/onlinedocs/gfortran/SUM.html) and
[IEEE arithmetic](https://gcc.gnu.org/onlinedocs/gfortran/IEEE-modules.html).

## Contract

A 2 by 3 int32 matrix arrives in column order. The first two elements
form column one. Both indices start at one. Widen each element to int64
before summation. Return the total, selected element, selected column sum,
integer mean truncated toward zero, signed bit patterns of the real32
and real64 means, and whether the real64 mean lies in [-10, 10].
The input and division round separately to nearest with ties to even.
All nonzero results in this domain are normal. The independent Python
reference uses integer arithmetic to obtain significands and exponents.
Ruby recomputes the observations with native floating-point packing.

The reverse program flattens the matrix, uses explicit offsets and checks
the equivalent integer interval [-60, 60]. The nearest out-of-range
rational mean differs from a boundary by 1/6. The whole boundary range
is exactly representable before division. The argument about IEEE rounding
is outside the formal proof.

Twenty fixed matrices and 108 seed-124 generated matrices exercise all
six positions. Eight invalid vectors test narrowing and both index bounds.
Both programs run at -O0 and -O2 with -std=f2008 -fcheck=all
-ffp-contract=off -fno-fast-math -frounding-math -Werror.
Eight mutants must disagree at -O0 and reproduce at -O2.

## Replay

Use Ubuntu 26.04 amd64 with GCC 15, libc development files, Python 3,
Ruby and the project Lean toolchain. On Windows the helper uses WSL.
The CI workflow lists the Ubuntu package URLs. Download the four packages
into .lake/f124 or set ML50_FORTRAN_PACKAGES to their Linux directory.
The helper checks package hashes and extracts to a temporary directory.

```sh
lake build ML50
ruby tools/ml50_fortran.rb > .lake/fortran124-report.json
ruby test/ml50_fortran_test.rb
```

Lean proves offset bounds, distinctness, column stride, the widened sum
bound, integer division reconstruction and inclusive integer thresholds.
The parser, compiler, runtime, emitted source and floating-point operations
are checked by replay and remain outside the kernel proof. NaNs, infinities,
arbitrary ranks, nondefault lower bounds and other rounding modes are
outside this contract.
