# MATLAB matrix aggregation (#134)

Target MATLAB R2025b in batch mode. The references are MathWorks'
[array indexing](https://www.mathworks.com/help/matlab/math/array-indexing.html),
[array and matrix operations](https://www.mathworks.com/help/matlab/matlab_prog/array-vs-matrix-operations.html)
and [NaN detection](https://www.mathworks.com/help/matlab/ref/double.isnan.html).

The reviewed input is test/fixtures/ml50/matlab134/aggregate.m.
Two real 2 by 2 double matrices are supplied in column order. Each entry
is NaN or an integer between -1000 and 1000 inclusive. Products and
sums stay within the exact integer range. The index is an integer of
magnitude at most 2^53. Values outside 1 through 4 return bounds.
The four observations are the indexed matrix product, the indexed
elementwise product and their respective sums. An indexed NaN remains
distinguishable from a failed lookup. The wire format identifies both
signs of zero and excludes infinities, fractions and complex values.

Run `lake build ML50.Matlab`, `ruby test/ml50_matlab_test.rb` and
`ruby tools/ml50_matlab.rb --model-only`. The comparison uses 128 pairs
of matrices and seven indices, including a NaN at each of the eight
operand positions. The independent Ruby rule uses floating-point
arithmetic. The Lean model uses optional integers. The emitter checks
the fixed shape and emits the all-dimensions reduction.

The native status remains blocked until a licensed run. On a MATLAB
host set ML50_MATLAB_EXE to the full executable path and run
`ruby tools/ml50_matlab.rb`. The batch script checks the release and
compares both programs before trying eight mutations. Octave is not
accepted as evidence. The digest locks the source and shape. General
MATLAB parsing, compilation and native behavior remain outside the
kernel proofs.
