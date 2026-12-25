# Neutral Example core specification

This is a repository-authored neutral specification for pipeline tests. It is
not a real language standard and grants no implementation claim.

## Supported subset

- integer literals in the range 0..255
- addition of two integer literals
- comparison of integer values with `<`, `<=`, `=`

## Explicitly outside the subset

- reflection, dynamic dispatch, native calls
- I/O, concurrency, and floating point

## Observations

The only observation is the integer result of an expression. A program that
does not produce an integer result is rejected.
