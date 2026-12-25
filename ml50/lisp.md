# Common Lisp recursive permission check (#149)

Target SBCL 2.2.9 on Ubuntu 24.04. Run `lake build --wfail ML50.CommonLisp`,
`ruby test/ml50_lisp_test.rb` and `ruby tools/ml50_lisp.rb`. The native driver
uses `sbcl --noinform --disable-debugger --script driver.lisp`. See the
[SBCL manual](https://www.sbcl.org/manual/) for script processing.

The accepted form is the fixture's single DEFUN with a threshold of
0 through 9999. The reader restricts tokens, nesting and size before
checking the whole syntax tree. The threshold has a half-open ASCII byte
span after LF normalization. User macros, dispatch notation, package
qualifiers, extra forms and unbound symbols are unsupported. Only the
listed uses of standard operators and macros are admitted. The SBCL
reader disables read-time evaluation. Run the Ruby entry point, which
validates the source before invoking the fixture harness.

NIL amounts contribute zero. NIL denies access while integer zero and
the member keyword are true. The local recursive function captures the
outer threshold even though a second binding of the same name supplies
the initial accumulator. Return a Boolean followed by an unbounded sum.
The emitted source renames the inner binding. The driver checks both
values and their types on three roles times the empty list and 512
triples. Include both signs of 2^100. Require a complete trace for each
of five compiled mutations.

The in-memory Lean and Ruby runs agreed on 1539 observations. The kernel
proofs model a closure over an integer and a pair of return values.
SBCL execution, macro expansion and correspondence of the reader with
the Common Lisp implementation need separate evidence.
