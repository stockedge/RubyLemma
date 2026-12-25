# OCaml approval (#138)

Target OCaml 5.3.0 on a 64-bit host with Sys.int_size = 63.
References cover [machine integers](https://ocaml.org/manual/5.3/api/Int.html)
and [expressions](https://ocaml.org/manual/5.3/expr.html).

The reviewed policy accepts Anonymous, Member of int and Admin of int.
Trace digits are 1 for entry, 2 for charge, 3 for the member cap check,
4 for administrator completion and 5 for the exception handler. Each
effect is sequenced by a semicolon or a let binding. No ordering is
assumed for function arguments. Both negative payloads stop at 125.
A member whose sum wraps to a negative value is denied at 1235. An
administrator returns the wrapped amount at 124.

Run `lake build ML50.OCaml` then `ruby test/ml50_ocaml_test.rb`.
Run `ruby tools/ml50_ocaml.rb` with ocamlc and ocamlopt on PATH for
typedtree inspection, 513 comparisons in each direction and eight
mutation witnesses. The first counterexample from bytecode is replayed
using native compilation. General parsing, arbitrary effectful expressions,
compiler correctness and emitted-code behavior are outside the Lean
proofs. A model-only pass cannot substitute for OCaml execution.
