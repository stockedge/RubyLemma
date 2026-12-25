# Rust fee profile (#119)

The reviewed program is [fee.rs](../test/fixtures/ml50/rust119/fee.rs).
The frontend checks the normalized source digest and compares the complete
typed [MIR](../adapters/ml50/rust/fee.mir) from rustc 1.96.1 with the reviewed
listing. It extracts the four error tags and surcharge, checks the zero test
and probe constants, and records zero-based half-open ASCII source spans.
The MIR text format is unstable. Changes to the compiler, source or MIR must
be reviewed before translation. No arbitrary Rust, unsafe code, custom Drop,
multiple active loans, async or general lifetime inference is supported.

## Contract

Use edition 2024 and the Rust Reference for [moves](https://doc.rust-lang.org/reference/expressions.html),
[borrowing and overflow](https://doc.rust-lang.org/reference/expressions/operator-expr.html),
[checked u16 operations](https://doc.rust-lang.org/std/primitive.u16.html)
and [compiler switches](https://doc.rust-lang.org/rustc/codegen-options/index.html).

The caller transfers a non-Copy order by value. A shared borrow permits a
subtotal read. Units may be absent. All present values and prices are u16.
The first applicable rule wins.

| Condition | Result |
| --- | --- |
| Missing quantity | Err(1) |
| Zero quantity | Err(2) |
| Mathematical product exceeds 65535 | Err(3) |
| Product plus seven exceeds 65535 | Err(4) |
| Otherwise | Ok(product plus seven) |

A separate arithmetic probe substitutes zero for absent units. It panics
on overflow with checks enabled and wraps modulo 65536 with checks off.
The driver catches only overflow panics in the probe. A panic in the safe
fee fails the process. Both builds must agree on the safe result.

## Replay

Use the repository Lean toolchain, Python 3.12, Ruby and rustc 1.96.1.

```sh
lake build ML50
ruby tools/ml50_rust.rb > .lake/rust119-report.json
ruby test/ml50_rust_test.rb
```

The runner uses -Dwarnings -Funsafe-code -Cpanic=unwind, with opt-level 0
and overflow-checks=yes or opt-level 3 and overflow-checks=no. It exercises
120 fixed and 520 seed-119 generated orders in both modes for the original
and emitted code. Each of eight mutations must yield a reproducible witness.
Six invalid wire values must fail decoding. Compile failures cover use after
move, move with an outstanding borrow, overlapping mutable and shared access,
and passing a reference instead of an owned value.

Lean proves the fee classification and the probe laws over natural numbers
and checks a single shared borrow lifecycle. The state model abstracts from
the full borrow checker. Parsing, MIR extraction, code generation, panic
handling, rustc and the linker are outside the kernel proof. The runtime
comparison is sampled and the evidence is local to the recorded host.
