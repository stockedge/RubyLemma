# Contributing

## Setup

1. Install [`elan`](https://github.com/leanprover/elan): `curl https://elan.lean-lang.org/elan-init.sh -sSf | sh`. The first `lake` call downloads the Lean version pinned in `lean-toolchain`.
2. Install Ruby 3.2 or newer (`.ruby-version` has the development version, 3.4.5). `scripts/sync_verified.sh` refuses to run on an older Ruby.
3. `lake build`: a clean build takes about a minute on a recent laptop.
4. Use a UTF-8 locale (`LC_ALL=en_US.UTF-8` or `C.UTF-8`) when running the Ruby tests; the oracle JSON contains non-ASCII text.

Last checked with Lean `v4.36.0`, and Ruby 3.4.5 locally. CI runs Ruby 3.2, 3.3 and 3.4.

## Generated Ruby is committed

`rails_example/app/verified/*.rb` is generated from `Examples/*.lean` and committed on purpose:

- Ruby users and the sample tests run without a Lean installation.
- CI regenerates the files and fails on any `diff -ru`, so the committed copy cannot silently drift from the transpiler.

After changing anything under `LeanRuby/Frontend`, `LeanRuby/Emit`, `LeanRuby/CoreToRuby` or `Examples`, run

```bash
./scripts/sync_verified.sh
```

and commit the result in the same change. Never edit those files by hand.

## Checks

```bash
lake build --wfail                         # warnings are errors
lake env lean test/verify_proofs.lean      # no sorry / non-standard axiom in any project theorem
ruby -w test/differential_test.rb          # needs Lean (runs `lake exe lean_oracle`)
ruby -w rails_example/test/rails_integration_test.rb   # Ruby only
```

`verify_proofs.lean` audits every theorem in modules outside the Lean toolchain and also fails if a `.lean` file under `LeanRuby/` or `Examples/` is not imported (so a new module cannot escape the audit). It prints the theorem counts; do not copy numbers into docs.

The generated Ruby must also match the transpiler output:

```bash
tmp_dir="$(mktemp -d)"
./scripts/sync_verified.sh "$tmp_dir"
diff -ru rails_example/app/verified "$tmp_dir"
```

## Adding an example

1. Create `Examples/Foo.lean` (UpperCamelCase; the file name becomes the Ruby module `Foo` and the output `foo.rb`).
2. Add `import Examples.Foo` to `Examples.lean`. `sync_verified.sh` fails with a message if it is missing.
3. Run `./scripts/sync_verified.sh` and commit `rails_example/app/verified/foo.rb`.
4. To cover it in the differential test: add a `require` and a check in `test/differential_test.rb`, and oracle vectors in `test/lean_oracle.lean`.

## Adding a primitive operation

A primitive has to be added to the verified model (steps 1 to 5) and to the frontend, printer and tests (steps 6 to 9). The Lean compiler flags a missing `compilePrimOp` case, but a missing `evalPrim` or `evalRPrim` case only surfaces as a runtime "type/arity mismatch" error (those matches end in a catch-all), so check them by hand.

1. `LeanRuby/CoreToRuby/Core.lean`: constructor in `PrimOp` and its case in `evalPrim`.
2. `LeanRuby/CoreToRuby/RubyAST.lean`: constructor in `RPrim` (reuse an existing one if the Ruby operation is the same).
3. `LeanRuby/CoreToRuby/RubySem.lean`: case in `evalRPrim`.
4. `LeanRuby/CoreToRuby/Compile.lean`: case in `compilePrimOp`.
5. `LeanRuby/CoreToRuby/Proofs.lean`: case in `compilePrim_sound`; if the Ruby formula is not obviously Lean's operator, add a `*_bridge` theorem.
6. `LeanRuby/Frontend/PrimMap.lean`: mapping in the primitive table (Lean declaration name and arity).
7. `LeanRuby/Emit/Expr.lean`: print the `RPrim` case; if it needs a helper, add it to the runtime in `LeanRuby/Emit/lean_runtime.rb` (the `RPrim` ↔ runtime function table is at the top of `LeanRuby/Emit/Runtime.lean`). `Runtime.lean` embeds the `.rb` with `include_str`, and `lakefile.toml` lists it under `needs`/`input_file` so lake rebuilds when it changes; as a result every edit to the `.rb` rebuilds all of `LeanRuby`, proofs included (about 35 s). Bump `RUNTIME_VERSION` when the runtime API changes incompatibly.
8. `test/lean_oracle.lean` and `test/differential_test.rb`: vectors that exercise the new primitive, including boundary values.
9. Regenerate with `scripts/sync_verified.sh`, and update the mapping table in `README.md`.

Steps 6 to 9 are trusted code: the soundness proof does not cover them, so the tests in step 8 are the only check.

A new value type additionally touches `Ty`, `Val` and `Val.view` in `Core.lean` (and `Lit` if it has literals), `RVal` in `RubyAST.lean` and `RVal.view` in `RubySem.lean`, `compileVal` in `Compile.lean`, the case in the simulation proof if `Proofs.lean` stops going through, the type mapping in `Frontend/TypeLower.lean`, and the boundary guards in `Emit/Adt.lean` and `lean_runtime.rb`.

## Style

- Fail fast: reject unsupported input with an error instead of skipping or defaulting.
- Comments say why (spec reasons, library quirks, invariants), not what.
- No `sorry`, no `native_decide`, no `axiom` in project code.
- Keep README claims at the level the tests and proofs support: say "tested" for tests and "proved" only for theorems.

## Adding a Ruby -> Lean example

1. Put `foo.rb` (one `module Foo` of `def self.name` methods, or one `class Foo`) and `foo.rbs` in `import_examples/`. For a class, list the methods to import, one per line, in `import_examples/foo.methods`.
2. Run `./scripts/sync_imported.sh`, add `import ImportedExamples.Foo` to `ImportedExamples.lean`, and commit the generated `ImportedExamples/Foo.lean`. Never edit it by hand.
3. Prove properties in `ImportedExamples/FooProofs.lean`; `lake build` re-checks them whenever the Ruby changes.
4. `ruby -w test/import_ruby_test.rb` runs every example through MRI and Lean and compares. To accept a new Ruby construct, extend `ParsePrism.lean` (syntax), `Elaborate.lean` (typing and both readings), `LeanPrinter.lean`, and, for a new operator, the tables in `Lift.lean` with `LiftProofs.lean` (they must still agree), and add a positive example plus a rejection case to the test.
