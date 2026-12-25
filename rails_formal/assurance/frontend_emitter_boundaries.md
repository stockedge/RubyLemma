# Frontend, emitter, and round-trip boundaries

This note defines what is proved, what is translation-validated, and what is only
tested for the Lean -> Core -> Ruby path and the Ruby -> Lean -> Ruby round trip.
It accompanies `lib/rails_formal/frontend_emitter_validation.rb`.

## LCNF -> Core acceptance

`LeanRuby.Frontend.transpileModules` accepts a declaration only after:

- type lowering (`Frontend/TypeLower.lean`) maps `Nat`, `Int`, `Bool`, `String`,
  `Unit`, `List`, `Option`, `Prod`, and known inductive types;
- unsupported types (`Float`, `Char`, `UInt*`, `Array`, `ByteArray`, ...) and
  higher-order function types are rejected, not approximated;
- every callee is lowered and its arity matches the call site
  (`checkExprCallsArity`);
- duplicate Ruby-visible declaration names are rejected;
- declarations that cannot be lowered are reported in `skippedDecls`, and a
  call to one of them fails.

`FrontendEmitterValidation.acceptance` runs `lean_ruby report` and rejects a
module with skipped declarations or uncertified theorems. It records the
Prop-invariant boundary separately instead of treating it as proved.

## RubyAST -> Ruby source

`compileProg_sound` proves the successful Core -> Ruby-AST direction. The
printer is **not proved**. `FrontendEmitterValidation.structural_validation`
therefore:

- runs `ruby -c` on the emitted file;
- parses it with Ripper and collects method definitions;
- checks that every exported Lean function has a Ruby wrapper method;
- records the source digest.

`FrontendEmitterValidation.emitter_differential` runs a finite set of
`Examples.ListAndOption` vectors through the Lean oracle (native Lean,
`evalCore`, and `evalRuby`) and through the freshly emitted Ruby. A mismatch is
reported as `disagree`; this is finite evaluation validation, not a universal
correspondence proof.

An artifact whose digest or structure changes is rejected. The mutation test
changes a generated comparison and shows that the recorded evaluation no longer
matches.

## Boundaries

- Type erasure: `Prop` fields, `Fin`, and `Subtype` invariants are not enforced
  at the Ruby boundary. `rails_formal/assurance/refinement_erasure_contract.json`
  lists every accepted erased type; an unlisted type rejects the module.
- Nat/Int: generated code uses `LeanRuntime` checks and the documented
  `MAX_NAT_BITS` limit. Arithmetic mappings have Lean proofs; resource limits do
  not.
- Name collisions: the printer renames colliding Ruby methods deterministically;
  structural validation checks the emitted wrapper names, not a universal
  renaming theorem.
- Recursion: deep non-tail recursion is bounded by the Ruby stack and reported
  as `LeanRuntime::StackDepthError`; the runtime resource policy is outside the
  proof.
- Exceptions and dispatch: printer/runtime behavior is tested; it is not proved
  against MRI.

## Ruby -> Lean -> Ruby round trip

`FrontendEmitterValidation.round_trip_arithmetic` uses the neutral
`import_examples/arithmetic.rb` fixture:

1. `ImportedExamples.Arithmetic` is the checked-in Lean result of the pure
   Ruby importer;
2. `lean_ruby transpile` emits it back to Ruby;
3. seeded vectors compare the original Ruby module with the emitted Ruby module;
4. the report binds the fixture digest, the emitted digest, and the
   `LeanRuby.RubyImport.imported_sound` theorem source digest.

The round-trip equality is observational on the finite vectors. The bound
theorem is about the importer's `compileProg core = reading` check; it is not a
proof that MRI executes the original Ruby as `RubySem` does.

## Failure classes

`FrontendEmitterValidation.classify_failure` distinguishes:

- `:unsupported_type` and `:unsupported_syntax` (fail-closed frontend rejection);
- `:acceptance_violation` (arity/unbound/not-lowered);
- `:type_violation` (runtime boundary guard);
- `:resource_limit` (stack/bit-size/input-size/timeout);
- `:unknown`.

Only `:accepted`/`:validated` are counted as successful translation validation.
`skipped`, `timeout`, `unknown`, and `unsupported` are never counted as success.
