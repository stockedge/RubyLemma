# Policy Expression backend targets

This document defines the supported policy-expression grammar and the value
correspondence used by the Ruby, Quint, SMT, and Lean backends. The canonical
Ruby parser/serializer lives in `lib/rails_formal/policy_expression.rb`; the
Lean semantics and typing judgment live in `Rails/PolicyExpression.lean` and
`Rails/PolicyExpressionTyping.lean`.

## Supported grammar

```
expr    ::= or
or      ::= and ("or" and)*
and     ::= unary ("and" unary)*
unary   ::= "not" "(" or ")" | comparison
comparison ::= term (("==" | "!=" | ">" | ">=" | "<" | "<=") term)?
term    ::= primary ("." ("contains" "(" or ")" | "size" "(" ")") )*
primary ::= string | integer | "true" | "false" | identifier
          | "Set" "(" (or ("," or)*)? ")"
          | "(" or ")"
```

`identifier` is `[A-Za-z_][A-Za-z0-9_]*`. Identifiers that are reserved in
Ruby, Quint, or SMT-LIB (`val`, `type`, `as`, `let`, `end`, `nil`, `_`, ...)
are rejected fail-closed so the default validator cannot claim an artifact that
the real target parser rejects. The parser is deliberately small and
fail-closed: unsupported methods, keywords, and tokens raise
`PolicyExpression::UnsupportedSyntax`.

## Value correspondence

| Policy value | Ruby | Quint | SMT-LIB | Lean |
|---|---|---|---|---|
| Boolean | `true` / `false` | `true` / `false` | `Bool` | `Value.bool` |
| Integer | `Integer` | `int` | `Int` | `Value.int` |
| String | `String` | `str` | `String` | `Value.str` |
| Integer set | `Set<Integer>` | `Set[int]` | outside the scalar fragment | `Value.intSet (List Int)` |
| String set | `Set<String>` | `Set[str]` | outside the scalar fragment | `Value.strSet (List String)` |
| Boolean set | `Set<Boolean>` | `Set[bool]` | outside the scalar fragment | `Value.boolSet (List Bool)` |
| Set literal | `Set.new([...])` | `Set(...)` | rejected | `Value.*Set` |

Strings use each target's own grammar: Quint escapes a quote as `\u{22}` and
control characters as `\u{...}`; SMT-LIB uses doubled quotes (`""`) and its
escape sequences. The local evaluators parse the same grammar, and the real
Quint/Z3 differentials are regression-tested with quotes, backslashes,
newlines, and Unicode.

Set membership (`contains`) and size (`size()`) are serialized to Quint and
validated there. The scalar SMT fragment intentionally rejects set literals,
membership, and size; a validation report for such an expression is
`incomplete`, not `translation_validated`.

Set equality (`s == t`, `s != t`) is evaluated by Ruby and Quint but is **not**
part of the Lean value semantics; `Rails.PolicyExpression.evalCompare` returns
`none` for set equality, and `Rails.PolicyExpression.typeOf` rejects set
equality as a type error.

## Backend evidence

`RailsFormal::PolicyExpressionBackends.validate(source, ...)` performs an
exhaustive finite-domain comparison by default:

- `ruby`: evaluates independently generated Ruby source;
- `json`: serializes and re-parses the AST, then evaluates it;
- `smt`: evaluates the emitted SMT-LIB fragment with a small local evaluator;
- `quint`: re-parses the emitted Quint text with the independent policy parser
  and evaluates it.

Optional real-tool differentials are enabled explicitly:

- `quint_executable:` runs `quint typecheck` and `quint test` on the emitted
  artifact and maps failing rows to witnesses. The repository vendors the CLI in
  `tools/quint/node_modules/.bin/quint` (`npm ci` in `tools/quint`). The real
  Quint version is recorded as `quint_execution.tool_version`.
- `z3_executable:` runs a real Z3 `check-sat` for each finite row, asserting
  the serialized expression (or its negation) under the row's assignments. A
  `unsat` verdict is a disagreement; an unavailable/erroring solver makes the
  report `incomplete` rather than validated. The real Z3 version is recorded as
  `smt_execution.tool_version`.

A caller can pass `ruby_source:`, `smt_source:`, or `quint_source:` to validate a
generated artifact other than the one produced from the AST. This is how the
regression tests reject mutated artifacts end to end.

## Trust base and boundaries

- Validation is exhaustive over the supplied finite domains, not a theorem over
  all values.
- Z3 is used only as a real SAT/UNSAT check on ground, finite rows. No universal
  equivalence query, proof object, or UNSAT certificate is retained. The trust
  base is the Z3 binary plus the canonical Ruby evaluator used to recheck each
  witness row.
- The Quint path uses the real Quint typechecker/evaluator when requested, but
  agreement is checked only on the supplied finite rows. The official Quint
  semantics is not formalized in Lean here.
- The Lean typing layer proves progress and preservation for all expression
  constructors, but it does not prove that the Ruby/Quint/SMT serializers
  implement `typeOf`; those remain finite-domain translation validations.
- For set values, Lean uses `List` as the representation. `contains`/`size` are
  order-insensitive in the intended semantics, but duplicate-free/extensional
  invariants for arbitrary set variables are not enforced by the IR.

## Commands

```sh
ruby -w test/policy_expression_backends_test.rb
ruby -w test/policy_expression_lean_semantics_test.rb
lake build
lake env lean test/verify_proofs.lean

# Real-tool differential (paths depend on the checkout):
QUINT_BIN="$PWD/tools/quint/node_modules/.bin/quint" \
  ruby -w test/policy_expression_backends_test.rb
Z3_BIN=/path/to/z3 ruby -w test/policy_expression_backends_test.rb
```
