import LeanRuby.CoreToRuby.Proofs
import LeanRuby.RubyImport.Lift

/-!
# What is proved about `import-ruby`

`import-ruby` builds every expression twice (`Lift.lean`): once with Lean primitives (`core`) and
once with the Ruby operations the source performs (`ruby`), and checks `compileProg core = reading`
at import time. These theorems say what that check buys:

* `binary_tables_agree`, `unary_tables_agree`, `division_prims_agree`, `plan_build_compile`: the
  tables that choose primitives for Ruby operators are consistent, so for the operators the
  importer supports, compiling the Lean choice gives the Ruby choice. The import-time check can
  therefore only fail because of an elaboration bug, never because a table is wrong.
* `imported_sound`: if the check passed, whatever Lean evaluates the lifted program to, the Ruby
  reading evaluates to the Ruby embedding of it (the existing `compileProg_sound`).

Not proved: that `RubySem` is what MRI does for the original source. That is the trusted gap, and
`test/import_ruby_test.rb` checks it against real Ruby on random inputs.
-/

namespace LeanRuby.RubyImport

open LeanRuby.CoreToRuby

theorem binary_tables_agree (op : BinaryOp) (ty : Ty) :
    (leanBinary? op ty).map (PrimPlan.map compilePrimOp) = rubyBinary? op ty := by
  cases op <;> cases ty <;> rfl

theorem unary_tables_agree (op : UnaryOp) (x : Expr) :
    compileExpr (leanUnary op x) = rubyUnary op (compileExpr x) := by
  cases op <;> simp [leanUnary, rubyUnary, compileExpr, compilePrimOp, Term.map, Term.mapList]

theorem division_prims_agree (op : DivisionOp) : compilePrimOp op.leanPrim = op.rubyPrim := by
  cases op <;> rfl

theorem intParity_prims_agree (op : IntParityOp) (x : Expr) :
    compileExpr (leanIntParity op x) = rubyIntParity op (compileExpr x) := by
  cases op <;>
    simp [leanIntParity, rubyIntParity, compileExpr, compilePrimOp, compileLit,
      DivisionOp.leanPrim, DivisionOp.rubyPrim, Term.map, Term.mapList]

theorem string_pred_prims_agree (op : StringPredOp) : compilePrimOp op.leanPrim = op.rubyPrim := by
  cases op <;> rfl

theorem to_str_prims_agree (op : ToStrOp) : compilePrimOp op.leanPrim = op.rubyPrim := by
  cases op <;> rfl

theorem list_unary_prims_agree (op : ListUnaryOp) : compilePrimOp op.leanPrim = op.rubyPrim := by
  cases op <;> rfl

theorem plan_build_compile (plan : PrimPlan PrimOp) (lhs rhs : Expr) :
    compileExpr (plan.build (fun p args => .prim p args) (fun e => .prim .boolNot [e]) lhs rhs) =
      (plan.map compilePrimOp).build (fun p args => .prim p args) (fun e => .prim .boolNot [e])
        (compileExpr lhs) (compileExpr rhs) := by
  obtain ⟨prim, swap, negate⟩ := plan
  cases swap <;> cases negate <;>
    simp [PrimPlan.build, PrimPlan.map, compileExpr, compilePrimOp, Term.map, Term.mapList]

/-- If the import-time check `compileProg core == reading` passed, evaluating the lifted Core
program to `v` gives the Ruby reading's result `compileVal v`. -/
theorem imported_sound (core : Prog) (reading : RProgram) (validated : compileProg core = reading)
    (fuel : Nat) (fn : String) (args : List Expr) (v : Val)
    (hEval : evalCore core (fuel + 1) [] (.call fn args) = .ok v) :
    evalRuby reading (fuel + 1) [] (.send fn (compileExprList args)) = .ok (compileVal v) := by
  subst validated
  exact compileProg_sound core fuel fn args v hEval

/-- Safe navigation (`x&.m` and `x&.m { ... }`) compiles identically on Core and Ruby via
`Expr.cases` over `Option`: `compileExpr` commutes through the branch match. -/
theorem safeNav_cases_compile (scrut : Expr) (param : String) (someBody noneBody : Expr) :
    compileExpr (.cases scrut [⟨"Option.some", [param], someBody⟩] (some noneBody)) =
      .cases (compileExpr scrut) [⟨"Option.some", [param], compileExpr someBody⟩] (some (compileExpr noneBody)) := by
  rfl

end LeanRuby.RubyImport
