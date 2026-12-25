import LeanRuby.CoreToRuby.Proofs
import LeanRuby.RubyImport.LiftProofs

/-!
# Lean <-> Ruby round-trip boundary

The existing `compile_observational` theorem is one direction: Core evaluation
is simulated by the compiled Ruby AST. The #10 review requires the round trip to
be stated explicitly and not to reuse that one-direction theorem as if it were
the whole round trip.

This file adds:

* `readbackExpr`, a structural readback from the emitted Ruby AST to Core for
  the atomic subset where the Ruby representation is injective;
* `AtomicExpr`, the explicit subset predicate (ambiguously encoded literals and
  primitives, let/cases/call, are excluded);
* `readback_compile_expr`, the structural Lean -> Ruby -> Lean theorem for
  injective literals and primitives;
* `readback_compile_ctor` and `readback_compile_call`, which extend structural
  readback to constructors and named calls with atomic arguments;
* `readback_compile_unreach`, `readback_compile_proj`, and
  `readback_compile_let`, covering these nodes with atomic child expressions;
* `readback_compile_cases`, covering a case expression when its discriminator,
  arm bodies, and optional default are atomic;
* `ruby_lean_ruby_round_trip`, the Ruby -> Lean -> Ruby observational theorem
  conditioned on the importer's `compileProg core = reading` check;
* `lean_ruby_lean_round_trip`, a conjunction of the structural readback and the
  one-direction observational theorem for the same compiled target.

The trusted gaps remain explicit: `RubySem` is a hand-written model of MRI, the
importer validates its own reading, and the printer is not proved. The Ruby
validator binds the generated source digest, the theorem name, and the axiom
closure; it does not claim those gaps are closed.
-/

namespace LeanRuby.CoreToRuby

/-- Literals whose Ruby representation is injective. `Nat` and `Int` share
Ruby `Integer`; `unit` and erased proofs share `nil`. -/
def LitRoundTrip : Lit → Bool
  | .int _ => true
  | .bool _ => true
  | .string _ => true
  | .nat _ => false
  | .unit => false
  | .erased => false

/-- Primitives whose Ruby opcode maps back to exactly one Lean primitive. -/
def PrimRoundTrip : PrimOp → Bool
  | .natSub | .natDiv | .natMod | .natPow | .natShiftRight | .natShiftLeft => true
  | .intSub | .intNeg | .intEdiv | .intEmod | .intNatAbs | .intToNat => true
  | .boolNot | .boolAnd | .boolOr => true
  | .strAppend | .strLen | .strByteSize | .strStartsWith | .strEndsWith
  | .strContains | .strDeleteSuffix | .strBlank | .intToStr | .boolToStr => true
  | .listNil | .listCons | .listReverse | .listAppend | .listLen => true
  | .optNone | .optSome => true
  | .natAdd | .natMul | .natLe | .natLt | .natEq => false
  | .intOfNat | .intAdd | .intMul | .intLe | .intLt | .intEq => false
  | .boolEq | .strEq => false

def readbackLit : RLit → Option Lit
  | .int i => some (.int i)
  | .bool b => some (.bool b)
  | .str s => some (.string s)
  | .nil => none

def readbackPrim? : RPrim → Option PrimOp
  | .maxZeroSub => some .natSub
  | .natDiv => some .natDiv
  | .natMod => some .natMod
  | .natPow => some .natPow
  | .natShr => some .natShiftRight
  | .natShl => some .natShiftLeft
  | .sub => some .intSub
  | .neg => some .intNeg
  | .intEdiv => some .intEdiv
  | .intEmod => some .intEmod
  | .intAbs => some .intNatAbs
  | .maxZero => some .intToNat
  | .boolNot => some .boolNot
  | .boolAnd => some .boolAnd
  | .boolOr => some .boolOr
  | .strAppend => some .strAppend
  | .strLen => some .strLen
  | .strByteSize => some .strByteSize
  | .strStartsWith => some .strStartsWith
  | .strEndsWith => some .strEndsWith
  | .strContains => some .strContains
  | .strDeleteSuffix => some .strDeleteSuffix
  | .strBlank => some .strBlank
  | .intToStr => some .intToStr
  | .boolToStr => some .boolToStr
  | .arrayEmpty => some .listNil
  | .arrayCons => some .listCons
  | .arrayReverse => some .listReverse
  | .arrayConcat => some .listAppend
  | .arrayLen => some .listLen
  | .optNone => some .optNone
  | .optSome => some .optSome
  | _ => none

/-- The atomic leaf subset: variables and injective literals. -/
def AtomicLeaf : Expr → Bool
  | .lit l => LitRoundTrip l
  | .var _ => true
  | _ => false

/-- The atomic subset: variables, injective literals, and injective primitives
whose arguments are atomic leaves. -/
def AtomicExpr : Expr → Bool
  | .lit l => LitRoundTrip l
  | .var _ => true
  | .prim op args => PrimRoundTrip op && args.all AtomicLeaf
  | _ => false

def readbackAtomic : RExpr → Option Expr
  | .lit l => (readbackLit l).map .lit
  | .var name => some (.var name)
  | _ => none

def readbackAtomicArm (arm : CaseArm RExpr) : Option (CaseArm Expr) := do
  let body ← readbackAtomic arm.body
  pure { ctorName := arm.ctorName, binders := arm.binders, body := body }

def readbackExpr : RExpr → Option Expr
  | .lit l => (readbackLit l).map .lit
  | .var name => some (.var name)
  | .unreach => some .unreach
  | .prim op args => do
    let op' ← readbackPrim? op
    let args' ← args.mapM readbackAtomic
    pure (.prim op' args')
  | .proj idx structExpr => (readbackAtomic structExpr).map (.proj idx)
  | .letE name rhs body => do
    let rhs' ← readbackAtomic rhs
    let body' ← readbackAtomic body
    pure (.letE name rhs' body')
  | .cases discr arms default? => do
    let discr' ← readbackAtomic discr
    let arms' ← arms.mapM readbackAtomicArm
    let default' ← default?.mapM readbackAtomic
    pure (.cases discr' arms' default')
  | .ctor typeName ctorName args => do
    let args' ← args.mapM readbackAtomic
    pure (.ctor typeName ctorName args')
  | .call fn args => do
    let args' ← args.mapM readbackAtomic
    pure (.call fn args')

theorem readbackLit_compile (l : Lit) (h : LitRoundTrip l = true) :
    readbackLit (compileLit l) = some l := by
  cases l <;> simp [LitRoundTrip, readbackLit, compileLit] at h ⊢

theorem readbackPrim_compile (op : PrimOp) (h : PrimRoundTrip op = true) :
    readbackPrim? (compilePrimOp op) = some op := by
  cases op <;> simp [PrimRoundTrip, readbackPrim?, compilePrimOp] at h ⊢

theorem readbackAtomic_compile (e : Expr) (h : AtomicLeaf e = true) :
    readbackAtomic (compileExpr e) = some e := by
  cases e with
  | lit l => cases l <;> simp [AtomicLeaf, LitRoundTrip, readbackAtomic, readbackLit, compileExpr, compileLit, Term.map] at h ⊢
  | var name => rfl
  | unreach => simp [AtomicLeaf] at h
  | prim op args => simp [AtomicLeaf] at h
  | ctor tn cn args => simp [AtomicLeaf] at h
  | proj idx e => simp [AtomicLeaf] at h
  | letE name rhs body => simp [AtomicLeaf] at h
  | cases discr arms default? => simp [AtomicLeaf] at h
  | call fn args => simp [AtomicLeaf] at h

theorem readbackAtomicList_compile (xs : List Expr) (h : xs.all AtomicLeaf = true) :
    (compileExprList xs).mapM readbackAtomic = some xs := by
  induction xs with
  | nil => simp [compileExprList, Term.mapList]
  | cons x xs ih =>
    have h' : AtomicLeaf x = true ∧ xs.all AtomicLeaf = true := by
      simpa [List.all_cons] using (Bool.and_eq_true_iff.mp h)
    simp [compileExprList, Term.mapList, readbackAtomic_compile x h'.1, ih h'.2]

theorem readbackAtomicArms_compile (arms : List (CaseArm Expr))
    (h : arms.all (fun arm => AtomicLeaf arm.body) = true) :
    (compileArms arms).mapM readbackAtomicArm = some arms := by
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
    have h' : AtomicLeaf arm.body = true ∧
        rest.all (fun item => AtomicLeaf item.body) = true := by
      simpa [List.all_cons] using (Bool.and_eq_true_iff.mp h)
    simp [compileArms, Term.mapArms, readbackAtomicArm,
      readbackAtomic_compile arm.body h'.1, ih h'.2]

theorem readback_compile_ctor (typeName ctorName : String) (args : List Expr)
    (h : args.all AtomicLeaf = true) :
    readbackExpr (compileExpr (.ctor typeName ctorName args)) =
      some (.ctor typeName ctorName args) := by
  simp [readbackExpr, compileExpr, Term.map, readbackAtomicList_compile args h]

theorem readback_compile_call (fn : String) (args : List Expr)
    (h : args.all AtomicLeaf = true) :
    readbackExpr (compileExpr (.call fn args)) = some (.call fn args) := by
  simp [readbackExpr, compileExpr, Term.map, readbackAtomicList_compile args h]

theorem readback_compile_unreach :
    readbackExpr (compileExpr .unreach) = some .unreach := rfl

theorem readback_compile_proj (idx : Nat) (structExpr : Expr)
    (h : AtomicLeaf structExpr = true) :
    readbackExpr (compileExpr (.proj idx structExpr)) = some (.proj idx structExpr) := by
  simp [readbackExpr, compileExpr, Term.map, readbackAtomic_compile structExpr h]

theorem readback_compile_let (name : String) (rhs body : Expr)
    (hrhs : AtomicLeaf rhs = true) (hbody : AtomicLeaf body = true) :
    readbackExpr (compileExpr (.letE name rhs body)) = some (.letE name rhs body) := by
  simp [readbackExpr, compileExpr, Term.map,
    readbackAtomic_compile rhs hrhs, readbackAtomic_compile body hbody]

theorem readback_compile_cases (discr : Expr) (arms : List (CaseArm Expr))
    (default? : Option Expr)
    (hdiscr : AtomicLeaf discr = true)
    (harms : arms.all (fun arm => AtomicLeaf arm.body) = true)
    (hdefault : default?.all AtomicLeaf = true) :
    readbackExpr (compileExpr (.cases discr arms default?)) =
      some (.cases discr arms default?) := by
  simp only [compileExpr, Term.map, readbackExpr,
    readbackAtomic_compile discr hdiscr, readbackAtomicArms_compile arms harms]
  cases default? with
  | none => rfl
  | some expr =>
    have hdefault' : AtomicLeaf expr = true := by simpa using hdefault
    simp [Term.mapOpt, readbackAtomic_compile expr hdefault']

theorem readback_compile_expr (e : Expr) (h : AtomicExpr e = true) :
    readbackExpr (compileExpr e) = some e := by
  cases e with
  | lit l => cases l <;> simp [AtomicExpr, LitRoundTrip, readbackExpr, readbackLit, compileExpr, compileLit, Term.map] at h ⊢
  | var name => rfl
  | prim op args =>
    have h' : PrimRoundTrip op = true ∧ args.all AtomicLeaf = true := by
      simpa [AtomicExpr] using (Bool.and_eq_true_iff.mp h)
    simp [compileExpr, Term.map, readbackExpr, readbackPrim_compile op h'.1]
    change ((compileExprList args).mapM readbackAtomic).bind
      (fun args' => some (Term.prim op args')) = some (Term.prim op args)
    rw [readbackAtomicList_compile args h'.2]
    simp
  | unreach => simp [AtomicExpr] at h
  | ctor tn cn args => simp [AtomicExpr] at h
  | proj idx e => simp [AtomicExpr] at h
  | letE name rhs body => simp [AtomicExpr] at h
  | cases discr arms default? => simp [AtomicExpr] at h
  | call fn args => simp [AtomicExpr] at h

/-- Lean -> Ruby -> Lean structural round trip for the explicit subset. -/
theorem lean_ruby_lean_readback (expr : Expr) (h : AtomicExpr expr = true) :
    readbackExpr (compileExpr expr) = some expr :=
  readback_compile_expr expr h

/-- Ruby -> Lean -> Ruby observational theorem. The premise is exactly the
importer's `compileProg core = reading` validation; the conclusion is evaluation
agreement for the reading, not for the original MRI source (that is the trusted
gap checked by PBT). -/
theorem ruby_lean_ruby_round_trip
    (core : Prog) (reading : RProgram) (validated : compileProg core = reading)
    (fuel : Nat) (fn : String) (args : List Expr) (v : Val)
    (hEval : evalCore core (fuel + 1) [] (.call fn args) = .ok v) :
    Observe (evalRuby reading (fuel + 1) [] (.send fn (compileExprList args))) = some (compileVal v) := by
  simp [Observe, LeanRuby.RubyImport.imported_sound core reading validated fuel fn args v hEval]

/-- Composed statement for the same compiled target: structural readback holds
for the explicit subset, and the emitted Ruby evaluation observes the compiled
canonical value. The two conjuncts are proved separately; neither replaces the
other. -/
theorem lean_ruby_lean_round_trip
    (prog : Prog) (expr : Expr) (h : AtomicExpr expr = true)
    (fuel : Nat) (env : Env) (v : Val)
    (hEval : evalCore prog fuel env expr = .ok v) :
    readbackExpr (compileExpr expr) = some expr ∧
      Observe (evalRuby (compileProg prog) fuel (compileEnv env) (compileExpr expr)) = some (compileVal v) :=
  ⟨readback_compile_expr expr h, observe_compile_success prog fuel env expr v hEval⟩

end LeanRuby.CoreToRuby
