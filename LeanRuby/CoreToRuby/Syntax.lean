import Std.Data.HashSet

/-!
# Expression language shared by Core and the Ruby AST

`Term Lit Prim` is the one first-order expression language (variables, `let`, constructors,
projection, `cases`, calls to named functions) that both models are written in. Only the pieces
that really differ between Lean and Ruby are parameters:

* `Lit`: the literal forms (Core distinguishes `Nat` from `Int`, Ruby has one `Integer`);
* `Prim`: the primitive operations (`Core.PrimOp` vs `RubyAST.RPrim`).

`Core.Expr` is `Term Lit PrimOp` and `RubyAST.RExpr` is `Term RLit RPrim`. `Term.map` re-labels the
literals and primitives and leaves every other node alone, and that is all `compileProg` does to a
program's structure. Evaluation of `Term` is written once, in `Semantics.lean`.
-/

namespace LeanRuby.CoreToRuby

inductive Ty where
  | nat
  | int
  | bool
  | string
  | unit
  | list (elem : Ty)
  | option (elem : Ty)
  | prod (fst snd : Ty)
  | adt (name : String)
  deriving Repr, BEq, DecidableEq, Inhabited

structure CaseArm (α : Type) where
  ctorName : String
  binders : List String
  body : α
  deriving Repr, BEq

inductive Term (Lit Prim : Type) where
  | lit (l : Lit)
  | var (name : String)
  | unreach
  | prim (op : Prim) (args : List (Term Lit Prim))
  | ctor (typeName ctorName : String) (args : List (Term Lit Prim))
  | proj (idx : Nat) (structExpr : Term Lit Prim)
  | letE (name : String) (rhs body : Term Lit Prim)
  | cases (discr : Term Lit Prim) (arms : List (CaseArm (Term Lit Prim)))
      (default? : Option (Term Lit Prim))
  | call (fn : String) (args : List (Term Lit Prim))
  deriving Repr, BEq

mutual
  def Term.map {Lit₁ Lit₂ Prim₁ Prim₂ : Type} (mapLit : Lit₁ → Lit₂) (mapPrim : Prim₁ → Prim₂) :
      Term Lit₁ Prim₁ → Term Lit₂ Prim₂
    | .lit l => .lit (mapLit l)
    | .var x => .var x
    | .unreach => .unreach
    | .prim op args => .prim (mapPrim op) (Term.mapList mapLit mapPrim args)
    | .ctor tn cn args => .ctor tn cn (Term.mapList mapLit mapPrim args)
    | .proj idx se => .proj idx (Term.map mapLit mapPrim se)
    | .letE x rhs body => .letE x (Term.map mapLit mapPrim rhs) (Term.map mapLit mapPrim body)
    | .cases discr arms default? =>
      .cases (Term.map mapLit mapPrim discr) (Term.mapArms mapLit mapPrim arms)
        (Term.mapOpt mapLit mapPrim default?)
    | .call fn args => .call fn (Term.mapList mapLit mapPrim args)

  def Term.mapList {Lit₁ Lit₂ Prim₁ Prim₂ : Type} (mapLit : Lit₁ → Lit₂) (mapPrim : Prim₁ → Prim₂) :
      List (Term Lit₁ Prim₁) → List (Term Lit₂ Prim₂)
    | [] => []
    | e :: es => Term.map mapLit mapPrim e :: Term.mapList mapLit mapPrim es

  def Term.mapArms {Lit₁ Lit₂ Prim₁ Prim₂ : Type} (mapLit : Lit₁ → Lit₂) (mapPrim : Prim₁ → Prim₂) :
      List (CaseArm (Term Lit₁ Prim₁)) → List (CaseArm (Term Lit₂ Prim₂))
    | [] => []
    | a :: rest =>
      ⟨a.ctorName, a.binders, Term.map mapLit mapPrim a.body⟩ :: Term.mapArms mapLit mapPrim rest

  def Term.mapOpt {Lit₁ Lit₂ Prim₁ Prim₂ : Type} (mapLit : Lit₁ → Lit₂) (mapPrim : Prim₁ → Prim₂) :
      Option (Term Lit₁ Prim₁) → Option (Term Lit₂ Prim₂)
    | none => none
    | some e => some (Term.map mapLit mapPrim e)
end

structure Param where
  name : String
  ty : Ty
  deriving Repr, BEq

structure Definition (Lit Prim : Type) where
  name : String
  params : List Param
  retTy : Ty
  body : Term Lit Prim
  deriving Repr, BEq

structure FieldInfo where
  name : String
  ty : Ty
  deriving Repr, BEq

structure CtorInfo where
  name : String
  fields : List FieldInfo
  deriving Repr, BEq

structure AdtInfo where
  name : String
  isStruct : Bool
  ctors : List CtorInfo
  deriving Repr, BEq

structure Program (Lit Prim : Type) where
  adts : List AdtInfo := []
  decls : List (Definition Lit Prim) := []
  deriving Repr, BEq

def Definition.map {Lit₁ Lit₂ Prim₁ Prim₂ : Type} (mapLit : Lit₁ → Lit₂) (mapPrim : Prim₁ → Prim₂)
    (d : Definition Lit₁ Prim₁) : Definition Lit₂ Prim₂ :=
  { name := d.name, params := d.params, retTy := d.retTy, body := d.body.map mapLit mapPrim }

def Program.map {Lit₁ Lit₂ Prim₁ Prim₂ : Type} (mapLit : Lit₁ → Lit₂) (mapPrim : Prim₁ → Prim₂)
    (prog : Program Lit₁ Prim₁) : Program Lit₂ Prim₂ :=
  { adts := prog.adts, decls := prog.decls.map (Definition.map mapLit mapPrim) }

def Program.findDecl? {Lit Prim : Type} (prog : Program Lit Prim) (name : String) :
    Option (Definition Lit Prim) :=
  prog.decls.find? (·.name == name)

def freshName (used : Std.HashSet String) (base : String) : String :=
  ((base :: (List.range (used.size + 1)).map fun k => s!"{base}_{k + 2}").find? (!used.contains ·)).getD base

end LeanRuby.CoreToRuby
