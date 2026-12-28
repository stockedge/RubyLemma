import LeanRuby.Effect.IR
import LeanRuby.RubyImport.Elaborate
import LeanRuby.RubyImport.LeanPrinter
import LeanRuby.RubyImport.ParsePrism
import LeanRuby.RubyImport.Rbs

/-!
# Level 2 effectful Ruby → `LeanRuby.Effect.Program` importer

Extends Level 2 from a straight-line `db_read`/`http_get` sequence to a fail-closed
structured effect language supporting:

* all `LeanRuby::Effects` requests (`db_read`, `db_execute`, `begin_transaction`,
  `commit_transaction`, `rollback_transaction`, `http_get`, `read_clock`, `enqueue_job`)
* structured `LeanRuby::Effects.transaction { ... }` blocks (tracking transaction scope
  so commits on normal/early-return paths and rollbacks on `raise` stay balanced)
* `raise(msg)` and local variable bindings (`=`)
* `if` / `elsif` / `unless` / guard clauses (`return ... if ...`, `raise ... if ...`)
* typed pure expressions (`Integer`, `bool`, `String`, `String?`, `void`)
* pure module helper calls lowered through Level 1 `Elaborate.liftProgram` and invoked
  via `LeanRuby.Effect.Program.coreCall` (backed by `coreCall_preserves_evaluation`).

Unsupported Ruby constructs (loops, instance variables, arbitrary external calls,
nested transactions, mismatched RBS types) are rejected with `file:line:column`.
-/

namespace LeanRuby.RubyImport

open Lean
open LeanRuby.CoreToRuby

private inductive L2Ty where
  | int
  | bool
  | string
  | optString
  | unit
  deriving Repr, BEq, DecidableEq

private def L2Ty.ofRbType? (isReturn : Bool) : RbType → Option L2Ty
  | .integer => some .int
  | .bool => some .bool
  | .string => some .string
  | .option .string => some .optString
  | .void => if isReturn then some .unit else none
  | _ => none

private def L2Ty.rbsName : L2Ty → String
  | .int => "Integer"
  | .bool => "bool"
  | .string => "String"
  | .optString => "String?"
  | .unit => "void"

private def L2Ty.toLeanType : L2Ty → String
  | .int => "Int"
  | .bool => "Bool"
  | .string => "String"
  | .optString => "Option String"
  | .unit => "Unit"

private def L2Ty.toCoreArgExpr (leanExpr : String) : L2Ty → String
  | .int => s!"LeanRuby.CoreToRuby.Term.lit (LeanRuby.CoreToRuby.Lit.int ({leanExpr}))"
  | .bool => s!"LeanRuby.CoreToRuby.Term.lit (LeanRuby.CoreToRuby.Lit.bool ({leanExpr}))"
  | .string => s!"LeanRuby.CoreToRuby.Term.lit (LeanRuby.CoreToRuby.Lit.string ({leanExpr}))"
  | .optString =>
      s!"(match ({leanExpr}) with | none => LeanRuby.CoreToRuby.Term.prim LeanRuby.CoreToRuby.PrimOp.optNone [] | some __optStr => LeanRuby.CoreToRuby.Term.prim LeanRuby.CoreToRuby.PrimOp.optSome [LeanRuby.CoreToRuby.Term.lit (LeanRuby.CoreToRuby.Lit.string __optStr)])"
  | .unit => "LeanRuby.CoreToRuby.Term.lit LeanRuby.CoreToRuby.Lit.unit"

private def L2Ty.decodeCoreValExpr (valIdent : String) : L2Ty → String
  | .int =>
      s!"(match {valIdent} with | LeanRuby.CoreToRuby.Val.int __v => some __v | _ => none)"
  | .bool =>
      s!"(match {valIdent} with | LeanRuby.CoreToRuby.Val.bool __v => some __v | _ => none)"
  | .string =>
      s!"(match {valIdent} with | LeanRuby.CoreToRuby.Val.string __v => some __v | _ => none)"
  | .optString =>
      s!"(match {valIdent} with | LeanRuby.CoreToRuby.Val.option none => some (none : Option String) | LeanRuby.CoreToRuby.Val.option (some (LeanRuby.CoreToRuby.Val.string __v)) => some (some __v) | _ => none)"
  | .unit =>
      s!"(match {valIdent} with | LeanRuby.CoreToRuby.Val.unit => some () | _ => none)"

/-! ## Pure Core AST serializer for `Program.coreCall` -/

private def printCoreTy : Ty → String
  | .nat => "LeanRuby.CoreToRuby.Ty.nat"
  | .int => "LeanRuby.CoreToRuby.Ty.int"
  | .bool => "LeanRuby.CoreToRuby.Ty.bool"
  | .string => "LeanRuby.CoreToRuby.Ty.string"
  | .unit => "LeanRuby.CoreToRuby.Ty.unit"
  | .list elem => s!"(LeanRuby.CoreToRuby.Ty.list {printCoreTy elem})"
  | .option elem => s!"(LeanRuby.CoreToRuby.Ty.option {printCoreTy elem})"
  | .prod fst snd => s!"(LeanRuby.CoreToRuby.Ty.prod {printCoreTy fst} {printCoreTy snd})"
  | .adt name => s!"(LeanRuby.CoreToRuby.Ty.adt {name.quote})"

private def printCoreLit : Lit → String
  | .nat n => s!"(LeanRuby.CoreToRuby.Lit.nat {n})"
  | .int i =>
      let inner := if i ≥ 0 then toString i else s!"({i})"
      s!"(LeanRuby.CoreToRuby.Lit.int {inner})"
  | .bool b => s!"(LeanRuby.CoreToRuby.Lit.bool {b})"
  | .string s => s!"(LeanRuby.CoreToRuby.Lit.string {s.quote})"
  | .unit => "LeanRuby.CoreToRuby.Lit.unit"
  | .erased => "LeanRuby.CoreToRuby.Lit.erased"

private def printCorePrimOp (op : PrimOp) : String :=
  "LeanRuby.CoreToRuby.PrimOp." ++ match op with
  | .natAdd => "natAdd" | .natSub => "natSub" | .natMul => "natMul" | .natDiv => "natDiv"
  | .natMod => "natMod" | .natPow => "natPow" | .natShiftRight => "natShiftRight"
  | .natShiftLeft => "natShiftLeft" | .natLe => "natLe" | .natLt => "natLt" | .natEq => "natEq"
  | .intOfNat => "intOfNat" | .intNeg => "intNeg" | .intAdd => "intAdd" | .intSub => "intSub"
  | .intMul => "intMul" | .intEdiv => "intEdiv" | .intEmod => "intEmod"
  | .intNatAbs => "intNatAbs" | .intToNat => "intToNat"
  | .intLe => "intLe" | .intLt => "intLt" | .intEq => "intEq"
  | .boolNot => "boolNot" | .boolAnd => "boolAnd" | .boolOr => "boolOr" | .boolEq => "boolEq"
  | .strAppend => "strAppend" | .strEq => "strEq" | .strLen => "strLen"
  | .strByteSize => "strByteSize" | .strStartsWith => "strStartsWith"
  | .strEndsWith => "strEndsWith" | .strContains => "strContains"
  | .strDeleteSuffix => "strDeleteSuffix" | .strBlank => "strBlank"
  | .intToStr => "intToStr" | .boolToStr => "boolToStr"
  | .listNil => "listNil" | .listCons => "listCons" | .listReverse => "listReverse"
  | .listAppend => "listAppend" | .listLen => "listLen"
  | .optNone => "optNone" | .optSome => "optSome"

private def printList (items : List String) : String :=
  "[" ++ ", ".intercalate items ++ "]"

private def printCoreExprFuel (fuel : Nat) (e : CoreToRuby.Expr) : String :=
  match fuel with
  | 0 => "LeanRuby.CoreToRuby.Term.unreach"
  | fuel' + 1 =>
    match e with
    | .lit l => s!"(LeanRuby.CoreToRuby.Term.lit {printCoreLit l})"
    | .var x => s!"(LeanRuby.CoreToRuby.Term.var {x.quote})"
    | .unreach => "LeanRuby.CoreToRuby.Term.unreach"
    | .prim op args =>
        s!"(LeanRuby.CoreToRuby.Term.prim {printCorePrimOp op} {printList (args.map (printCoreExprFuel fuel'))})"
    | .ctor tn cn args =>
        s!"(LeanRuby.CoreToRuby.Term.ctor {tn.quote} {cn.quote} {printList (args.map (printCoreExprFuel fuel'))})"
    | .proj idx se =>
        s!"(LeanRuby.CoreToRuby.Term.proj {idx} {printCoreExprFuel fuel' se})"
    | .letE name rhs body =>
        s!"(LeanRuby.CoreToRuby.Term.letE {name.quote} {printCoreExprFuel fuel' rhs} {printCoreExprFuel fuel' body})"
    | .cases discr arms default? =>
        let armsStr := printList (arms.map fun arm =>
          s!"\{ ctorName := {arm.ctorName.quote}, binders := {printList (arm.binders.map String.quote)}, body := {printCoreExprFuel fuel' arm.body} }")
        let defStr := match default? with
          | none => "none"
          | some d => s!"(some {printCoreExprFuel fuel' d})"
        s!"(LeanRuby.CoreToRuby.Term.cases {printCoreExprFuel fuel' discr} {armsStr} {defStr})"
    | .call fn args =>
        s!"(LeanRuby.CoreToRuby.Term.call {fn.quote} {printList (args.map (printCoreExprFuel fuel'))})"

private def printCoreExpr (e : CoreToRuby.Expr) : String :=
  printCoreExprFuel 4096 e

private def printCoreProg (prog : Prog) : String :=
  let printField (f : FieldInfo) : String :=
    s!"\{ name := {f.name.quote}, ty := {printCoreTy f.ty} }"
  let printCtor (c : CtorInfo) : String :=
    s!"\{ name := {c.name.quote}, fields := {printList (c.fields.map printField)} }"
  let printAdt (a : AdtInfo) : String :=
    s!"\{ name := {a.name.quote}, isStruct := {a.isStruct}, ctors := {printList (a.ctors.map printCtor)} }"
  let printParam (p : Param) : String :=
    s!"\{ name := {p.name.quote}, ty := {printCoreTy p.ty} }"
  let printDecl (d : Decl) : String :=
    s!"\{ name := {d.name.quote}, params := {printList (d.params.map printParam)}, retTy := {printCoreTy d.retTy}, body := {printCoreExpr d.body} }"
  s!"\{ adts := {printList (prog.adts.map printAdt)}, decls := {printList (prog.decls.map printDecl)} }"

/-! ## Level 2 AST & effect partitioning -/

private structure L2Pure where
  ty : L2Ty
  leanCode : String
  freeVars : List String
  isAtom : Bool := false

private def L2Pure.atom (p : L2Pure) : String :=
  if p.isAtom then p.leanCode else s!"({p.leanCode})"

private inductive L2Term where
  | pure (code : String) (freeVars : List String)
  | raise (msgCode : String) (freeVars : List String)
  | perform (requestExpr : String) (reqFreeVars : List String)
      (binder : String) (cont : L2Term)
  | coreCall (progRef : String) (fuel : Nat) (fnName : String)
      (argExprs : List String) (argFreeVars : List String)
      (retTy : L2Ty) (binder : String) (cont : L2Term)
  | letBind (binder : String) (rhsCode : String) (rhsFreeVars : List String) (cont : L2Term)
  | ite (condCode : String) (condFreeVars : List String) (thenTerm elseTerm : L2Term)

private def L2Term.freeVars : L2Term → List String
  | .pure _ vars => vars
  | .raise _ vars => vars
  | .perform _ vars binder cont =>
      vars ++ (cont.freeVars.filter (· != binder))
  | .coreCall _ _ _ _ vars _ binder cont =>
      vars ++ (cont.freeVars.filter (· != binder))
  | .letBind binder _ rhsVars cont =>
      rhsVars ++ (cont.freeVars.filter (· != binder))
  | .ite _ condVars thenTerm elseTerm =>
      condVars ++ thenTerm.freeVars ++ elseTerm.freeVars

private def L2Term.isExactPureVar (binder : String) : L2Term → Bool
  | .pure code _ => code == binder
  | _ => false

private def l2Indent (level : Nat) : String :=
  "".pushn ' ' (2 * level)

private def renderL2Term (level : Nat) : L2Term → String
  | .pure code _ => s!"LeanRuby.Effect.Program.pure {code}"
  | .raise msgCode _ => s!"LeanRuby.Effect.Program.raise {msgCode}"
  | .perform reqExpr _ binder cont =>
      if cont.isExactPureVar binder then
        s!"LeanRuby.Effect.Program.perform ({reqExpr}) LeanRuby.Effect.Program.pure"
      else if !cont.freeVars.contains binder then
        s!"LeanRuby.Effect.Program.perform ({reqExpr}) (fun _ =>\n{l2Indent (level + 1)}{renderL2Term (level + 1) cont})"
      else
        s!"LeanRuby.Effect.Program.perform ({reqExpr}) (fun {binder} =>\n{l2Indent (level + 1)}{renderL2Term (level + 1) cont})"
  | .coreCall progRef fuel fnName argExprs _ retTy binder cont =>
      let argList := "[" ++ ", ".intercalate argExprs ++ "]"
      let contText := renderL2Term (level + 2) cont
      let someArm :=
        if cont.freeVars.contains binder then
          s!"| some {binder} =>\n{l2Indent (level + 2)}{contText}"
        else
          s!"| some _ =>\n{l2Indent (level + 2)}{contText}"
      s!"LeanRuby.Effect.Program.coreCall {progRef} {fuel} {fnName.quote} {argList} (fun __coreVal =>\n{l2Indent (level + 1)}match {retTy.decodeCoreValExpr "__coreVal"} with\n{l2Indent (level + 1)}{someArm}\n{l2Indent (level + 1)}| none => LeanRuby.Effect.Program.raise \"coreCall return type mismatch\")"
  | .letBind binder rhsCode _ cont =>
      if !cont.freeVars.contains binder then
        renderL2Term level cont
      else
        s!"let {binder} := {rhsCode}\n{l2Indent level}{renderL2Term level cont}"
  | .ite condCode _ thenTerm elseTerm =>
      s!"(if {condCode} then\n{l2Indent (level + 1)}{renderL2Term (level + 1) thenTerm}\n{l2Indent level}else\n{l2Indent (level + 1)}{renderL2Term (level + 1) elseTerm})"

/-! ## Detecting effectful methods & referenced pure helpers -/

mutual
  private def exprCallsNamesFuel (fuel : Nat) (e : RbExpr) : List String :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
      match e with
      | .call _ none name args => name :: args.flatMap (exprCallsNamesFuel fuel')
      | .call _ (some (.constRef _ "self")) name args => name :: args.flatMap (exprCallsNamesFuel fuel')
      | .call _ (some recv) _ args => exprCallsNamesFuel fuel' recv ++ args.flatMap (exprCallsNamesFuel fuel')
      | .and _ a b | .or _ a b | .range _ a b _ => exprCallsNamesFuel fuel' a ++ exprCallsNamesFuel fuel' b
      | .ifE _ c t e => exprCallsNamesFuel fuel' c ++ t.flatMap (stmtCallsNamesFuel fuel') ++ (e.getD []).flatMap (stmtCallsNamesFuel fuel')
      | .array _ xs => xs.flatMap (exprCallsNamesFuel fuel')
      | .hash _ pairs => pairs.flatMap (fun (_, v) => exprCallsNamesFuel fuel' v)
      | .safeCall _ recv _ args => exprCallsNamesFuel fuel' recv ++ args.flatMap (exprCallsNamesFuel fuel')
      | .blockCall _ recv _ args _ body | .safeBlockCall _ recv _ args _ body
      | .unitBlockCall _ recv _ args body =>
          exprCallsNamesFuel fuel' recv ++ args.flatMap (exprCallsNamesFuel fuel') ++ body.flatMap (stmtCallsNamesFuel fuel')
      | .indexedBlockCall _ recv _ args _ _ body =>
          exprCallsNamesFuel fuel' recv ++ args.flatMap (exprCallsNamesFuel fuel') ++ body.flatMap (stmtCallsNamesFuel fuel')
      | .caseWhen _ subj clauses e =>
          exprCallsNamesFuel fuel' subj ++ clauses.flatMap (fun (vs, b) => vs.flatMap (exprCallsNamesFuel fuel') ++ b.flatMap (stmtCallsNamesFuel fuel')) ++
            (e.getD []).flatMap (stmtCallsNamesFuel fuel')
      | _ => []

  private def stmtCallsNamesFuel (fuel : Nat) (s : RbStmt) : List String :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
      match s with
      | .assign _ _ v | .expr _ v | .ret _ v => exprCallsNamesFuel fuel' v
      | .next _ => []
end

mutual
  private def exprCallsNamedReceiverFuel (fuel : Nat) (moduleName : String) (e : RbExpr) : List String :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
      match e with
      | .call _ (some (.constRef _ recvName)) name args =>
          (if recvName == moduleName || recvName == "self" then [name] else []) ++ args.flatMap (exprCallsNamedReceiverFuel fuel' moduleName)
      | .call _ none name args => name :: args.flatMap (exprCallsNamedReceiverFuel fuel' moduleName)
      | .call _ (some recv) _ args => exprCallsNamedReceiverFuel fuel' moduleName recv ++ args.flatMap (exprCallsNamedReceiverFuel fuel' moduleName)
      | .and _ a b | .or _ a b | .range _ a b _ =>
          exprCallsNamedReceiverFuel fuel' moduleName a ++ exprCallsNamedReceiverFuel fuel' moduleName b
      | .ifE _ c t e =>
          exprCallsNamedReceiverFuel fuel' moduleName c ++
            t.flatMap (stmtCallsNamedReceiverFuel fuel' moduleName) ++
            (e.getD []).flatMap (stmtCallsNamedReceiverFuel fuel' moduleName)
      | .array _ xs => xs.flatMap (exprCallsNamedReceiverFuel fuel' moduleName)
      | .hash _ pairs => pairs.flatMap (fun (_, v) => exprCallsNamedReceiverFuel fuel' moduleName v)
      | .safeCall _ recv _ args =>
          exprCallsNamedReceiverFuel fuel' moduleName recv ++ args.flatMap (exprCallsNamedReceiverFuel fuel' moduleName)
      | .blockCall _ recv _ args _ body | .safeBlockCall _ recv _ args _ body
      | .unitBlockCall _ recv _ args body =>
          exprCallsNamedReceiverFuel fuel' moduleName recv ++ args.flatMap (exprCallsNamedReceiverFuel fuel' moduleName) ++
            body.flatMap (stmtCallsNamedReceiverFuel fuel' moduleName)
      | .indexedBlockCall _ recv _ args _ _ body =>
          exprCallsNamedReceiverFuel fuel' moduleName recv ++ args.flatMap (exprCallsNamedReceiverFuel fuel' moduleName) ++
            body.flatMap (stmtCallsNamedReceiverFuel fuel' moduleName)
      | .caseWhen _ subj clauses e =>
          exprCallsNamedReceiverFuel fuel' moduleName subj ++
            clauses.flatMap (fun (vs, b) => vs.flatMap (exprCallsNamedReceiverFuel fuel' moduleName) ++ b.flatMap (stmtCallsNamedReceiverFuel fuel' moduleName)) ++
            (e.getD []).flatMap (stmtCallsNamedReceiverFuel fuel' moduleName)
      | _ => []

  private def stmtCallsNamedReceiverFuel (fuel : Nat) (moduleName : String) (s : RbStmt) : List String :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
      match s with
      | .assign _ _ v | .expr _ v | .ret _ v => exprCallsNamedReceiverFuel fuel' moduleName v
      | .next _ => []
end

private def exprCallsNamedReceiver (moduleName : String) (e : RbExpr) : List String :=
  exprCallsNamedReceiverFuel 4096 moduleName e

mutual
  private def exprHasDirectEffectFuel (fuel : Nat) (e : RbExpr) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match e with
      | .call _ (some (.constRef _ "LeanRuby::Effects")) _ _ => true
      | .unitBlockCall _ (.constRef _ "LeanRuby::Effects") _ _ _ => true
      | .call _ none "raise" _ => true
      | .call _ (some (.constRef _ "Kernel")) "raise" _ => true
      | .call _ (some recv) _ args => exprHasDirectEffectFuel fuel' recv || args.any (exprHasDirectEffectFuel fuel')
      | .call _ none _ args => args.any (exprHasDirectEffectFuel fuel')
      | .and _ a b | .or _ a b | .range _ a b _ => exprHasDirectEffectFuel fuel' a || exprHasDirectEffectFuel fuel' b
      | .ifE _ c t e =>
          exprHasDirectEffectFuel fuel' c || t.any (stmtHasDirectEffectFuel fuel') || (e.getD []).any (stmtHasDirectEffectFuel fuel')
      | .array _ xs => xs.any (exprHasDirectEffectFuel fuel')
      | .hash _ pairs => pairs.any (fun (_, v) => exprHasDirectEffectFuel fuel' v)
      | .safeCall _ recv _ args => exprHasDirectEffectFuel fuel' recv || args.any (exprHasDirectEffectFuel fuel')
      | .blockCall _ recv _ args _ body | .safeBlockCall _ recv _ args _ body
      | .unitBlockCall _ recv _ args body =>
          exprHasDirectEffectFuel fuel' recv || args.any (exprHasDirectEffectFuel fuel') || body.any (stmtHasDirectEffectFuel fuel')
      | .indexedBlockCall _ recv _ args _ _ body =>
          exprHasDirectEffectFuel fuel' recv || args.any (exprHasDirectEffectFuel fuel') || body.any (stmtHasDirectEffectFuel fuel')
      | .caseWhen _ subj clauses e =>
          exprHasDirectEffectFuel fuel' subj ||
            clauses.any (fun (vs, b) => vs.any (exprHasDirectEffectFuel fuel') || b.any (stmtHasDirectEffectFuel fuel')) ||
            (e.getD []).any (stmtHasDirectEffectFuel fuel')
      | _ => false

  private def stmtHasDirectEffectFuel (fuel : Nat) (s : RbStmt) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match s with
      | .assign _ _ v | .expr _ v | .ret _ v => exprHasDirectEffectFuel fuel' v
      | .next _ => false
end

private def exprHasDirectEffect (e : RbExpr) : Bool :=
  exprHasDirectEffectFuel 4096 e

/-! ## Level 2 elaborator -/

private structure PureHelperSig where
  name : String
  coreName : String
  paramTypes : List L2Ty
  returnType : L2Ty

private structure L2Ctx where
  sourcePath : String
  moduleName : String
  isReservedWord : String → Bool
  pureHelpers : List PureHelperSig
  pureProgRef : String := "_pureCoreProg"

private structure L2State where
  nextTemp : Nat := 0

private abbrev L2M := ReaderT L2Ctx (StateT L2State (Except String))

private def freshTemp (prefixStr : String) : L2M String := do
  let st ← get
  set { st with nextTemp := st.nextTemp + 1 }
  pure s!"{prefixStr}_{st.nextTemp}"

private def leanNameAt (pos : SourcePos) (raw : String) : L2M String := do
  let ctx ← read
  (leanIdent ctx.isReservedWord raw).mapError (s!"{pos.render ctx.sourcePath}: {·}")

private def elabPureFuel (fuel : Nat) (locals : List (String × (String × L2Ty)))
    (hint? : Option L2Ty) (expr : RbExpr) : L2M L2Pure := do
  let ctx ← read
  let loc := expr.pos.render ctx.sourcePath
  match fuel with
  | 0 => throw s!"{loc}: Level 2 pure expression nesting depth limit exceeded"
  | fuel' + 1 =>
    match expr with
    | .int _ n =>
        let code := if n ≥ 0 then toString n else s!"({n})"
        pure { ty := .int, leanCode := code, freeVars := [], isAtom := n ≥ 0 }
    | .bool _ b =>
        pure { ty := .bool, leanCode := toString b, freeVars := [], isAtom := true }
    | .str _ s =>
        pure { ty := .string, leanCode := s.quote, freeVars := [], isAtom := true }
    | .nil _ =>
        match hint? with
        | some .optString =>
            pure { ty := .optString, leanCode := "(none : Option String)", freeVars := [], isAtom := false }
        | some .unit =>
            pure { ty := .unit, leanCode := "()", freeVars := [], isAtom := true }
        | _ => throw s!"{loc}: `nil` requires a `String?` or `void` context in Level 2"
    | .var _ name =>
        match locals.lookup name with
        | some (leanVar, ty) =>
            pure { ty, leanCode := leanVar, freeVars := [leanVar], isAtom := true }
        | none => throw s!"{loc}: unbound variable `{name}` in Level 2 pure expression"
    | .and _ lhs rhs => do
        let l ← elabPureFuel fuel' locals (some .bool) lhs
        let r ← elabPureFuel fuel' locals (some .bool) rhs
        unless l.ty == .bool && r.ty == .bool do
          throw s!"{loc}: `&&` requires `bool` operands in Level 2 (got {l.ty.rbsName} and {r.ty.rbsName})"
        pure { ty := .bool, leanCode := s!"{l.atom} && {r.atom}", freeVars := l.freeVars ++ r.freeVars }
    | .or _ lhs rhs => do
        let l ← elabPureFuel fuel' locals none lhs
        match l.ty with
        | .bool =>
            let r ← elabPureFuel fuel' locals (some .bool) rhs
            unless r.ty == .bool do
              throw s!"{loc}: `||` requires `bool` operands in Level 2 (got {l.ty.rbsName} and {r.ty.rbsName})"
            pure { ty := .bool, leanCode := s!"{l.atom} || {r.atom}", freeVars := l.freeVars ++ r.freeVars }
        | .optString =>
            let r ← elabPureFuel fuel' locals (some .string) rhs
            unless r.ty == .string do
              throw s!"{loc}: `String? || ...` expects a `String` fallback (got {r.ty.rbsName})"
            let code := s!"(match {l.leanCode} with | some __v => __v | none => {r.leanCode})"
            pure { ty := .string, leanCode := code, freeVars := l.freeVars ++ r.freeVars }
        | other => throw s!"{loc}: `||` does not support operand type `{other.rbsName}` in Level 2"
    | .call _ (some (.constRef _ "LeanRuby::Effects")) _ _ =>
        throw s!"{loc}: `LeanRuby::Effects` cannot appear nested inside a pure subexpression; bind it to a local variable first"
    | .call _ (some recv) op args => do
        if args.isEmpty then
          let r ← elabPureFuel fuel' locals none recv
          match op, r.ty with
          | "-@", .int =>
              pure { ty := .int, leanCode := s!"-{r.atom}", freeVars := r.freeVars }
          | "!", .bool =>
              pure { ty := .bool, leanCode := s!"!{r.atom}", freeVars := r.freeVars }
          | "nil?", .optString =>
              pure { ty := .bool, leanCode := s!"{r.atom}.isNone", freeVars := r.freeVars }
          | "to_s", .string => pure r
          | "to_s", .int =>
              pure { ty := .string, leanCode := s!"Int.repr {r.atom}", freeVars := r.freeVars }
          | "to_s", .bool =>
              pure { ty := .string, leanCode := s!"(if {r.atom} then \"true\" else \"false\")", freeVars := r.freeVars }
          | "size", .string | "length", .string =>
              pure { ty := .int, leanCode := s!"Int.ofNat {r.atom}.length", freeVars := r.freeVars }
          | "bytesize", .string =>
              pure { ty := .int, leanCode := s!"Int.ofNat {r.atom}.utf8ByteSize", freeVars := r.freeVars }
          | _, _ =>
              throw s!"{loc}: unsupported unary call `{op}` on `{r.ty.rbsName}` in Level 2 pure expression"
        else if let [argExpr] := args then
          -- Handle nil comparisons specially so `opt == nil` / `nil == opt` work without needing hint inference.
          match op, recv, argExpr with
          | "==", lhs, .nil _ | "==", .nil _, lhs =>
              let l ← elabPureFuel fuel' locals (some .optString) lhs
              unless l.ty == .optString do
                throw s!"{loc}: `== nil` requires `String?` in Level 2 (got {l.ty.rbsName})"
              return { ty := .bool, leanCode := s!"{l.atom}.isNone", freeVars := l.freeVars }
          | "!=", lhs, .nil _ | "!=", .nil _, lhs =>
              let l ← elabPureFuel fuel' locals (some .optString) lhs
              unless l.ty == .optString do
                throw s!"{loc}: `!= nil` requires `String?` in Level 2 (got {l.ty.rbsName})"
              return { ty := .bool, leanCode := s!"{l.atom}.isSome", freeVars := l.freeVars }
          | _, _, _ => pure ()
          let l ← elabPureFuel fuel' locals none recv
          let r ← elabPureFuel fuel' locals (some l.ty) argExpr
          match op, l.ty, r.ty with
          | "+", .int, .int =>
              pure { ty := .int, leanCode := s!"{l.atom} + {r.atom}", freeVars := l.freeVars ++ r.freeVars }
          | "-", .int, .int =>
              pure { ty := .int, leanCode := s!"{l.atom} - {r.atom}", freeVars := l.freeVars ++ r.freeVars }
          | "*", .int, .int =>
              pure { ty := .int, leanCode := s!"{l.atom} * {r.atom}", freeVars := l.freeVars ++ r.freeVars }
          | "+", .string, .string =>
              pure { ty := .string, leanCode := s!"{l.atom} ++ {r.atom}", freeVars := l.freeVars ++ r.freeVars }
          | "<", .int, .int =>
              pure { ty := .bool, leanCode := s!"decide ({l.atom} < {r.atom})", freeVars := l.freeVars ++ r.freeVars }
          | "<=", .int, .int =>
              pure { ty := .bool, leanCode := s!"decide ({l.atom} ≤ {r.atom})", freeVars := l.freeVars ++ r.freeVars }
          | ">", .int, .int =>
              pure { ty := .bool, leanCode := s!"decide ({r.atom} < {l.atom})", freeVars := l.freeVars ++ r.freeVars }
          | ">=", .int, .int =>
              pure { ty := .bool, leanCode := s!"decide ({r.atom} ≤ {l.atom})", freeVars := l.freeVars ++ r.freeVars }
          | "==", .int, .int | "==", .bool, .bool | "==", .string, .string | "==", .optString, .optString =>
              pure { ty := .bool, leanCode := s!"({l.atom} == {r.atom})", freeVars := l.freeVars ++ r.freeVars }
          | "!=", .int, .int | "!=", .bool, .bool | "!=", .string, .string | "!=", .optString, .optString =>
              pure { ty := .bool, leanCode := s!"!({l.atom} == {r.atom})", freeVars := l.freeVars ++ r.freeVars }
          | _, _, _ =>
              throw s!"{loc}: unsupported binary call `{op}` on `{l.ty.rbsName}` and `{r.ty.rbsName}` in Level 2"
        else
          throw s!"{loc}: unsupported multi-argument pure call `{op}` in Level 2"
    | .ifE _ cond [thenStmt] (some [elseStmt]) => do
        let c ← elabPureFuel fuel' locals (some .bool) cond
        unless c.ty == .bool do
          throw s!"{loc}: `if` condition must be `bool` in Level 2 (got {c.ty.rbsName})"
        let (.expr _ tExpr) := thenStmt | throw s!"{loc}: expected pure expression in `if` branch"
        let (.expr _ eExpr) := elseStmt | throw s!"{loc}: expected pure expression in `else` branch"
        let t ← elabPureFuel fuel' locals hint? tExpr
        let e ← elabPureFuel fuel' locals (some t.ty) eExpr
        unless t.ty == e.ty do
          throw s!"{loc}: `if` branches return different types (`{t.ty.rbsName}` vs `{e.ty.rbsName}`)"
        pure {
          ty := t.ty
          leanCode := s!"if {c.leanCode} then {t.leanCode} else {e.leanCode}"
          freeVars := c.freeVars ++ t.freeVars ++ e.freeVars
        }
    | _ =>
        throw s!"{loc}: expected `LeanRuby::Effects.db_read` or `http_get` (or another supported Level 2 pure/effect expression)"

private def elabPure (locals : List (String × (String × L2Ty)))
    (hint? : Option L2Ty) (expr : RbExpr) : L2M L2Pure :=
  elabPureFuel 4096 locals hint? expr

private def asReturnTerm (inTx : Bool) (expectedTy : L2Ty) (expr : L2Pure) (loc : String) : L2M L2Term := do
  unless expr.ty == expectedTy do
    throw s!"{loc}: expected return value of type `{expectedTy.rbsName}`, got `{expr.ty.rbsName}`"
  let base := L2Term.pure expr.atom expr.freeVars
  if inTx then
    let unitVar ← freshTemp "__commit"
    pure (.perform ".commitTransaction" [] unitVar base)
  else
    pure base

private def wrapRaise (inTx : Bool) (msg : L2Pure) (loc : String) : L2M L2Term := do
  unless msg.ty == .string do
    throw s!"{loc}: `raise` message must have type `String`, got `{msg.ty.rbsName}`"
  let base := L2Term.raise msg.atom msg.freeVars
  if inTx then
    let unitVar ← freshTemp "__rollback"
    pure (.perform ".rollbackTransaction" [] unitVar base)
  else
    pure base

private def matchPureHelperCall? (ctx : L2Ctx) (expr : RbExpr) : Option (PureHelperSig × List RbExpr) :=
  match expr with
  | .call _ none name args =>
      (ctx.pureHelpers.find? (·.name == name)).map (·, args)
  | .call _ (some (.constRef _ recvName)) name args =>
      if recvName == ctx.moduleName || recvName == "self" then
        (ctx.pureHelpers.find? (·.name == name)).map (·, args)
      else none
  | _ => none

private def isEffectsCall (expr : RbExpr) : Option (String × List RbExpr) :=
  match expr with
  | .call _ (some (.constRef _ "LeanRuby::Effects")) op args => some (op, args)
  | _ => none

private def isRaiseCall (expr : RbExpr) : Option (List RbExpr) :=
  match expr with
  | .call _ none "raise" args => some args
  | .call _ (some (.constRef _ "Kernel")) "raise" args => some args
  | _ => none

mutual
  /-- Elaborate a single expression producing an `L2Ty` value and feeding it to `k`,
      or directly terminating if `expr` is a `raise`. Returns `(term, resultInTx)`. -/
  private def elabRhsFuel (fuel : Nat) (inTx : Bool) (txScope : Bool) (retTy : L2Ty)
      (locals : List (String × (String × L2Ty))) (hint? : Option L2Ty) (expr : RbExpr)
      (k : Bool → L2Ty → (String × List String) → L2M (L2Term × Bool)) : L2M (L2Term × Bool) := do
    let ctx ← read
    let loc := expr.pos.render ctx.sourcePath
    match fuel with
    | 0 => throw s!"{loc}: Level 2 effect elaboration depth limit exceeded"
    | fuel' + 1 =>
      if let some raiseArgs := isRaiseCall expr then
        let [msgExpr] := raiseArgs
          | throw s!"{loc}: `raise` expects one String argument in Level 2"
        let msg ← elabPure locals (some .string) msgExpr
        return (← wrapRaise (inTx || txScope) msg loc, false)
      if let some (op, args) := isEffectsCall expr then
        match op, args with
        | "db_read", [argExpr] =>
            let arg ← elabPure locals (some .string) argExpr
            unless arg.ty == .string do
              throw s!"{loc}: `db_read` expects a `String` argument, got `{arg.ty.rbsName}`"
            let binder ← freshTemp "__db"
            let (cont, outTx) ← k inTx .optString (binder, [binder])
            return (.perform s!".databaseRead {arg.atom}" arg.freeVars binder cont, outTx)
        | "db_execute", [argExpr] =>
            let arg ← elabPure locals (some .string) argExpr
            unless arg.ty == .string do
              throw s!"{loc}: `db_execute` expects a `String` argument, got `{arg.ty.rbsName}`"
            let binder ← freshTemp "__unit"
            let (cont, outTx) ← k inTx .unit (binder, [binder])
            return (.perform s!".databaseExecute {arg.atom}" arg.freeVars binder cont, outTx)
        | "http_get", [argExpr] =>
            let arg ← elabPure locals (some .string) argExpr
            unless arg.ty == .string do
              throw s!"{loc}: `http_get` expects a `String` argument, got `{arg.ty.rbsName}`"
            let binder ← freshTemp "__http"
            let (cont, outTx) ← k inTx .string (binder, [binder])
            return (.perform s!".httpGet {arg.atom}" arg.freeVars binder cont, outTx)
        | "enqueue_job", [argExpr] =>
            let arg ← elabPure locals (some .string) argExpr
            unless arg.ty == .string do
              throw s!"{loc}: `enqueue_job` expects a `String` argument, got `{arg.ty.rbsName}`"
            let binder ← freshTemp "__unit"
            let (cont, outTx) ← k inTx .unit (binder, [binder])
            return (.perform s!".enqueueJob {arg.atom}" arg.freeVars binder cont, outTx)
        | "read_clock", [] =>
            let rawClk ← freshTemp "__clkNat"
            let intClk ← freshTemp "__clk"
            let (cont, outTx) ← k inTx .int (intClk, [intClk])
            let wrapped := L2Term.letBind intClk s!"Int.ofNat {rawClk}" [rawClk] cont
            return (.perform ".readClock" [] rawClk wrapped, outTx)
        | "begin_transaction", [] =>
            if inTx || txScope then
              throw s!"{loc}: nested `begin_transaction` is rejected (already inside a transaction)"
            let binder ← freshTemp "__unit"
            let (cont, outTx) ← k true .unit (binder, [binder])
            return (.perform ".beginTransaction" [] binder cont, outTx)
        | "commit_transaction", [] =>
            if txScope then
              throw s!"{loc}: manual `commit_transaction` inside `LeanRuby::Effects.transaction` is rejected"
            unless inTx do
              throw s!"{loc}: `commit_transaction` outside an active transaction is rejected"
            let binder ← freshTemp "__unit"
            let (cont, outTx) ← k false .unit (binder, [binder])
            return (.perform ".commitTransaction" [] binder cont, outTx)
        | "rollback_transaction", [] =>
            if txScope then
              throw s!"{loc}: manual `rollback_transaction` inside `LeanRuby::Effects.transaction` is rejected"
            unless inTx do
              throw s!"{loc}: `rollback_transaction` outside an active transaction is rejected"
            let binder ← freshTemp "__unit"
            let (cont, outTx) ← k false .unit (binder, [binder])
            return (.perform ".rollbackTransaction" [] binder cont, outTx)
        | opName, _ =>
            throw s!"{loc}: unsupported Level 2 request `{opName}`"
      if let .unitBlockCall _ (.constRef _ "LeanRuby::Effects") "transaction" [] body := expr then
        if inTx || txScope then
          throw s!"{loc}: nested `LeanRuby::Effects.transaction` is rejected"
        let beginVar ← freshTemp "__txBegin"
        let (bodyTerm, _bodyOutTx) ← elabBlockFuel fuel' true true retTy locals body (fun _bTx bTy bVal => do
          let commitVar ← freshTemp "__txCommit"
          let (cont, outTx) ← k false bTy bVal
          pure (.perform ".commitTransaction" [] commitVar cont, outTx))
        return (.perform ".beginTransaction" [] beginVar bodyTerm, false)
      if let some (helperSig, args) := matchPureHelperCall? ctx expr then
        unless args.length == helperSig.paramTypes.length do
          throw s!"{loc}: pure helper `{helperSig.name}` expects {helperSig.paramTypes.length} argument(s), got {args.length}"
        let mut coreArgExprs : List String := []
        let mut argFreeVars : List String := []
        for (argExpr, expectedTy) in args.zip helperSig.paramTypes do
          let arg ← elabPure locals (some expectedTy) argExpr
          unless arg.ty == expectedTy do
            throw s!"{loc}: argument to `{helperSig.name}` must have type `{expectedTy.rbsName}`, got `{arg.ty.rbsName}`"
          coreArgExprs := coreArgExprs ++ [expectedTy.toCoreArgExpr arg.leanCode]
          argFreeVars := argFreeVars ++ arg.freeVars
        let resVar ← freshTemp "__coreRes"
        let (cont, outTx) ← k inTx helperSig.returnType (resVar, [resVar])
        return (.coreCall ctx.pureProgRef 1000 helperSig.coreName coreArgExprs argFreeVars helperSig.returnType resVar cont, outTx)
      -- Pure expression
      let pureVal ← elabPure locals hint? expr
      k inTx pureVal.ty (pureVal.atom, pureVal.freeVars)

  /-- Elaborate a block of statements in tail position (or feeding its normal-completion result into `k`).
      Explicit `return` and `raise` always unwind cleanly, closing `inTx` if active. -/
  private def elabBlockFuel (fuel : Nat) (inTx : Bool) (txScope : Bool) (retTy : L2Ty)
      (locals : List (String × (String × L2Ty))) (stmts : List RbStmt)
      (k : Bool → L2Ty → (String × List String) → L2M (L2Term × Bool)) : L2M (L2Term × Bool) := do
    let ctx ← read
    match fuel with
    | 0 => throw s!"{ctx.sourcePath}: Level 2 block elaboration depth limit exceeded"
    | fuel' + 1 =>
      match stmts with
      | [] => throw s!"{ctx.sourcePath}: empty Level 2 block"
      | [stmt] =>
          let loc := stmt.pos.render ctx.sourcePath
          match stmt with
          | .ret _ valExpr =>
              elabRhsFuel fuel' inTx txScope retTy locals (some retTy) valExpr fun outTx ty (code, vars) => do
                let term ← asReturnTerm (txScope || outTx) retTy { ty, leanCode := code, freeVars := vars, isAtom := true } loc
                pure (term, false)
          | .expr _ (.ifE _ cond thenBody elseBody?) =>
              let c ← elabPure locals (some .bool) cond
              unless c.ty == .bool do
                throw s!"{loc}: `if` condition must be `bool` in Level 2 (got {c.ty.rbsName})"
              let (tTerm, tOutTx) ← elabBlockFuel fuel' inTx txScope retTy locals thenBody k
              let (eTerm, eOutTx) ← match elseBody? with
                | some elseStmts => elabBlockFuel fuel' inTx txScope retTy locals elseStmts k
                | none =>
                    if retTy == .unit then
                      k inTx .unit ("()", [])
                    else
                      throw s!"{loc}: `if` without `else` cannot return `{retTy.rbsName}` in Level 2"
              unless tOutTx == eOutTx do
                throw s!"{loc}: `if` branches leave inconsistent transaction state"
              pure (.ite c.leanCode c.freeVars tTerm eTerm, tOutTx)
          | .expr _ valExpr =>
              elabRhsFuel fuel' inTx txScope retTy locals (some retTy) valExpr k
          | .assign _ name valExpr =>
              let leanVar ← leanNameAt stmt.pos name
              elabRhsFuel fuel' inTx txScope retTy locals none valExpr fun outTx _ty (code, vars) => do
                let (cont, finalTx) ← k outTx .unit ("()", [])
                pure (.letBind leanVar code vars cont, finalTx)
          | .next _ => throw s!"{loc}: `next` is unsupported in Level 2"
      | stmt :: rest =>
          let loc := stmt.pos.render ctx.sourcePath
          match stmt with
          | .ret _ valExpr =>
              elabRhsFuel fuel' inTx txScope retTy locals (some retTy) valExpr fun outTx ty (code, vars) => do
                let term ← asReturnTerm (txScope || outTx) retTy { ty, leanCode := code, freeVars := vars, isAtom := true } loc
                pure (term, false)
          | .assign _ name valExpr =>
              let leanVar ← leanNameAt stmt.pos name
              elabRhsFuel fuel' inTx txScope retTy locals none valExpr fun outTx ty (code, vars) => do
                let (cont, finalTx) ← elabBlockFuel fuel' outTx txScope retTy ((name, (leanVar, ty)) :: locals) rest k
                pure (.letBind leanVar code vars cont, finalTx)
          | .expr _ (.ifE _ cond thenBody elseBody?) =>
              let c ← elabPure locals (some .bool) cond
              unless c.ty == .bool do
                throw s!"{loc}: `if` condition must be `bool` in Level 2 (got {c.ty.rbsName})"
              let terminatesBranch (body : List RbStmt) : Bool :=
                match body.getLast? with
                | some (.ret ..) => true
                | some (.expr _ e) => (isRaiseCall e).isSome
                | _ => false
              let (tTerm, tOutTx) ←
                if terminatesBranch thenBody then
                  elabBlockFuel fuel' inTx txScope retTy locals thenBody k
                else
                  elabBlockFuel fuel' inTx txScope retTy locals (thenBody ++ rest) k
              let (eTerm, eOutTx) ← match elseBody? with
                | some elseStmts =>
                    if terminatesBranch elseStmts then
                      elabBlockFuel fuel' inTx txScope retTy locals elseStmts k
                    else
                      elabBlockFuel fuel' inTx txScope retTy locals (elseStmts ++ rest) k
                | none => elabBlockFuel fuel' inTx txScope retTy locals rest k
              unless tOutTx == eOutTx do
                throw s!"{loc}: branches leave inconsistent transaction state"
              pure (.ite c.leanCode c.freeVars tTerm eTerm, tOutTx)
          | .expr _ valExpr =>
              elabRhsFuel fuel' inTx txScope retTy locals none valExpr fun outTx _ty (_code, _vars) => do
                elabBlockFuel fuel' outTx txScope retTy locals rest k
          | .next _ => throw s!"{loc}: `next` is unsupported in Level 2"
end

private def elabEffectMethod (fuel : Nat) (ctx : L2Ctx) (method : RbMethod) (sig : RbsSignature) :
    Except String String := do
  let loc := s!"{method.sourcePath}:{method.pos.line}:{method.pos.column}"
  unless !method.isInstance do
    throw s!"{loc}: Level 2 effect methods must be module singleton methods (`def self.name`)"
  unless sig.optionalPositionals.isEmpty && sig.requiredKeywords.isEmpty &&
      sig.optionalKeywords.isEmpty do
    throw s!"{loc}: Level 2 effect methods currently require positional parameters only"
  unless sig.requiredPositionals.length == method.params.length do
    throw s!"{loc}: `{method.name}` has {method.params.length} parameter(s) in Ruby but {sig.requiredPositionals.length} in RBS"
  let mut paramPairs : List (String × (String × L2Ty)) := []
  let mut paramBinders : List String := []
  for (param, rbTy) in method.params.zip sig.requiredPositionals do
    let some l2Ty := L2Ty.ofRbType? false rbTy
      | throw s!"{loc}: unsupported Level 2 parameter type `{rbTy.rbsName}` (supported: Integer, bool, String, String?)"
    let leanVar ← (leanIdent ctx.isReservedWord param.name).mapError (s!"{loc}: {·}")
    paramPairs := paramPairs ++ [(param.name, (leanVar, l2Ty))]
    paramBinders := paramBinders ++ [s!"({leanVar} : {l2Ty.toLeanType})"]
  let some retTy := L2Ty.ofRbType? true sig.returnType
    | throw s!"{loc}: unsupported Level 2 return type `{sig.returnType.rbsName}` (supported: Integer, bool, String, String?, void)"
  let action : L2M (L2Term × Bool) :=
    elabBlockFuel fuel false false retTy paramPairs method.body fun outTx actualTy (code, vars) => do
      if outTx then
        throw s!"{loc}: `{method.name}` leaves a database transaction open (missing `commit_transaction` or `rollback_transaction`)"
      if actualTy == retTy then
        pure (.pure code vars, false)
      else if retTy == .unit then
        pure (.pure "()" [], false)
      else
        throw s!"{loc}: final request/expression has type `{actualTy.rbsName}`, which requires an RBS return type of `{actualTy.rbsName}` (declared `{retTy.rbsName}`)"
  let (term, outTx) ← (action.run ctx).run' {}
  if outTx then
    throw s!"{loc}: `{method.name}` leaves a database transaction open"
  let methodName ← (leanIdent ctx.isReservedWord method.name).mapError (s!"{loc}: {·}")
  let paramClause := if paramBinders.isEmpty then "" else " " ++ " ".intercalate paramBinders
  pure s!"  def {methodName}{paramClause} : LeanRuby.Effect.Program ({retTy.toLeanType}) :=\n    {renderL2Term 2 term}"

private def collectPureClosure (moduleName : String) (methods : List RbMethod)
    (effectfulNames : List String) (seed : List String) : List String :=
  let rec go (fuel : Nat) (acc : List String) : List String :=
    match fuel with
    | 0 => acc
    | n + 1 =>
        let newlyCalled := acc.flatMap fun name =>
          match methods.find? (·.name == name) with
          | none => []
          | some m =>
              m.body.flatMap fun stmt =>
                let calls := match stmt with
                  | .assign _ _ v | .expr _ v | .ret _ v => exprCallsNamedReceiver moduleName v
                  | .next _ => []
                calls.filter fun c => !effectfulNames.contains c && (methods.any (·.name == c))
        let next := (acc ++ newlyCalled).eraseDups
        if next.length == acc.length then acc else go n next
  go (methods.length + 1) seed

/-- Bounded-fuel entry point for Level 2 effectful Ruby import. -/
def importRubyEffectsV2WithFuel (fuel : Nat) (isReservedWord : String → Bool) (rbsPath : String)
    (rbModules : List RbModule) (rbsEnv : RbsEnv) (namespaceOverride? : Option String) :
    Except String String := do
  match fuel with
  | 0 => throw "Level 2 effect import depth limit exceeded"
  | fuel' + 1 =>
    let moduleNames := rbModules.map (·.name)
    unless moduleNames.eraseDups.length == 1 do
      throw "Level 2 effect import currently accepts source files from one Ruby module"
    let some firstMod := rbModules.head?
      | throw "Level 2 effect import needs at least one Ruby module"
    for rbModule in rbModules do
      unless !rbModule.isClass do
        throw s!"{rbModule.name}: Level 2 effect import currently accepts modules, not classes"
    let mergedMethods := rbModules.flatMap (·.methods)
    unless !mergedMethods.isEmpty do
      throw "Level 2 effect import needs at least one effect method"
    let duplicateCheck := mergedMethods.map (·.name)
    if let some dup := duplicateCheck.find? (fun n => duplicateCheck.count n > 1) then
      throw s!"duplicate Level 2 effect method `{dup}`"
    let some container := rbsEnv.findContainer? firstMod.name
      | throw s!"{rbsPath}: no module `{firstMod.name}` declaration"
    -- Find signatures for all methods and partition into effectful vs pure helpers.
    let findSig (m : RbMethod) : Except String RbsSignature := do
      let some rbsM := container.methods.find? (fun c => c.name == m.name && c.isSingleton == !m.isInstance)
        | throw s!"{m.sourcePath}:{m.pos.line}:{m.pos.column}: `{m.name}` has no RBS signature"
      match rbsM.signature with
      | .ok s => pure s
      | .error msg => throw s!"{m.sourcePath}:{m.pos.line}:{m.pos.column}: unsupported RBS signature for `{m.name}`: {msg}"
    let methodSigResults := mergedMethods.map fun m => (m, findSig m)
    let okMethodSigs := methodSigResults.filterMap fun
      | (m, .ok sig) => some (m, sig)
      | (_, .error _) => none
    let mut effectfulNames : List String :=
      (okMethodSigs.filter fun (m, sig) =>
        sig.returnType == .void || m.body.any fun
          | .assign _ _ e | .expr _ e | .ret _ e => exprHasDirectEffect e
          | .next _ => false).map (·.1.name)
    -- Propagate effectfulness backwards across calls within the module.
    for _ in List.range mergedMethods.length do
      let nextEff := okMethodSigs.filterMap fun (m, _) =>
        let calls := m.body.flatMap fun
          | .assign _ _ e | .expr _ e | .ret _ e => exprCallsNamedReceiver firstMod.name e
          | .next _ => []
        if effectfulNames.contains m.name || calls.any effectfulNames.contains then some m.name else none
      effectfulNames := nextEff.eraseDups
    -- If NO method has an explicit effect marker or `void` return, treat all methods as Level 2 targets
    -- (so invalid bodies like `IO.read` fail closed in `elabEffectMethod` with the expected diagnostic).
    let treatAllAsEffectful := effectfulNames.isEmpty
    let effectfulMethods :=
      if treatAllAsEffectful then okMethodSigs
      else okMethodSigs.filter fun (m, _) => effectfulNames.contains m.name
    let directPureCalled := effectfulMethods.flatMap fun (m, _) =>
      m.body.flatMap fun
        | .assign _ _ e | .expr _ e | .ret _ e => exprCallsNamedReceiver firstMod.name e
        | .next _ => []
      |>.filter fun callee => !effectfulNames.contains callee && okMethodSigs.any (·.1.name == callee)
    let neededPureNames := collectPureClosure firstMod.name mergedMethods effectfulNames directPureCalled.eraseDups
    let mut pureHelperSigs : List PureHelperSig := []
    let mut pureProgDef : String := ""
    if !neededPureNames.isEmpty then
      let pureMethods := mergedMethods.filter fun m => neededPureNames.contains m.name
      let filteredContainer : RbsContainer :=
        { container with methods := container.methods.filter fun rm => neededPureNames.contains rm.name }
      let pureEnv : RbsEnv :=
        { rbsEnv with containers := rbsEnv.containers.map fun c =>
            if c.name == container.name then filteredContainer else c }
      let pureMod : RbModule := { firstMod with methods := pureMethods }
      let firstPurePath := (pureMethods.head?.map (·.sourcePath)).getD rbsPath
      let imported ← liftProgram rbsPath [(firstPurePath, pureMod)] pureEnv
      pureProgDef := s!"  def _pureCoreProg : LeanRuby.CoreToRuby.Prog :=\n    {printCoreProg imported.core}\n\n"
      for (pm, psig) in okMethodSigs do
        if neededPureNames.contains pm.name then
          let mut l2Params : List L2Ty := []
          for pTy in psig.requiredPositionals do
            let some l2P := L2Ty.ofRbType? false pTy
              | throw s!"{pm.sourcePath}:{pm.pos.line}:{pm.pos.column}: pure helper `{pm.name}` uses parameter type `{pTy.rbsName}` unsupported at Level 2 boundary"
            l2Params := l2Params ++ [l2P]
          let some l2Ret := L2Ty.ofRbType? false psig.returnType
            | throw s!"{pm.sourcePath}:{pm.pos.line}:{pm.pos.column}: pure helper `{pm.name}` uses return type `{psig.returnType.rbsName}` unsupported at Level 2 boundary"
          pureHelperSigs := pureHelperSigs ++ [{
            name := pm.name
            coreName := s!"{firstMod.name}.{pm.name}"
            paramTypes := l2Params
            returnType := l2Ret
          }]
    -- Elaborate methods in source order so missing/mismatched RBS diagnostics report at the
    -- earliest offending method in the file.
    let mut methodTexts : List String := []
    for (method, sigRes) in methodSigResults do
      let sig ← match sigRes with
        | .ok s => pure s
        | .error msg => throw msg
      if treatAllAsEffectful || effectfulNames.contains method.name then
        let ctx : L2Ctx :=
          { sourcePath := method.sourcePath
            moduleName := firstMod.name
            isReservedWord
            pureHelpers := pureHelperSigs }
        methodTexts := methodTexts ++ [← elabEffectMethod fuel' ctx method sig]
    let namespaceName := namespaceOverride?.getD firstMod.name
    let ns ← (leanIdent isReservedWord namespaceName).mapError (s!"invalid effect namespace: {·}")
    pure s!"/- Generated by `lean_ruby import-ruby-effects`. This is a typed effect program, not a Ruby IO implementation. -/\nimport LeanRuby.Effect.IR\n\nnamespace {ns}\n\n{pureProgDef}{"\n\n".intercalate methodTexts}\n\nend {ns}\n"

/-- Translate Level 2 effectful Ruby modules into `LeanRuby.Effect.Program`, lifting any called
pure helper methods through Level 1 `Elaborate.liftProgram` and `Program.coreCall`. -/
def importRubyEffectsV2 (isReservedWord : String → Bool) (rbsPath : String)
    (rbModules : List RbModule) (rbsEnv : RbsEnv) (namespaceOverride? : Option String) :
    Except String String :=
  importRubyEffectsV2WithFuel 4096 isReservedWord rbsPath rbModules rbsEnv namespaceOverride?

end LeanRuby.RubyImport
