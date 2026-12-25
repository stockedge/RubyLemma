import RubyLeanBridge
import Lean

open RubyCore
open LeanRuby.CoreToRuby

def coreAddResult? (x y : Int) : Option Int :=
  match evalCore {} 3 [] (.prim .intAdd [.lit (.int x), .lit (.int y)]) with
  | .ok (.int result) => some result
  | _ => none

def generatedRubyAddResult? (x y : Int) : Option Int :=
  match evalRuby {} 3 []
      (compileExpr (.prim .intAdd [.lit (.int x), .lit (.int y)])) with
  | .ok (.int result) => some result
  | _ => none

def rubyCoreAddResult? (x y : Int) : Option Int :=
  match RubyCore.Prelude.initOnBooted (.send (some (.int x)) "+" [.int y] none) with
  | .error _ => none
  | .ok machine =>
    match RubyCore.Interp.run 100 machine with
    | .value (.int result) _ => some result
    | _ => none

def coreIntegerBinaryResult? (op : PrimOp) (x y : Int) : Option Int :=
  match evalCore {} 3 [] (.prim op [.lit (.int x), .lit (.int y)]) with
  | .ok (.int result) => some result
  | _ => none

def generatedRubyIntegerBinaryResult? (op : PrimOp) (x y : Int) : Option Int :=
  match evalRuby {} 3 []
      (compileExpr (.prim op [.lit (.int x), .lit (.int y)])) with
  | .ok (.int result) => some result
  | _ => none

def rubyCoreIntegerBinaryResult? (op : String) (x y : Int) : Option Int :=
  match RubyCore.Prelude.initOnBooted (.send (some (.int x)) op [.int y] none) with
  | .error _ => none
  | .ok machine =>
    match RubyCore.Interp.run 100 machine with
    | .value (.int result) _ => some result
    | _ => none

def integerNegResult? (op : PrimOp) (x : Int) : Option Int :=
  match evalCore {} 2 [] (.prim op [.lit (.int x)]) with
  | .ok (.int result) => some result
  | _ => none

def generatedRubyIntegerNegResult? (op : PrimOp) (x : Int) : Option Int :=
  match evalRuby {} 2 [] (compileExpr (.prim op [.lit (.int x)])) with
  | .ok (.int result) => some result
  | _ => none

def rubyCoreIntegerNegResult? (x : Int) : Option Int :=
  match RubyCore.Prelude.initOnBooted (.send (some (.int x)) "-@" [] none) with
  | .error _ => none
  | .ok machine =>
    match RubyCore.Interp.run 100 machine with
    | .value (.int result) _ => some result
    | _ => none

def coreIntegerNegAddResult? (x y : Int) : Option Int :=
  match evalCore {} 3 []
      (.prim .intAdd [.prim .intNeg [.lit (.int x)], .lit (.int y)]) with
  | .ok (.int result) => some result
  | _ => none

def generatedRubyIntegerNegAddResult? (x y : Int) : Option Int :=
  match evalRuby {} 3 []
      (compileExpr (.prim .intAdd [.prim .intNeg [.lit (.int x)], .lit (.int y)])) with
  | .ok (.int result) => some result
  | _ => none

def rubyCoreIntegerNegAddResult? (x y : Int) : Option Int :=
  let expr := .send (some (.send (some (.int x)) "-@" [] none)) "+" [.int y] none
  match RubyCore.Prelude.initOnBooted expr with
  | .error _ => none
  | .ok machine =>
    match RubyCore.Interp.run 100 machine with
    | .value (.int result) _ => some result
    | _ => none

def intExprCoreResult? (expr : RubyLeanBridge.IntExpr) : Option Int :=
  match evalCore {} (RubyLeanBridge.IntExpr.height expr) []
      (RubyLeanBridge.IntExpr.toStatic expr) with
  | .ok (.int result) => some result
  | _ => none

def intExprGeneratedRubyResult? (expr : RubyLeanBridge.IntExpr) : Option Int :=
  match evalRuby {} (RubyLeanBridge.IntExpr.height expr) []
      (compileExpr (RubyLeanBridge.IntExpr.toStatic expr)) with
  | .ok (.int result) => some result
  | _ => none

def intExprRubyCoreResult? (expr : RubyLeanBridge.IntExpr) : Option Int :=
  match RubyCore.Prelude.initOnBooted (RubyLeanBridge.IntExpr.toRubyCore expr) with
  | .error _ => none
  | .ok machine =>
    match RubyCore.Interp.run 100 machine with
    | .value (.int result) _ => some result
    | _ => none

def intBinaryChainRubyCoreResult? (base : Int)
    (frames : List RubyLeanBridge.IntBinaryFrame) : Option Int :=
  match RubyCore.Prelude.initOnBooted
      (RubyLeanBridge.intBinaryChainExpr base frames) with
  | .error _ => none
  | .ok machine =>
    match RubyCore.Interp.run (4 * frames.length + 2) machine with
    | .value (.int result) _ => some result
    | _ => none

def integerBinaryChainSmoke : Bool := Id.run do
  let frames : List RubyLeanBridge.IntBinaryFrame :=
    [(.add, -3), (.mul, 4), (.sub, 2), (.add, 11), (.mul, -2)]
  let base := 8
  let expected := RubyLeanBridge.intBinaryFramesValue frames.reverse base
  let result := intBinaryChainRubyCoreResult? base frames
  return result == some expected && expected == -31

def integerExpressionTrees : List RubyLeanBridge.IntExpr :=
  let leaves := [-2, 0, 3].map RubyLeanBridge.IntExpr.lit
  let unary := leaves.map RubyLeanBridge.IntExpr.neg
  let binary := leaves.flatMap fun left =>
    leaves.flatMap fun right =>
      [ RubyLeanBridge.IntExpr.add left right
      , RubyLeanBridge.IntExpr.sub left right
      , RubyLeanBridge.IntExpr.mul left right
      ]
  let binaryOps :=
    [RubyLeanBridge.IntBinaryOp.add, .sub, .mul]
  let binaryPairs := binaryOps.flatMap fun op1 =>
    binaryOps.map fun op2 =>
      op2.expr (op1.expr (.lit 8) (.lit (-3))) (.lit 2)
  let binaryTriples := binaryOps.flatMap fun op1 =>
    binaryOps.flatMap fun op2 =>
      binaryOps.map fun op3 =>
        op3.expr (op2.expr (op1.expr (.lit 8) (.lit (-3))) (.lit 2))
          (.lit 4)
  leaves ++ unary ++ binary ++ binaryPairs ++ binaryTriples ++
  [ RubyLeanBridge.IntExpr.lit 12
  , RubyLeanBridge.IntExpr.neg (RubyLeanBridge.IntExpr.lit 12)
  , RubyLeanBridge.IntExpr.add (RubyLeanBridge.IntExpr.neg (RubyLeanBridge.IntExpr.lit 5))
      (RubyLeanBridge.IntExpr.mul (RubyLeanBridge.IntExpr.lit 7)
        (RubyLeanBridge.IntExpr.lit (-3)))
  , RubyLeanBridge.IntExpr.add
      (RubyLeanBridge.IntExpr.add (RubyLeanBridge.IntExpr.lit 8)
        (RubyLeanBridge.IntExpr.lit (-3)))
      (RubyLeanBridge.IntExpr.lit 2)
  , RubyLeanBridge.IntExpr.sub
      (RubyLeanBridge.IntExpr.add (RubyLeanBridge.IntExpr.lit 20)
        (RubyLeanBridge.IntExpr.lit (-4)))
      (RubyLeanBridge.IntExpr.neg (RubyLeanBridge.IntExpr.lit 9))
  , RubyLeanBridge.IntExpr.mul
      (RubyLeanBridge.IntExpr.add (RubyLeanBridge.IntExpr.lit 2)
        (RubyLeanBridge.IntExpr.neg (RubyLeanBridge.IntExpr.lit 8)))
      (RubyLeanBridge.IntExpr.sub (RubyLeanBridge.IntExpr.lit 11)
        (RubyLeanBridge.IntExpr.mul (RubyLeanBridge.IntExpr.lit (-2))
          (RubyLeanBridge.IntExpr.lit 3)))
  , RubyLeanBridge.IntExpr.divPositive (RubyLeanBridge.IntExpr.lit 5) 1
  , RubyLeanBridge.IntExpr.divPositive (RubyLeanBridge.IntExpr.lit (-5)) 1
  , RubyLeanBridge.IntExpr.divPositive (RubyLeanBridge.IntExpr.lit 5) 0
  , RubyLeanBridge.IntExpr.divPositive
      (RubyLeanBridge.IntExpr.add (RubyLeanBridge.IntExpr.lit (-17))
        (RubyLeanBridge.IntExpr.mul (RubyLeanBridge.IntExpr.lit 3)
          (RubyLeanBridge.IntExpr.lit 2))) 2
  , RubyLeanBridge.IntExpr.modPositive (RubyLeanBridge.IntExpr.lit (-5)) 1
  , RubyLeanBridge.IntExpr.modPositive (RubyLeanBridge.IntExpr.lit 5) 0
  , RubyLeanBridge.IntExpr.modPositive
      (RubyLeanBridge.IntExpr.add (RubyLeanBridge.IntExpr.lit (-17))
        (RubyLeanBridge.IntExpr.mul (RubyLeanBridge.IntExpr.lit 3)
          (RubyLeanBridge.IntExpr.lit 2))) 2
  ]

def integerExpressionTreeSmoke : Bool :=
  integerExpressionTrees.all fun expr =>
    let expected := some (RubyLeanBridge.IntExpr.value expr)
    RubyLeanBridge.embedInt (RubyLeanBridge.IntExpr.toStatic expr) ==
        some (RubyLeanBridge.IntExpr.toRubyCore expr) &&
      intExprCoreResult? expr == expected &&
      intExprGeneratedRubyResult? expr == expected &&
      intExprRubyCoreResult? expr == expected

def integerRemainderBoundsSmoke : Bool :=
  integerExpressionTrees.all fun expr =>
    match expr with
    | .modPositive _ divisor =>
        let value := RubyLeanBridge.IntExpr.value expr
        0 ≤ value && value < Int.ofNat divisor + 1
    | _ => true

def integerBinaryAgrees (op : PrimOp) (rubyOp : String) (expected : Int)
    (x y : Int) : Bool :=
  let result := some expected
  coreIntegerBinaryResult? op x y == result &&
    generatedRubyIntegerBinaryResult? op x y == result &&
    rubyCoreIntegerBinaryResult? rubyOp x y == result

def integerAddSmokeCases : List (Int × Int) :=
  [(17, 25), (-7, 3), (0, 0), (123456789, -98765432)]

def rubyCoreIntegerAddSmoke : Bool :=
  integerAddSmokeCases.all fun (x, y) =>
    let expected := coreAddResult? x y
    expected == some (x + y) &&
      generatedRubyAddResult? x y == expected &&
      rubyCoreAddResult? x y == expected

def integerSubMulSmokeCases : List (Int × Int) :=
  [(17, 25), (-7, 3), (0, 0), (123456789, -98765432)]

def rubyCoreIntegerSubMulSmoke : Bool :=
  integerSubMulSmokeCases.all fun (x, y) =>
    integerBinaryAgrees .intSub "-" (x - y) x y &&
    integerBinaryAgrees .intMul "*" (x * y) x y

def integerNegSmokeCases : List Int := [0, 1, -1, 123456789, -98765432]

def rubyCoreIntegerNegSmoke : Bool :=
  integerNegSmokeCases.all fun x =>
    let expected := some (-x)
    integerNegResult? .intNeg x == expected &&
      generatedRubyIntegerNegResult? .intNeg x == expected &&
      rubyCoreIntegerNegResult? x == expected

def integerNegAddSmokeCases : List (Int × Int) :=
  [(0, 0), (1, 2), (-1, 3), (123456789, -98765432)]

def rubyCoreIntegerNegAddSmoke : Bool :=
  integerNegAddSmokeCases.all fun (x, y) =>
    let expected := some (-x + y)
    coreIntegerNegAddResult? x y == expected &&
      generatedRubyIntegerNegAddResult? x y == expected &&
      rubyCoreIntegerNegAddResult? x y == expected

section ScalarBoolSmoke

open RubyLeanBridge.ScalarBool

def scalarBoolCoreResult? {ty : BridgeTy} (t : BridgeTerm ty) : Option BridgeVal :=
  match evalCore {} t.coreHeight [] t.toStatic with
  | .ok (.int n) => some (.int n)
  | .ok (.bool b) => some (.bool b)
  | _ => none

def scalarBoolRubyResult? {ty : BridgeTy} (t : BridgeTerm ty) : Option BridgeVal :=
  match evalRuby {} t.coreHeight [] (compileExpr t.toStatic) with
  | .ok (.int n) => some (.int n)
  | .ok (.bool b) => some (.bool b)
  | _ => none

def scalarBoolCeskResult? {ty : BridgeTy} (t : BridgeTerm ty) : Option BridgeVal :=
  match RubyCore.Interp.run (t.maxSteps + 1)
      (RubyCore.Machine.initOn RubyCore.Booted.heap t.toRubyCore) with
  | .value (.int n) _ => some (.int n)
  | .value (.bool b) _ => some (.bool b)
  | _ => none

def scalarBoolAgrees {ty : BridgeTy} (t : BridgeTerm ty) (expected : BridgeVal) : Bool :=
  t.noOuterClobber &&
    t.freeVars.isEmpty &&
    t.evalVal [] == expected &&
    scalarBoolCoreResult? t == some expected &&
    scalarBoolRubyResult? t == some expected &&
    scalarBoolCeskResult? t == some expected

def scalarBoolComparisonSmoke : Bool :=
  let ints : List Int := [-7, 0, 5]
  let intCmpOk := ints.all fun x =>
    ints.all fun y =>
      scalarBoolAgrees (.intLt (.intLit x) (.intLit y)) (.bool (decide (x < y))) &&
      scalarBoolAgrees (.intLe (.intLit x) (.intLit y)) (.bool (decide (x ≤ y))) &&
      scalarBoolAgrees (.intGt (.intLit x) (.intLit y)) (.bool (decide (x > y))) &&
      scalarBoolAgrees (.intGe (.intLit x) (.intLit y)) (.bool (decide (x ≥ y))) &&
      scalarBoolAgrees (.intEq (.intLit x) (.intLit y)) (.bool (decide (x = y))) &&
      scalarBoolAgrees (BridgeTerm.intNe (.intLit x) (.intLit y)) (.bool (decide (x ≠ y)))
  let bools : List Bool := [false, true]
  let boolOpsOk := bools.all fun a =>
    scalarBoolAgrees (.boolNot (.boolLit a)) (.bool (!a)) &&
    bools.all fun b =>
      scalarBoolAgrees (.boolEq (.boolLit a) (.boolLit b)) (.bool (a == b)) &&
      scalarBoolAgrees (BridgeTerm.boolNe (.boolLit a) (.boolLit b)) (.bool (a != b))
  intCmpOk && boolOpsOk

def scalarBoolShortCircuitAndIteSmoke : Bool :=
  let shortCircuitAndFalse :=
    BridgeTerm.boolAnd (.boolLit false) (.letBind "tmp" (.boolLit true) (.var .bool "tmp"))
  let shortCircuitAndTrue :=
    BridgeTerm.boolAnd (.intLt (.intLit 2) (.intLit 5)) (.intEq (.intLit 3) (.intLit 3))
  let shortCircuitOrTrue :=
    BridgeTerm.boolOr (.boolLit true) (.letBind "tmp" (.boolLit false) (.var .bool "tmp"))
  let shortCircuitOrFalse :=
    BridgeTerm.boolOr (.intGt (.intLit 1) (.intLit 9)) (.boolNot (.boolLit false))
  let iteIntTrue :=
    BridgeTerm.ite (.intLe (.intLit (-3)) (.intLit 0))
      (.add (.intLit 10) (.intLit 7))
      (.mul (.intLit 3) (.intLit 9))
  let iteIntFalse :=
    BridgeTerm.ite (.intGt (.intLit (-3)) (.intLit 0))
      (.add (.intLit 10) (.intLit 7))
      (.mul (.intLit 3) (.intLit 9))
  let iteBool :=
    BridgeTerm.ite (.boolEq (.boolLit true) (.boolLit false))
      (.boolLit false)
      (.intLt (.intLit 4) (.intLit 9))
  scalarBoolAgrees shortCircuitAndFalse (.bool false) &&
    scalarBoolAgrees shortCircuitAndTrue (.bool true) &&
    scalarBoolAgrees shortCircuitOrTrue (.bool true) &&
    scalarBoolAgrees shortCircuitOrFalse (.bool true) &&
    scalarBoolAgrees iteIntTrue (.int 17) &&
    scalarBoolAgrees iteIntFalse (.int 27) &&
    scalarBoolAgrees iteBool (.bool true)

def scalarBoolLetAndDivModSmoke : Bool :=
  let nestedSequential :=
    BridgeTerm.letBind "x" (.intLit 10)
      (.add
        (.var .int "x")
        (.letBind "y"
          (.letBind "x" (.intLit 3) (.add (.var .int "x") (.intLit 1)))
          (.mul (.var .int "y") (.intLit 2))))
  let letBoolAndBranch :=
    BridgeTerm.letBind "ok" (.intLt (.intLit (-5)) (.intLit 0))
      (.ite (.var .bool "ok")
        (.divPos (.intLit (-17)) 4)
        (.modPos (.intLit (-17)) 4))
  let negMod :=
    BridgeTerm.modPos (.intLit (-17)) 4
  scalarBoolAgrees nestedSequential (.int 18) &&
    scalarBoolAgrees letBoolAndBranch (.int (-4)) &&
    scalarBoolAgrees negMod (.int 3)

def embedPureCoreBoundarySmoke : Bool :=
  let acceptedExprs : List (LeanRuby.CoreToRuby.Expr × BridgeVal) :=
    [ (.letE "a" (.lit (.int (-17)))
        (.prim .intAdd
          [ .prim .intEdiv [.var "a", .lit (.int 5)]
          , .prim .intEmod [.var "a", .lit (.int 5)] ]), .int (-1))
    , (.letE "flag" (.prim .intLt [.lit (.int 2), .lit (.int 7)])
        (.cases (.prim .boolAnd [.var "flag", .prim .boolNot [.lit (.bool false)]])
          [ { ctorName := "Bool.true", binders := [], body := .lit (.int 42) }
          , { ctorName := "Bool.false", binders := [], body := .lit (.int 0) } ] none),
       .int 42)
    , (.prim .boolOr [.lit (.bool false), .prim .boolEq [.lit (.bool true), .lit (.bool true)]],
       .bool true)
    , (.letE "actor_id" (.lit (.int 10))
        (.prim .intEq [.var "actor_id", .lit (.int 10)]),
       .bool true)
    , (.letE "used" (.lit (.int 4))
        (.letE "request_days" (.lit (.int 3))
          (.letE "total_days" (.lit (.int 10))
            (.prim .intLe
              [.prim .intAdd [.var "used", .var "request_days"], .var "total_days"]))),
       .bool true)
    ]
  let acceptedOk := acceptedExprs.all fun (e, expected) =>
    match RubyLeanBridge.ScalarBool.embedPureCore? 32 e with
    | some ⟨_, t⟩ => t.toStatic == e && scalarBoolAgrees t expected
    | none => false
  let rejectedExprs : List LeanRuby.CoreToRuby.Expr :=
    [ .prim .strAppend [.lit (.string "a"), .lit (.string "b")]
    , .prim .listCons [.lit (.int 1), .prim .listNil []]
    , .call "foo" [.lit (.int 1)]
    , .ctor "Pair" "mk" [.lit (.int 1), .lit (.int 2)]
    , .prim .intEdiv [.lit (.int 5), .lit (.int 0)]
    , .prim .intEmod [.lit (.int 5), .lit (.int (-2))]
    , .prim .intAdd [.letE "x" (.lit (.int 1)) (.var "x"), .var "x"]
    , .letE "x" (.lit (.int 9))
        (.prim .intAdd [.letE "x" (.lit (.int 1)) (.var "x"), .var "x"])
    , .letE "x" (.lit (.int 10))
        (.prim .intAdd
          [ .letE "y" (.letE "x" (.lit (.int 3)) (.prim .intAdd [.var "x", .lit (.int 1)]))
              (.prim .intMul [.var "y", .lit (.int 2)])
          , .var "x" ])
    ]
  let rejectedOk := rejectedExprs.all fun e =>
    (RubyLeanBridge.ScalarBool.embedPureCore? 32 e).isNone
  acceptedOk && rejectedOk

end ScalarBoolSmoke

#eval rubyCoreIntegerAddSmoke
#eval rubyCoreIntegerSubMulSmoke
#eval rubyCoreIntegerNegSmoke
#eval rubyCoreIntegerNegAddSmoke
#eval integerExpressionTreeSmoke
#eval integerBinaryChainSmoke
#eval RubyLeanBridge.bootedIntegerPlusReady
#eval integerRemainderBoundsSmoke
#eval scalarBoolComparisonSmoke
#eval scalarBoolShortCircuitAndIteSmoke
#eval scalarBoolLetAndDivModSmoke
#eval embedPureCoreBoundarySmoke

open Lean in
#eval show MetaM Unit from do
  /- Select by defining module root rather than a manually maintained name list:
     any theorem added to `RubyLeanBridge` or `RubyLeanBridge.ScalarBool` is audited. -/
  let env ← getEnv
  let bridgeRoot := `RubyLeanBridge
  let requiredModules := [`RubyLeanBridge, `RubyLeanBridge.ScalarBool]
  let mut audited : Array Name := #[]
  let mut perModuleCounts : List (Name × Nat) := requiredModules.map (·, 0)
  for (name, info) in env.constants.toList do
    let definingModule := (env.getModuleIdxFor? name).map fun index =>
      env.header.moduleNames[index.toNat]!
    if definingModule.map Name.getRoot == some bridgeRoot then
      if let .thmInfo _ := info then
        audited := audited.push name
        if let some modName := definingModule then
          perModuleCounts := perModuleCounts.map fun (m, c) =>
            if m == modName then (m, c + 1) else (m, c)
  for (modName, count) in perModuleCounts do
    unless count > 0 do
      throwError s!"{modName} contains no theorem declarations to audit"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in audited do
    let used ← collectAxioms theoremName
    let disallowed := used.toList.filter fun axiomName => !allowed.contains axiomName
    unless disallowed.isEmpty do
      throwError s!"{theoremName} uses disallowed axioms: {disallowed}"
  IO.println s!"Audited all {audited.size} RubyLeanBridge theorem declarations across {perModuleCounts} against the standard-axiom allowlist"
