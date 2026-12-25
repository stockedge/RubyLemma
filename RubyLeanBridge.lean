import LeanRuby.CoreToRuby.Proofs
import RubyCore.Syntax
import RubyCore.Heap
import RubyCore.Machine
import RubyCore.Interp
import RubyCore.Booted
import RubyCore.Obs
import RubyCore.Builtins.Numerics
import RubyLeanBridge.ScalarBool

/-!
# Ruby execution-semantics bridge

The semantic source and target are now available in one Lean build. The existing
transpiler theorem is a Core-to-generated-Ruby simulation; this module connects
its static IR to the executable CESK Ruby model for an explicitly limited
integer subset. The RubyCore initialization path uses ruby-lean's generated
booted heap. This is not a claim about arbitrary Ruby syntax or arbitrary
monkey-patched Integer methods.
-/

namespace RubyLeanBridge

open LeanRuby.CoreToRuby
open RubyCore

abbrev StaticExpr := LeanRuby.CoreToRuby.Expr
abbrev StaticProgram := LeanRuby.CoreToRuby.Prog
abbrev DynamicExpr := RubyCore.Expr
abbrev DynamicMachine := RubyCore.Machine
abbrev DynamicResult := RubyCore.Interp.RunResult

/-- Closed integer expression trees for stating recursive compiler/runtime
properties independently of a particular nesting depth. -/
inductive IntExpr where
  | lit (value : Int)
  | neg (operand : IntExpr)
  | add (left right : IntExpr)
  | sub (left right : IntExpr)
  | mul (left right : IntExpr)
  | divPositive (numerator : IntExpr) (divisor : Nat)
  | modPositive (numerator : IntExpr) (divisor : Nat)
  deriving Repr, DecidableEq

/-- The binary Integer methods included in the verified CESK subset. -/
inductive IntBinaryOp where
  | add
  | sub
  | mul
  deriving Repr, DecidableEq

namespace IntBinaryOp

def methodName : IntBinaryOp → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"

def apply : IntBinaryOp → Int → Int → Int
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

def expr : IntBinaryOp → IntExpr → IntExpr → IntExpr
  | .add => .add
  | .sub => .sub
  | .mul => .mul

end IntBinaryOp

abbrev IntBinaryFrame := IntBinaryOp × Int

def intBinaryFrameKont (frame : IntBinaryFrame) : RubyCore.Kont :=
  .recvK frame.1.methodName [.int frame.2] .none .explicit

/-- A left-associated chain is stored outermost-first. CESK descends through
the chain and later consumes the corresponding receiver frames in reverse. -/
def intBinaryChainExpr (base : Int) : List IntBinaryFrame → DynamicExpr
  | [] => .int base
  | frame :: rest =>
      .send (some (intBinaryChainExpr base rest)) frame.1.methodName
        [.int frame.2] none

/-- The same finite chain represented in the compiler's static integer IR.
The frame list is outermost-first, matching `intBinaryChainExpr`. -/
def intBinaryChainTree (base : Int) : List IntBinaryFrame → IntExpr
  | [] => .lit base
  | (op, rhs) :: rest =>
      op.expr (intBinaryChainTree base rest) (.lit rhs)

def intNegFrameKont : RubyCore.Kont :=
  .recvK "-@" [] .none .explicit

def intNegChainExpr (base : Int) : Nat → DynamicExpr
  | 0 => .int base
  | depth + 1 => .send (some (intNegChainExpr base depth)) "-@" [] none

def intNegChainTree (base : Int) : Nat → IntExpr
  | 0 => .lit base
  | depth + 1 => .neg (intNegChainTree base depth)

def intNegChainValue : Nat → Int → Int
  | 0, value => value
  | depth + 1, value => intNegChainValue depth (-value)

/-- Apply receiver frames from the top of the CESK stack to the bottom. -/
def intBinaryFramesValue : List IntBinaryFrame → Int → Int
  | [], value => value
  | frame :: rest, value =>
      intBinaryFramesValue rest (frame.1.apply value frame.2)

theorem intBinaryFramesValue_append_one (frames : List IntBinaryFrame)
    (frame : IntBinaryFrame) (value : Int) :
    intBinaryFramesValue (frames ++ [frame]) value =
      frame.1.apply (intBinaryFramesValue frames value) frame.2 := by
  induction frames generalizing value with
  | nil => rfl
  | cons head rest ih =>
      rcases head with ⟨op, rhs⟩
      simp only [List.cons_append, intBinaryFramesValue]
      exact ih (op.apply value rhs)

def intBinaryUpdateControl (m : DynamicMachine) (ctl : RubyCore.Ctl)
    (kont : List RubyCore.Kont) : DynamicMachine :=
  { m with ctl := ctl, kont := kont }

@[simp] theorem intBinaryChainExpr_ne_self (base : Int)
    (frames : List IntBinaryFrame) :
    intBinaryChainExpr base frames ≠ .self' := by
  cases frames <;> simp [intBinaryChainExpr]

@[simp] theorem intNegChainExpr_ne_self (base : Int) (depth : Nat) :
    intNegChainExpr base depth ≠ .self' := by
  cases depth <;> simp [intNegChainExpr]

namespace IntExpr

def value : IntExpr → Int
  | .lit n => n
  | .neg x => -x.value
  | .add x y => x.value + y.value
  | .sub x y => x.value - y.value
  | .mul x y => x.value * y.value
  | .divPositive x divisor => Int.ediv x.value (Int.ofNat divisor + 1)
  | .modPositive x divisor => Int.emod x.value (Int.ofNat divisor + 1)

/-- Maximum primitive depth. Each primitive evaluator consumes one unit of fuel. -/
def height : IntExpr → Nat
  | .lit _ => 1
  | .neg x => x.height + 1
  | .add x y | .sub x y | .mul x y => max x.height y.height + 1
  | .divPositive x _ => x.height + 1
  | .modPositive x _ => x.height + 1

/-- Number of CESK transitions needed to reach the value of a closed integer
tree without consuming the continuation below the expression. -/
def ceskCost : IntExpr → Nat
  | .lit _ => 1
  | .neg x => x.ceskCost + 2
  | .add x y | .sub x y | .mul x y => x.ceskCost + y.ceskCost + 3
  | .divPositive x _ => x.ceskCost + 4
  | .modPositive x _ => x.ceskCost + 4

def toStatic : IntExpr → StaticExpr
  | .lit n => .lit (.int n)
  | .neg x => .prim .intNeg [x.toStatic]
  | .add x y => .prim .intAdd [x.toStatic, y.toStatic]
  | .sub x y => .prim .intSub [x.toStatic, y.toStatic]
  | .mul x y => .prim .intMul [x.toStatic, y.toStatic]
  | .divPositive x divisor =>
      .prim .intEdiv [x.toStatic, .lit (.int (Int.ofNat divisor + 1))]
  | .modPositive x divisor =>
      .prim .intEmod [x.toStatic, .lit (.int (Int.ofNat divisor + 1))]

def toRubyCore : IntExpr → DynamicExpr
  | .lit n => .int n
  | .neg x => .send (some x.toRubyCore) "-@" [] none
  | .add x y => .send (some x.toRubyCore) "+" [y.toRubyCore] none
  | .sub x y => .send (some x.toRubyCore) "-" [y.toRubyCore] none
  | .mul x y => .send (some x.toRubyCore) "*" [y.toRubyCore] none
  | .divPositive x divisor =>
      .send (some x.toRubyCore) "/" [.int (Int.ofNat divisor + 1)] none
  | .modPositive x divisor =>
      .send (some x.toRubyCore) "%" [.int (Int.ofNat divisor + 1)] none

end IntExpr

@[simp] theorem intExpr_toRubyCore_ne_self (expr : IntExpr) :
    expr.toRubyCore ≠ RubyCore.Expr.self' := by
  cases expr <;> simp [IntExpr.toRubyCore]

@[simp] theorem intExpr_startArgs_single (m : DynamicMachine)
    (recv : RubyCore.Value) (site : RubyCore.SendSite) (name : String)
    (expr : IntExpr) (pblk : RubyCore.PendingBlk) :
    RubyCore.Interp.startArgs m recv site name [] [expr.toRubyCore] pblk =
      .next (RubyCore.Interp.withKont m (.eval expr.toRubyCore)
        (.argsK recv site name [] [] pblk)) := by
  cases expr <;> rfl

/-- Integer literals in the compiler IR, embedded in RubyCore's syntax. -/
def embedInt : StaticExpr → Option DynamicExpr
  | .lit (.int n) => some (.int n)
  | .prim .intNeg [x] => do
      let x ← embedInt x
      pure (.send (some x) "-@" [] none)
  | .prim .intAdd [x, y] => do
      let x ← embedInt x
      let y ← embedInt y
      pure (.send (some x) "+" [y] none)
  | .prim .intSub [x, y] => do
      let x ← embedInt x
      let y ← embedInt y
      pure (.send (some x) "-" [y] none)
  | .prim .intMul [x, y] => do
      let x ← embedInt x
      let y ← embedInt y
      pure (.send (some x) "*" [y] none)
  | .prim .intEdiv [x, .lit (.int divisor)] => do
      let x ← embedInt x
      if 0 < divisor then
        pure (.send (some x) "/" [.int divisor] none)
      else
        none
  | .prim .intEmod [x, .lit (.int divisor)] => do
      let x ← embedInt x
      if 0 < divisor then
        pure (.send (some x) "%" [.int divisor] none)
      else
        none
  | _ => none

/-- Initial machine for one embedded program on the pinned ruby-lean prelude. -/
def initialMachine (program : DynamicExpr) : Except String DynamicMachine :=
  RubyCore.Prelude.initOnBooted program

/-- The static evaluator and the dynamic machine agree on integer literal
embeddings. The theorem is currently stated for the static IR evaluation; a
CESK observation theorem remains open pending an invariant that excludes
Integer monkey-patching and relates fuel/heap observations. -/
theorem embedInt_literal_sound (n : Int) :
    embedInt (.lit (.int n)) = some (.int n) := rfl

/-- Every closed integer expression tree has a structurally matching RubyCore
AST embedding; no operation is silently omitted from this integer language. -/
theorem embedInt_integer_tree (e : IntExpr) :
    embedInt e.toStatic = some e.toRubyCore := by
  induction e with
  | lit n => rfl
  | neg e ih => simp [IntExpr.toStatic, IntExpr.toRubyCore, embedInt, ih]
  | add e₁ e₂ ih₁ ih₂ =>
      simp [IntExpr.toStatic, IntExpr.toRubyCore, embedInt, ih₁, ih₂]
  | sub e₁ e₂ ih₁ ih₂ =>
      simp [IntExpr.toStatic, IntExpr.toRubyCore, embedInt, ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ =>
      simp [IntExpr.toStatic, IntExpr.toRubyCore, embedInt, ih₁, ih₂]
  | divPositive e divisor ih =>
      simp [IntExpr.toStatic, IntExpr.toRubyCore, embedInt, ih]
  | modPositive e divisor ih =>
      simp [IntExpr.toStatic, IntExpr.toRubyCore, embedInt, ih]

/-- Core evaluates every well-formed closed integer tree once supplied fuel at
least its maximum primitive depth. -/
theorem intExpr_evalCore_of_height (e : IntExpr) :
    ∀ fuel, e.height ≤ fuel →
      evalCore {} fuel [] e.toStatic = .ok (.int e.value) := by
  induction e with
  | lit n =>
      intro fuel hfuel
      cases fuel with
      | zero => simp [IntExpr.height] at hfuel
      | succ fuel =>
          change Semantics.eval coreSemantics {} (fuel + 1) [] (.lit (.int n)) = _
          simp [Semantics.eval, coreSemantics, IntExpr.value, evalLit]
  | neg e ih =>
      intro fuel hfuel
      cases fuel with
      | zero => simp [IntExpr.height] at hfuel
      | succ fuel =>
          have hchild : e.height ≤ fuel := by
            simp only [IntExpr.height] at hfuel
            omega
          have hchildCore : Semantics.eval coreSemantics {} fuel [] e.toStatic =
              .ok (.int e.value) := ih fuel hchild
          have hargs : Semantics.evalList coreSemantics {} fuel [] [e.toStatic] =
              .ok [.int e.value] := by
            simp only [Semantics.evalList]
            rw [hchildCore]
            rfl
          change Semantics.eval coreSemantics {} (fuel + 1) []
            (.prim .intNeg [e.toStatic]) = _
          simp only [Semantics.eval]
          rw [hargs]
          rfl
  | add left right ihLeft ihRight =>
      intro fuel hfuel
      cases fuel with
      | zero => simp [IntExpr.height] at hfuel
      | succ fuel =>
          have hmax : max left.height right.height ≤ fuel := by
            simp only [IntExpr.height] at hfuel
            omega
          have hleftFuel : left.height ≤ fuel :=
            Nat.le_trans (Nat.le_max_left _ _) hmax
          have hrightFuel : right.height ≤ fuel :=
            Nat.le_trans (Nat.le_max_right _ _) hmax
          have hleft : Semantics.eval coreSemantics {} fuel [] left.toStatic =
              .ok (.int left.value) := ihLeft fuel hleftFuel
          have hright : Semantics.eval coreSemantics {} fuel [] right.toStatic =
              .ok (.int right.value) := ihRight fuel hrightFuel
          have hargs : Semantics.evalList coreSemantics {} fuel []
              [left.toStatic, right.toStatic] =
              .ok [.int left.value, .int right.value] := by
            simp only [Semantics.evalList]
            rw [hleft, hright]
            rfl
          change Semantics.eval coreSemantics {} (fuel + 1) []
            (.prim .intAdd [left.toStatic, right.toStatic]) = _
          simp only [Semantics.eval]
          rw [hargs]
          change evalPrim .intAdd [.int left.value, .int right.value] = _
          rfl
  | sub left right ihLeft ihRight =>
      intro fuel hfuel
      cases fuel with
      | zero => simp [IntExpr.height] at hfuel
      | succ fuel =>
          have hmax : max left.height right.height ≤ fuel := by
            simp only [IntExpr.height] at hfuel
            omega
          have hleftFuel : left.height ≤ fuel :=
            Nat.le_trans (Nat.le_max_left _ _) hmax
          have hrightFuel : right.height ≤ fuel :=
            Nat.le_trans (Nat.le_max_right _ _) hmax
          have hleft : Semantics.eval coreSemantics {} fuel [] left.toStatic =
              .ok (.int left.value) := ihLeft fuel hleftFuel
          have hright : Semantics.eval coreSemantics {} fuel [] right.toStatic =
              .ok (.int right.value) := ihRight fuel hrightFuel
          have hargs : Semantics.evalList coreSemantics {} fuel []
              [left.toStatic, right.toStatic] =
              .ok [.int left.value, .int right.value] := by
            simp only [Semantics.evalList]
            rw [hleft, hright]
            rfl
          change Semantics.eval coreSemantics {} (fuel + 1) []
            (.prim .intSub [left.toStatic, right.toStatic]) = _
          simp only [Semantics.eval]
          rw [hargs]
          change evalPrim .intSub [.int left.value, .int right.value] = _
          rfl
  | mul left right ihLeft ihRight =>
      intro fuel hfuel
      cases fuel with
      | zero => simp [IntExpr.height] at hfuel
      | succ fuel =>
          have hmax : max left.height right.height ≤ fuel := by
            simp only [IntExpr.height] at hfuel
            omega
          have hleftFuel : left.height ≤ fuel :=
            Nat.le_trans (Nat.le_max_left _ _) hmax
          have hrightFuel : right.height ≤ fuel :=
            Nat.le_trans (Nat.le_max_right _ _) hmax
          have hleft : Semantics.eval coreSemantics {} fuel [] left.toStatic =
              .ok (.int left.value) := ihLeft fuel hleftFuel
          have hright : Semantics.eval coreSemantics {} fuel [] right.toStatic =
              .ok (.int right.value) := ihRight fuel hrightFuel
          have hargs : Semantics.evalList coreSemantics {} fuel []
              [left.toStatic, right.toStatic] =
              .ok [.int left.value, .int right.value] := by
            simp only [Semantics.evalList]
            rw [hleft, hright]
            rfl
          change Semantics.eval coreSemantics {} (fuel + 1) []
            (.prim .intMul [left.toStatic, right.toStatic]) = _
          simp only [Semantics.eval]
          rw [hargs]
          change evalPrim .intMul [.int left.value, .int right.value] = _
          rfl
  | divPositive numerator divisor ih =>
      intro fuel hfuel
      cases fuel with
      | zero => simp [IntExpr.height] at hfuel
      | succ fuel =>
          have hnumeratorFuel : numerator.height ≤ fuel := by
            simp only [IntExpr.height] at hfuel
            omega
          have hnumerator : Semantics.eval coreSemantics {} fuel [] numerator.toStatic =
              .ok (.int numerator.value) := ih fuel hnumeratorFuel
          have hdenominator : Semantics.eval coreSemantics {} fuel []
              (.lit (.int (Int.ofNat (Nat.succ divisor)))) =
              .ok (.int (Int.ofNat (Nat.succ divisor))) := by
            cases fuel with
            | zero =>
                have hpositive : 0 < numerator.height := by
                  cases numerator <;> simp [IntExpr.height]
                omega
            | succ fuel => simp [Semantics.eval, coreSemantics, evalLit]
          have hargs : Semantics.evalList coreSemantics {} fuel []
              [numerator.toStatic, .lit (.int (Int.ofNat (Nat.succ divisor)))] =
              .ok [.int numerator.value, .int (Int.ofNat (Nat.succ divisor))] := by
            simp only [Semantics.evalList]
            rw [hnumerator, hdenominator]
            rfl
          change Semantics.eval coreSemantics {} (fuel + 1) []
            (.prim .intEdiv [numerator.toStatic,
              .lit (.int (Int.ofNat (Nat.succ divisor)))]) = _
          simp only [Semantics.eval]
          rw [hargs]
          change evalPrim .intEdiv [.int numerator.value, .int (Int.ofNat (Nat.succ divisor))] = _
          rfl

  | modPositive numerator divisor ih =>
      intro fuel hfuel
      cases fuel with
      | zero => simp [IntExpr.height] at hfuel
      | succ fuel =>
          have hnumeratorFuel : numerator.height ≤ fuel := by
            simp only [IntExpr.height] at hfuel
            omega
          have hnumerator : Semantics.eval coreSemantics {} fuel [] numerator.toStatic =
              .ok (.int numerator.value) := ih fuel hnumeratorFuel
          have hdenominator : Semantics.eval coreSemantics {} fuel []
              (.lit (.int (Int.ofNat (Nat.succ divisor)))) =
              .ok (.int (Int.ofNat (Nat.succ divisor))) := by
            cases fuel with
            | zero =>
                have hpositive : 0 < numerator.height := by
                  cases numerator <;> simp [IntExpr.height]
                omega
            | succ fuel => simp [Semantics.eval, coreSemantics, evalLit]
          have hargs : Semantics.evalList coreSemantics {} fuel []
              [numerator.toStatic, .lit (.int (Int.ofNat (Nat.succ divisor)))] =
              .ok [.int numerator.value, .int (Int.ofNat (Nat.succ divisor))] := by
            simp only [Semantics.evalList]
            rw [hnumerator, hdenominator]
            rfl
          change Semantics.eval coreSemantics {} (fuel + 1) []
            (.prim .intEmod [numerator.toStatic,
              .lit (.int (Int.ofNat (Nat.succ divisor)))]) = _
          simp only [Semantics.eval]
          rw [hargs]
          change evalPrim .intEmod [.int numerator.value, .int (Int.ofNat (Nat.succ divisor))] = _
          rfl

/-- The compiler's generic expression simulation transports the integer-tree
evaluation theorem to its generated Ruby AST for the same fuel bound. -/
theorem intExpr_evalRuby_of_height (e : IntExpr) (fuel : Nat)
    (hfuel : e.height ≤ fuel) :
    evalRuby {} fuel [] (compileExpr e.toStatic) = .ok (.int e.value) := by
  have hCore := intExpr_evalCore_of_height e fuel hfuel
  have hRuby := compileExpr_sound {} fuel [] e.toStatic (.int e.value) hCore
  simpa [compileProg, Program.map, compileEnv, mapEnv, compileVal] using hRuby

/-- A RubyCore machine on the generated booted heap with one integer literal. -/
def intLiteralMachine (n : Int) : DynamicMachine :=
  RubyCore.Machine.initOn RubyCore.Booted.heap (.int n)

/-- CESK execution preserves an integer literal exactly. This does not dispatch
any method, so it is valid regardless of Integer monkey-patches in the heap. -/
theorem rubyCore_runs_integer_literal (n : Int) :
    RubyCore.Interp.run 2 (intLiteralMachine n) =
      .value (.int n) { intLiteralMachine n with ctl := .value (.int n) } := by
  rfl

/-- On the matching static input, the Core evaluator and the RubyCore machine
both return the same integer value. -/
theorem core_rubyModel_and_cesK_integer_literal_agree (n : Int) :
    evalCore {} 1 [] (.lit (.int n)) = .ok (.int n) ∧
    evalRuby (compileProg {}) 1 [] (compileExpr (.lit (.int n))) = .ok (.int n) ∧
    RubyCore.Interp.run 2 (intLiteralMachine n) =
      .value (.int n) { intLiteralMachine n with ctl := .value (.int n) } := by
  have hCore : evalCore {} 1 [] (.lit (.int n)) = .ok (.int n) := by
    simp [evalCore, coreSemantics, Semantics.eval, evalLit]
  refine ⟨hCore, ?_, rubyCore_runs_integer_literal n⟩
  simpa [compileEnv, mapEnv, compileVal] using
    (LeanRuby.CoreToRuby.compileExpr_sound {} 1 [] (.lit (.int n)) (.int n) hCore)

/-- The integer-add primitive agrees across the static evaluator, generated
Ruby evaluator, and ruby-lean's native Integer#+ rule. Later CESK theorems
establish generated boot-heap method lookup and full small-step execution. -/
theorem integer_add_object_dispatch (m : DynamicMachine) (x y : Int) :
    RubyCore.Builtins.runObjects "Integer#+" (.int x) [.int y] m =
      RubyCore.Builtins.runNumerics "Integer#+" (.int x) [.int y] m := by
  rfl

theorem integer_add_builtin_semantics (m : DynamicMachine) (x y : Int) :
    RubyCore.Builtins.runObjects "Integer#+" (.int x) [.int y] m =
      .ok (.int (x + y)) m := by
  rw [integer_add_object_dispatch]
  simp [RubyCore.Builtins.runNumerics, RubyCore.Builtins.binArg,
    RubyCore.Builtins.numBin, RubyCore.Builtins.num?]

@[simp] theorem integer_add_not_zero_arg_builtin :
    !(RubyCore.Builtins.zeroArgBids.contains "Integer#+") := by decide

@[simp] theorem integer_add_not_dup_builtin :
    !(RubyCore.Builtins.dupBids.contains "Integer#+") := by decide

@[simp] theorem integer_add_not_clone_builtin :
    !(RubyCore.Builtins.cloneBids.contains "Integer#+") := by decide

/-- For integer operands the safety gates in Builtins.run are inert, and the
class-specific dispatcher reaches the proved Integer#+ implementation. -/
theorem integer_add_builtin_run (m : DynamicMachine) (x y : Int) :
    RubyCore.Builtins.run "Integer#+" (.int x) [.int y] m =
      .ok (.int (x + y)) m := by
  unfold RubyCore.Builtins.run
  simp only [RubyCore.Builtins.unrepresentableByteStr, RubyCore.Builtins.strPayload?,
    RubyCore.Builtins.complexEqualityImpure, Bool.false_eq_true, List.any_cons,
    List.any_nil, Bool.and_false, Bool.false_and, Bool.or_false, ↓reduceIte,
    RubyCore.Builtins.zeroArgBids, RubyCore.Builtins.dupBids, RubyCore.Builtins.cloneBids]
  rw [integer_add_builtin_semantics]
  simp

/-- Integer subtraction reaches the same complete builtin safety and dispatch
pipeline as addition for integer operands. -/
theorem integer_sub_builtin_run (m : DynamicMachine) (x y : Int) :
    RubyCore.Builtins.run "Integer#-" (.int x) [.int y] m =
      .ok (.int (x - y)) m := by
  unfold RubyCore.Builtins.run
  simp only [RubyCore.Builtins.unrepresentableByteStr, RubyCore.Builtins.strPayload?,
    RubyCore.Builtins.complexEqualityImpure, Bool.false_eq_true, List.any_cons,
    List.any_nil, Bool.and_false, Bool.false_and, Bool.or_false, ↓reduceIte,
    RubyCore.Builtins.zeroArgBids, RubyCore.Builtins.dupBids, RubyCore.Builtins.cloneBids]
  simp [RubyCore.Builtins.runObjects, RubyCore.Builtins.runNumerics,
    RubyCore.Builtins.binArg, RubyCore.Builtins.numBin, RubyCore.Builtins.num?]

/-- Integer multiplication reaches the complete builtin safety and dispatch
pipeline for integer operands. -/
theorem integer_mul_builtin_run (m : DynamicMachine) (x y : Int) :
    RubyCore.Builtins.run "Integer#*" (.int x) [.int y] m =
      .ok (.int (x * y)) m := by
  unfold RubyCore.Builtins.run
  simp only [RubyCore.Builtins.unrepresentableByteStr, RubyCore.Builtins.strPayload?,
    RubyCore.Builtins.complexEqualityImpure, Bool.false_eq_true, List.any_cons,
    List.any_nil, Bool.and_false, Bool.false_and, Bool.or_false, ↓reduceIte,
    RubyCore.Builtins.zeroArgBids, RubyCore.Builtins.dupBids, RubyCore.Builtins.cloneBids]
  simp [RubyCore.Builtins.runObjects, RubyCore.Builtins.runNumerics,
    RubyCore.Builtins.binArg, RubyCore.Builtins.numBin, RubyCore.Builtins.num?]

/-- RubyCore's Integer#/ rule agrees with Ruby floor division when the
integer argument is nonzero. Rational and Float coercion paths are excluded
by the exact receiver and argument constructors. -/
theorem integer_div_builtin_run (m : DynamicMachine) (x y : Int)
    (hy : y ≠ 0) :
    RubyCore.Builtins.run "Integer#/" (.int x) [.int y] m =
      .ok (.int (Int.fdiv x y)) m := by
  unfold RubyCore.Builtins.run
  simp only [RubyCore.Builtins.unrepresentableByteStr, RubyCore.Builtins.strPayload?,
    RubyCore.Builtins.complexEqualityImpure, Bool.false_eq_true, List.any_cons,
    List.any_nil, Bool.and_false, Bool.false_and, Bool.or_false, ↓reduceIte,
    RubyCore.Builtins.zeroArgBids, RubyCore.Builtins.dupBids, RubyCore.Builtins.cloneBids]
  simp [RubyCore.Builtins.runObjects, RubyCore.Builtins.runNumerics,
    RubyCore.Builtins.binArg, RubyCore.Builtins.numBin, RubyCore.Builtins.num?,
    RubyCore.rationalPayload?, hy]

/-- RubyCore's Integer#% rule agrees with Ruby floor remainder when the
integer argument is nonzero. Rational and Float coercion paths are excluded
by the exact receiver and argument constructors. -/
theorem integer_mod_builtin_run (m : DynamicMachine) (x y : Int)
    (hy : y ≠ 0) :
    RubyCore.Builtins.run "Integer#%" (.int x) [.int y] m =
      .ok (.int (Int.fmod x y)) m := by
  unfold RubyCore.Builtins.run
  simp only [RubyCore.Builtins.unrepresentableByteStr, RubyCore.Builtins.strPayload?,
    RubyCore.Builtins.complexEqualityImpure, Bool.false_eq_true, List.any_cons,
    List.any_nil, Bool.and_false, Bool.false_and, Bool.or_false, ↓reduceIte,
    RubyCore.Builtins.zeroArgBids, RubyCore.Builtins.dupBids, RubyCore.Builtins.cloneBids]
  simp [RubyCore.Builtins.runObjects, RubyCore.Builtins.runNumerics,
    RubyCore.Builtins.binArg, RubyCore.Builtins.numBin, RubyCore.Builtins.num?,
    RubyCore.rationalPayload?, hy]

/-- RubyCore's native Integer unary-negation rule agrees with Lean's integer
negation for every value. -/
theorem integer_neg_builtin_run (m : DynamicMachine) (x : Int) :
    RubyCore.Builtins.run "Integer#-@" (.int x) [] m =
      .ok (.int (-x)) m := by
  unfold RubyCore.Builtins.run
  simp only [RubyCore.Builtins.unrepresentableByteStr,
    RubyCore.Builtins.strPayload?, RubyCore.Builtins.complexEqualityImpure,
    Bool.false_eq_true, List.any_cons, List.any_nil, Bool.and_false,
    Bool.false_and, Bool.or_false, ↓reduceIte,
    RubyCore.Builtins.zeroArgBids, RubyCore.Builtins.dupBids,
    RubyCore.Builtins.cloneBids]
  simp [RubyCore.Builtins.runObjects, RubyCore.Builtins.runNumerics]

/-- Runtime guard bundle for a numeric Integer method in the generated boot
heap. The operator spelling and RubyCore builtin ID stay explicit so this
check cannot silently claim support for an unlisted method. -/
def bootedIntegerBinaryReady (op bid : String) : Bool :=
  let heap := RubyCore.Booted.heap
  let machine := RubyCore.Machine.initOn heap (.nil)
  match RubyCore.lookup heap (.int 0) op with
  | none => false
  | some (owner, method) =>
      owner == RubyCore.Boot.integerId &&
      method.builtin == some bid &&
      !method.undefined &&
      (RubyCore.Interp.crubyResolvedShadow heap
        (if method.fromPrelude then [] else
          (RubyCore.ancestors heap (RubyCore.classOf heap (.int 0))).takeWhile
            (· != RubyCore.Boot.integerId)) op method).isNone &&
      (RubyCore.Interp.visError? machine (.int 0) .explicit method op).isNone &&
      (RubyCore.Builtins.deferTwin? heap bid (.int 0) [.int 0]).isNone

theorem booted_integer_minus_ready :
    bootedIntegerBinaryReady "-" "Integer#-" = true := by decide

theorem booted_integer_mul_ready :
    bootedIntegerBinaryReady "*" "Integer#*" = true := by decide

/-- The generated boot heap's zero-argument Integer#-@ entry passes lookup,
shadowing, visibility, and builtin-deferral checks. -/
def bootedIntegerNegReady : Bool :=
  let heap := RubyCore.Booted.heap
  let machine := RubyCore.Machine.initOn heap (.nil)
  match RubyCore.lookup heap (.int 0) "-@" with
  | none => false
  | some (owner, method) =>
      owner == RubyCore.Boot.integerId &&
      method.builtin == some "Integer#-@" &&
      !method.undefined &&
      (RubyCore.Interp.crubyResolvedShadow heap
        (if method.fromPrelude then [] else
          (RubyCore.ancestors heap (RubyCore.classOf heap (.int 0))).takeWhile
            (· != RubyCore.Boot.integerId)) "-@" method).isNone &&
      (RubyCore.Interp.visError? machine (.int 0) .explicit method "-@").isNone &&
      (RubyCore.Builtins.deferTwin? heap "Integer#-@" (.int 0) []).isNone

theorem booted_integer_neg_ready : bootedIntegerNegReady = true := by decide

/-- Integer operands never trigger a prelude-twin deferral for `Integer#-` or
`Integer#*`, independently of values and heap contents. -/
theorem integer_sub_mul_never_defer (h : RubyCore.Heap) (x y : Int) :
    RubyCore.Builtins.deferTwin? h "Integer#-" (.int x) [.int y] = none ∧
    RubyCore.Builtins.deferTwin? h "Integer#*" (.int x) [.int y] = none := by
  constructor <;> cases y <;>
    simp [RubyCore.Builtins.deferTwin?, RubyCore.Builtins.reprDefer?,
      RubyCore.Builtins.coerceDefer?, RubyCore.Builtins.toAryDefer?,
      RubyCore.Builtins.strCmpDefer?, RubyCore.Builtins.strCmpTwin?,
      RubyCore.Builtins.num?, RubyCore.nativeReal, RubyCore.rationalPayload?,
      RubyCore.complexPayload?]

/-- Integer#/ with integer operands never defers to a prelude coercion twin. -/
theorem integer_div_never_defers (h : RubyCore.Heap) (x y : Int) :
    RubyCore.Builtins.deferTwin? h "Integer#/" (.int x) [.int y] = none := by
  cases y <;> simp [RubyCore.Builtins.deferTwin?, RubyCore.Builtins.reprDefer?,
    RubyCore.Builtins.coerceDefer?, RubyCore.Builtins.toAryDefer?,
    RubyCore.Builtins.strCmpDefer?, RubyCore.Builtins.strCmpTwin?,
    RubyCore.Builtins.num?, RubyCore.nativeReal, RubyCore.rationalPayload?,
    RubyCore.complexPayload?]

/-- Integer#% with integer operands never defers to a prelude coercion twin. -/
theorem integer_mod_never_defers (h : RubyCore.Heap) (x y : Int) :
    RubyCore.Builtins.deferTwin? h "Integer#%" (.int x) [.int y] = none := by
  cases y <;> simp [RubyCore.Builtins.deferTwin?, RubyCore.Builtins.reprDefer?,
    RubyCore.Builtins.coerceDefer?, RubyCore.Builtins.toAryDefer?,
    RubyCore.Builtins.strCmpDefer?, RubyCore.Builtins.strCmpTwin?,
    RubyCore.Builtins.num?, RubyCore.nativeReal, RubyCore.rationalPayload?,
    RubyCore.complexPayload?]

/-- The unmodified generated boot heap resolves Integer#+ to its public native
implementation and satisfies CESK's shadow, visibility, and deferral guards. -/
def bootedIntegerPlusReady : Bool :=
  let heap := RubyCore.Booted.heap
  let machine := RubyCore.Machine.initOn heap (.nil)
  match RubyCore.lookup heap (.int 0) "+" with
  | none => false
  | some (owner, method) =>
      owner == RubyCore.Boot.integerId &&
      method.builtin == some "Integer#+" &&
      !method.undefined &&
      (RubyCore.Interp.crubyResolvedShadow heap
        (if method.fromPrelude then [] else
          (RubyCore.ancestors heap (RubyCore.classOf heap (.int 0))).takeWhile
            (· != RubyCore.Boot.integerId)) "+" method).isNone &&
      (RubyCore.Interp.visError? machine (.int 0) .explicit method "+").isNone &&
      (RubyCore.Builtins.deferTwin? heap "Integer#+" (.int 0) [.int 0]).isNone

theorem booted_integer_plus_ready : bootedIntegerPlusReady = true := by
  decide

/-- Integer method lookup on the generated boot heap depends on the integer's
class, not its numeric payload. -/
theorem booted_integer_plus_lookup_irrel (x : Int) :
    RubyCore.lookup RubyCore.Booted.heap (.int x) "+" =
      RubyCore.lookup RubyCore.Booted.heap (.int 0) "+" := by
  rfl

/-- The shadow-check chain is likewise independent of the Integer payload. -/
theorem booted_integer_plus_shadow_chain_irrel (x : Int) (md : RubyCore.MethodDef) :
    (if md.fromPrelude then [] else
      (RubyCore.ancestors RubyCore.Booted.heap
        (RubyCore.classOf RubyCore.Booted.heap (.int x))).takeWhile
        (· != RubyCore.Boot.integerId)) =
    (if md.fromPrelude then [] else
      (RubyCore.ancestors RubyCore.Booted.heap
        (RubyCore.classOf RubyCore.Booted.heap (.int 0))).takeWhile
        (· != RubyCore.Boot.integerId)) := by
  rfl

/-- Once explicit dispatch is visible for one receiver, changing the receiver
does not turn the same method entry into a visibility error. Protected access
depends on the caller's self; private access cannot satisfy the premise. -/
theorem visible_receiver_irrel (m : DynamicMachine) (md : RubyCore.MethodDef)
    (v w : RubyCore.Value) (name : String)
    (hvisible : RubyCore.Interp.visError? m v .explicit md name = none) :
    RubyCore.Interp.visError? m w .explicit md name = none := by
  cases hv : md.visibility
  · simp [RubyCore.Interp.visError?, hv]
  · simp [RubyCore.Interp.visError?, hv] at hvisible
  · simpa [RubyCore.Interp.visError?, hv] using hvisible

/-- Visibility checks are stable across machine states with the same heap and
caller self. Other machine fields do not participate in the rule. -/
theorem visible_machine_irrel (m n : DynamicMachine) (md : RubyCore.MethodDef)
    (v : RubyCore.Value) (name : String)
    (hheap : n.heap = m.heap)
    (hself : (RubyCore.Machine.currentFrame n).self =
      (RubyCore.Machine.currentFrame m).self)
    (hvisible : RubyCore.Interp.visError? m v .explicit md name = none) :
    RubyCore.Interp.visError? n v .explicit md name = none := by
  cases hv : md.visibility
  · simp [RubyCore.Interp.visError?, hv]
  · simp [RubyCore.Interp.visError?, hv] at hvisible
  · have hallowed : RubyCore.isA m.heap
        (RubyCore.Machine.currentFrame m).self md.owner = true := by
      simpa [RubyCore.Interp.visError?, hv] using hvisible
    simpa [RubyCore.Interp.visError?, hv, hheap, hself] using hallowed

/-- A concrete boot-table lookup at integer zero transports to every integer
payload because method lookup and ancestry depend only on the receiver class. -/
theorem booted_integer_binary_facts_from_zero (op : String)
    (md : RubyCore.MethodDef)
    (hlookup : RubyCore.lookup RubyCore.Booted.heap (.int 0) op =
      some (RubyCore.Boot.integerId, md))
    (hshadow : RubyCore.Interp.crubyResolvedShadow RubyCore.Booted.heap
      (if md.fromPrelude then [] else
        (RubyCore.ancestors RubyCore.Booted.heap
          (RubyCore.classOf RubyCore.Booted.heap (.int 0))).takeWhile
          (· != RubyCore.Boot.integerId)) op md = none)
    (hvisible : RubyCore.Interp.visError?
      (RubyCore.Machine.initOn RubyCore.Booted.heap (.nil))
      (.int 0) .explicit md op = none) (x : Int) :
    RubyCore.lookup RubyCore.Booted.heap (.int x) op =
      some (RubyCore.Boot.integerId, md) ∧
    RubyCore.Interp.crubyResolvedShadow RubyCore.Booted.heap
      (if md.fromPrelude then [] else
        (RubyCore.ancestors RubyCore.Booted.heap
          (RubyCore.classOf RubyCore.Booted.heap (.int x))).takeWhile
          (· != RubyCore.Boot.integerId)) op md = none ∧
    RubyCore.Interp.visError?
      (RubyCore.Machine.initOn RubyCore.Booted.heap (.nil))
      (.int x) .explicit md op = none := by
  have hlookupIrrel : RubyCore.lookup RubyCore.Booted.heap (.int x) op =
      RubyCore.lookup RubyCore.Booted.heap (.int 0) op := by rfl
  have hancestors : RubyCore.ancestors RubyCore.Booted.heap
      (RubyCore.classOf RubyCore.Booted.heap (.int x)) =
    RubyCore.ancestors RubyCore.Booted.heap
      (RubyCore.classOf RubyCore.Booted.heap (.int 0)) := by rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hlookupIrrel, hlookup]
  · rw [hancestors]
    exact hshadow
  · exact visible_receiver_irrel _ md (.int 0) (.int x) op hvisible

/-- The generated boot heap resolves `Integer#+` to its native method and
passes the CRuby-shadow and explicit-visibility guards for every integer
receiver. Integer arguments pass the deferral guard by
`integer_add_never_defers`. -/
theorem booted_integer_plus_dispatch_facts (x : Int) :
    ∃ md : RubyCore.MethodDef,
      RubyCore.lookup RubyCore.Booted.heap (.int x) "+" =
        some (RubyCore.Boot.integerId, md) ∧
      md.builtin = some "Integer#+" ∧
      md.undefined = false ∧
      RubyCore.Interp.crubyResolvedShadow RubyCore.Booted.heap
        (if md.fromPrelude then [] else
          (RubyCore.ancestors RubyCore.Booted.heap
            (RubyCore.classOf RubyCore.Booted.heap (.int x))).takeWhile
            (· != RubyCore.Boot.integerId)) "+" md = none ∧
      RubyCore.Interp.visError?
        (RubyCore.Machine.initOn RubyCore.Booted.heap (.nil))
        (.int x) .explicit md "+" = none := by
  have hready := booted_integer_plus_ready
  unfold bootedIntegerPlusReady at hready
  cases hlookup : RubyCore.lookup RubyCore.Booted.heap (.int 0) "+" with
  | none => simp [hlookup] at hready
  | some pair =>
    rcases pair with ⟨owner, md⟩
    simp only [hlookup, Bool.and_eq_true] at hready
    rcases hready with ⟨hcore, _hdefer⟩
    rcases hcore with ⟨hcore, hvisible⟩
    rcases hcore with ⟨hcore, hshadow⟩
    rcases hcore with ⟨hcore, hdefined⟩
    rcases hcore with ⟨howner, hbuiltin⟩
    have howner' : owner = RubyCore.Boot.integerId := by
      simpa using howner
    have hbuiltin' : md.builtin = some "Integer#+" := by
      simpa using hbuiltin
    have hdefined' : md.undefined = false := by
      simpa using hdefined
    have hshadow' : RubyCore.Interp.crubyResolvedShadow RubyCore.Booted.heap
        (if md.fromPrelude then [] else
          (RubyCore.ancestors RubyCore.Booted.heap
            (RubyCore.classOf RubyCore.Booted.heap (.int 0))).takeWhile
            (· != RubyCore.Boot.integerId)) "+" md = none := by
      simpa using hshadow
    have hvisible' : RubyCore.Interp.visError?
        (RubyCore.Machine.initOn RubyCore.Booted.heap (.nil))
        (.int 0) .explicit md "+" = none := by
      simpa using hvisible
    refine ⟨md, ?_, hbuiltin', hdefined', ?_, ?_⟩
    · rw [booted_integer_plus_lookup_irrel x, hlookup]
      simpa [howner']
    · rw [booted_integer_plus_shadow_chain_irrel x md]
      exact hshadow'
    · exact visible_receiver_irrel _ md (.int 0) (.int x) "+" hvisible'

/-- The concrete boot heap resolves Integer#- to its native implementation
and preserves the shadow and visibility guards for every integer value. -/
theorem booted_integer_minus_dispatch_facts (x : Int) :
    ∃ md : RubyCore.MethodDef,
      RubyCore.lookup RubyCore.Booted.heap (.int x) "-" =
        some (RubyCore.Boot.integerId, md) ∧
      md.builtin = some "Integer#-" ∧ md.undefined = false ∧
      RubyCore.Interp.crubyResolvedShadow RubyCore.Booted.heap
        (if md.fromPrelude then [] else
          (RubyCore.ancestors RubyCore.Booted.heap
            (RubyCore.classOf RubyCore.Booted.heap (.int x))).takeWhile
            (· != RubyCore.Boot.integerId)) "-" md = none ∧
      RubyCore.Interp.visError?
        (RubyCore.Machine.initOn RubyCore.Booted.heap (.nil))
        (.int x) .explicit md "-" = none := by
  have hready := booted_integer_minus_ready
  unfold bootedIntegerBinaryReady at hready
  cases hlookup : RubyCore.lookup RubyCore.Booted.heap (.int 0) "-" with
  | none => simp [hlookup] at hready
  | some pair =>
    rcases pair with ⟨owner, md⟩
    simp only [hlookup, Bool.and_eq_true] at hready
    rcases hready with ⟨hcore, _hdefer⟩
    rcases hcore with ⟨hcore, hvisible⟩
    rcases hcore with ⟨hcore, hshadow⟩
    rcases hcore with ⟨hcore, hdefined⟩
    rcases hcore with ⟨howner, hbuiltin⟩
    have howner' : owner = RubyCore.Boot.integerId := by simpa using howner
    have hbuiltin' : md.builtin = some "Integer#-" := by simpa using hbuiltin
    have hdefined' : md.undefined = false := by simpa using hdefined
    have hshadow' : RubyCore.Interp.crubyResolvedShadow RubyCore.Booted.heap
        (if md.fromPrelude then [] else
          (RubyCore.ancestors RubyCore.Booted.heap
            (RubyCore.classOf RubyCore.Booted.heap (.int 0))).takeWhile
            (· != RubyCore.Boot.integerId)) "-" md = none := by
      simpa using hshadow
    have hvisible' : RubyCore.Interp.visError?
        (RubyCore.Machine.initOn RubyCore.Booted.heap (.nil))
        (.int 0) .explicit md "-" = none := by simpa using hvisible
    obtain ⟨hlookup', hshadow'', hvisible''⟩ :=
      booted_integer_binary_facts_from_zero "-" md
        (by simpa [howner'] using hlookup) hshadow' hvisible' x
    exact ⟨md, hlookup', hbuiltin', hdefined', hshadow'', hvisible''⟩

/-- The concrete boot heap resolves Integer#* to its native implementation
and preserves the shadow and visibility guards for every integer value. -/
theorem booted_integer_mul_dispatch_facts (x : Int) :
    ∃ md : RubyCore.MethodDef,
      RubyCore.lookup RubyCore.Booted.heap (.int x) "*" =
        some (RubyCore.Boot.integerId, md) ∧
      md.builtin = some "Integer#*" ∧ md.undefined = false ∧
      RubyCore.Interp.crubyResolvedShadow RubyCore.Booted.heap
        (if md.fromPrelude then [] else
          (RubyCore.ancestors RubyCore.Booted.heap
            (RubyCore.classOf RubyCore.Booted.heap (.int x))).takeWhile
            (· != RubyCore.Boot.integerId)) "*" md = none ∧
      RubyCore.Interp.visError?
        (RubyCore.Machine.initOn RubyCore.Booted.heap (.nil))
        (.int x) .explicit md "*" = none := by
  have hready := booted_integer_mul_ready
  unfold bootedIntegerBinaryReady at hready
  cases hlookup : RubyCore.lookup RubyCore.Booted.heap (.int 0) "*" with
  | none => simp [hlookup] at hready
  | some pair =>
    rcases pair with ⟨owner, md⟩
    simp only [hlookup, Bool.and_eq_true] at hready
    rcases hready with ⟨hcore, _hdefer⟩
    rcases hcore with ⟨hcore, hvisible⟩
    rcases hcore with ⟨hcore, hshadow⟩
    rcases hcore with ⟨hcore, hdefined⟩
    rcases hcore with ⟨howner, hbuiltin⟩
    have howner' : owner = RubyCore.Boot.integerId := by simpa using howner
    have hbuiltin' : md.builtin = some "Integer#*" := by simpa using hbuiltin
    have hdefined' : md.undefined = false := by simpa using hdefined
    have hshadow' : RubyCore.Interp.crubyResolvedShadow RubyCore.Booted.heap
        (if md.fromPrelude then [] else
          (RubyCore.ancestors RubyCore.Booted.heap
            (RubyCore.classOf RubyCore.Booted.heap (.int 0))).takeWhile
            (· != RubyCore.Boot.integerId)) "*" md = none := by
      simpa using hshadow
    have hvisible' : RubyCore.Interp.visError?
        (RubyCore.Machine.initOn RubyCore.Booted.heap (.nil))
        (.int 0) .explicit md "*" = none := by simpa using hvisible
    obtain ⟨hlookup', hshadow'', hvisible''⟩ :=
      booted_integer_binary_facts_from_zero "*" md
        (by simpa [howner'] using hlookup) hshadow' hvisible' x
    exact ⟨md, hlookup', hbuiltin', hdefined', hshadow'', hvisible''⟩

/-- The checked generated boot heap resolves Integer#/ to its native numeric
implementation, with method visibility and shadowing guards established. -/
theorem booted_integer_div_ready :
    bootedIntegerBinaryReady "/" "Integer#/" = true := by
  decide

theorem booted_integer_div_dispatch_facts (x : Int) :
    ∃ md : RubyCore.MethodDef,
      RubyCore.lookup RubyCore.Booted.heap (.int x) "/" =
        some (RubyCore.Boot.integerId, md) ∧
      md.builtin = some "Integer#/" ∧ md.undefined = false ∧
      RubyCore.Interp.crubyResolvedShadow RubyCore.Booted.heap
        (if md.fromPrelude then [] else
          (RubyCore.ancestors RubyCore.Booted.heap
            (RubyCore.classOf RubyCore.Booted.heap (.int x))).takeWhile
            (· != RubyCore.Boot.integerId)) "/" md = none ∧
      RubyCore.Interp.visError?
        (RubyCore.Machine.initOn RubyCore.Booted.heap (.nil))
        (.int x) .explicit md "/" = none := by
  have hready := booted_integer_div_ready
  unfold bootedIntegerBinaryReady at hready
  cases hlookup : RubyCore.lookup RubyCore.Booted.heap (.int 0) "/" with
  | none => simp [hlookup] at hready
  | some pair =>
    rcases pair with ⟨owner, md⟩
    simp only [hlookup, Bool.and_eq_true] at hready
    rcases hready with ⟨hcore, _hdefer⟩
    rcases hcore with ⟨hcore, hvisible⟩
    rcases hcore with ⟨hcore, hshadow⟩
    rcases hcore with ⟨hcore, hdefined⟩
    rcases hcore with ⟨howner, hbuiltin⟩
    have howner' : owner = RubyCore.Boot.integerId := by simpa using howner
    have hbuiltin' : md.builtin = some "Integer#/" := by simpa using hbuiltin
    have hdefined' : md.undefined = false := by simpa using hdefined
    have hshadow' : RubyCore.Interp.crubyResolvedShadow RubyCore.Booted.heap
        (if md.fromPrelude then [] else
          (RubyCore.ancestors RubyCore.Booted.heap
            (RubyCore.classOf RubyCore.Booted.heap (.int 0))).takeWhile
            (· != RubyCore.Boot.integerId)) "/" md = none := by
      simpa using hshadow
    have hvisible' : RubyCore.Interp.visError?
        (RubyCore.Machine.initOn RubyCore.Booted.heap (.nil))
        (.int 0) .explicit md "/" = none := by simpa using hvisible
    obtain ⟨hlookup', hshadow'', hvisible''⟩ :=
      booted_integer_binary_facts_from_zero "/" md
        (by simpa [howner'] using hlookup) hshadow' hvisible' x
    exact ⟨md, hlookup', hbuiltin', hdefined', hshadow'', hvisible''⟩

/-- The checked generated boot heap resolves Integer#% to its native numeric
implementation, with method visibility and shadowing guards established. -/
theorem booted_integer_mod_ready :
    bootedIntegerBinaryReady "%" "Integer#%" = true := by
  decide

theorem booted_integer_mod_dispatch_facts (x : Int) :
    ∃ md : RubyCore.MethodDef,
      RubyCore.lookup RubyCore.Booted.heap (.int x) "%" =
        some (RubyCore.Boot.integerId, md) ∧
      md.builtin = some "Integer#%" ∧ md.undefined = false ∧
      RubyCore.Interp.crubyResolvedShadow RubyCore.Booted.heap
        (if md.fromPrelude then [] else
          (RubyCore.ancestors RubyCore.Booted.heap
            (RubyCore.classOf RubyCore.Booted.heap (.int x))).takeWhile
            (· != RubyCore.Boot.integerId)) "%" md = none ∧
      RubyCore.Interp.visError?
        (RubyCore.Machine.initOn RubyCore.Booted.heap (.nil))
        (.int x) .explicit md "%" = none := by
  have hready := booted_integer_mod_ready
  unfold bootedIntegerBinaryReady at hready
  cases hlookup : RubyCore.lookup RubyCore.Booted.heap (.int 0) "%" with
  | none => simp [hlookup] at hready
  | some pair =>
    rcases pair with ⟨owner, md⟩
    simp only [hlookup, Bool.and_eq_true] at hready
    rcases hready with ⟨hcore, _hdefer⟩
    rcases hcore with ⟨hcore, hvisible⟩
    rcases hcore with ⟨hcore, hshadow⟩
    rcases hcore with ⟨hcore, hdefined⟩
    rcases hcore with ⟨howner, hbuiltin⟩
    have howner' : owner = RubyCore.Boot.integerId := by simpa using howner
    have hbuiltin' : md.builtin = some "Integer#%" := by simpa using hbuiltin
    have hdefined' : md.undefined = false := by simpa using hdefined
    have hshadow' : RubyCore.Interp.crubyResolvedShadow RubyCore.Booted.heap
        (if md.fromPrelude then [] else
          (RubyCore.ancestors RubyCore.Booted.heap
            (RubyCore.classOf RubyCore.Booted.heap (.int 0))).takeWhile
            (· != RubyCore.Boot.integerId)) "%" md = none := by
      simpa using hshadow
    have hvisible' : RubyCore.Interp.visError?
        (RubyCore.Machine.initOn RubyCore.Booted.heap (.nil))
        (.int 0) .explicit md "%" = none := by simpa using hvisible
    obtain ⟨hlookup', hshadow'', hvisible''⟩ :=
      booted_integer_binary_facts_from_zero "%" md
        (by simpa [howner'] using hlookup) hshadow' hvisible' x
    exact ⟨md, hlookup', hbuiltin', hdefined', hshadow'', hvisible''⟩

/-- Dispatch facts on the generated boot heap remain valid on any machine with
the same heap and toplevel caller frame. -/
theorem booted_integer_binary_dispatch_facts_for (m : DynamicMachine)
    (op bid : String) (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (bootFacts : ∃ md : RubyCore.MethodDef,
      RubyCore.lookup RubyCore.Booted.heap (.int 0) op =
        some (RubyCore.Boot.integerId, md) ∧ md.builtin = some bid ∧
      md.undefined = false ∧
      RubyCore.Interp.crubyResolvedShadow RubyCore.Booted.heap
        (if md.fromPrelude then [] else
          (RubyCore.ancestors RubyCore.Booted.heap
            (RubyCore.classOf RubyCore.Booted.heap (.int 0))).takeWhile
            (· != RubyCore.Boot.integerId)) op md = none ∧
      RubyCore.Interp.visError?
        (RubyCore.Machine.initOn RubyCore.Booted.heap (.nil))
        (.int 0) .explicit md op = none)
    (x : Int) :
    ∃ md : RubyCore.MethodDef,
      RubyCore.lookup m.heap (.int x) op =
        some (RubyCore.Boot.integerId, md) ∧ md.builtin = some bid ∧
      md.undefined = false ∧
      RubyCore.Interp.crubyResolvedShadow m.heap
        (if md.fromPrelude then [] else
          (RubyCore.ancestors m.heap (RubyCore.classOf m.heap (.int x))).takeWhile
            (· != RubyCore.Boot.integerId)) op md = none ∧
      RubyCore.Interp.visError? m (.int x) .explicit md op = none := by
  let base := RubyCore.Machine.initOn RubyCore.Booted.heap (.nil)
  obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ := bootFacts
  have hvisible' := visible_machine_irrel base m md (.int 0) op
    (by simpa [base, RubyCore.Machine.initOn] using hheap)
    (by simpa [base, RubyCore.Machine.currentFrame, RubyCore.Machine.initOn] using hself)
    hvisible
  refine ⟨md, ?_, hbuiltin, hdefined, ?_, hvisible'⟩
  · have hlookupIrrel : RubyCore.lookup m.heap (.int x) op =
        RubyCore.lookup m.heap (.int 0) op := by rw [hheap]; rfl
    rw [hlookupIrrel, hheap, hlookup]
  · have hancestors : RubyCore.ancestors m.heap
        (RubyCore.classOf m.heap (.int x)) =
      RubyCore.ancestors m.heap (RubyCore.classOf m.heap (.int 0)) := by
        rw [hheap]
        rfl
    rw [hancestors, hheap]
    exact hshadow

/-- Resolve the generated boot heap's Integer#-@ method for any integer, with
the native builtin and dispatch guards established from the checked boot
table. -/
theorem booted_integer_neg_dispatch_facts (x : Int) :
    ∃ md : RubyCore.MethodDef,
      RubyCore.lookup RubyCore.Booted.heap (.int x) "-@" =
        some (RubyCore.Boot.integerId, md) ∧
      md.builtin = some "Integer#-@" ∧ md.undefined = false ∧
      RubyCore.Interp.crubyResolvedShadow RubyCore.Booted.heap
        (if md.fromPrelude then [] else
          (RubyCore.ancestors RubyCore.Booted.heap
            (RubyCore.classOf RubyCore.Booted.heap (.int x))).takeWhile
            (· != RubyCore.Boot.integerId)) "-@" md = none ∧
      RubyCore.Interp.visError?
        (RubyCore.Machine.initOn RubyCore.Booted.heap (.nil))
        (.int x) .explicit md "-@" = none := by
  have hready := booted_integer_neg_ready
  unfold bootedIntegerNegReady at hready
  cases hlookup : RubyCore.lookup RubyCore.Booted.heap (.int 0) "-@" with
  | none => simp [hlookup] at hready
  | some pair =>
    rcases pair with ⟨owner, md⟩
    simp only [hlookup, Bool.and_eq_true] at hready
    rcases hready with ⟨hcore, _hdefer⟩
    rcases hcore with ⟨hcore, hvisible⟩
    rcases hcore with ⟨hcore, hshadow⟩
    rcases hcore with ⟨hcore, hdefined⟩
    rcases hcore with ⟨howner, hbuiltin⟩
    have howner' : owner = RubyCore.Boot.integerId := by simpa using howner
    have hbuiltin' : md.builtin = some "Integer#-@" := by simpa using hbuiltin
    have hdefined' : md.undefined = false := by simpa using hdefined
    have hshadow' : RubyCore.Interp.crubyResolvedShadow RubyCore.Booted.heap
        (if md.fromPrelude then [] else
          (RubyCore.ancestors RubyCore.Booted.heap
            (RubyCore.classOf RubyCore.Booted.heap (.int 0))).takeWhile
            (· != RubyCore.Boot.integerId)) "-@" md = none := by
      simpa using hshadow
    have hvisible' : RubyCore.Interp.visError?
        (RubyCore.Machine.initOn RubyCore.Booted.heap (.nil))
        (.int 0) .explicit md "-@" = none := by simpa using hvisible
    obtain ⟨hlookup', hshadow'', hvisible''⟩ :=
      booted_integer_binary_facts_from_zero "-@" md
        (by simpa [howner'] using hlookup) hshadow' hvisible' x
    exact ⟨md, hlookup', hbuiltin', hdefined', hshadow'', hvisible''⟩

/-- A zero-argument integer unary send cannot defer to a prelude twin. -/
theorem integer_neg_never_defers (h : RubyCore.Heap) (x : Int) :
    RubyCore.Builtins.deferTwin? h "Integer#-@" (.int x) [] = none := by
  simp [RubyCore.Builtins.deferTwin?, RubyCore.Builtins.reprDefer?,
    RubyCore.Builtins.coerceDefer?, RubyCore.Builtins.toAryDefer?,
    RubyCore.Builtins.strCmpDefer?, RubyCore.Builtins.strCmpTwin?,
    RubyCore.Builtins.num?, RubyCore.nativeReal, RubyCore.rationalPayload?,
    RubyCore.complexPayload?]

/-- On the generated boot heap, invoking explicit Integer#-@ uses the checked
native entry and returns mathematical negation. -/
theorem booted_integer_neg_invoke_for (m : DynamicMachine)
    (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (x : Int) :
    RubyCore.Interp.invoke m (.int x) .explicit "-@" [] none =
      .next (RubyCore.Interp.withCtl m (.value (.int (-x)))) := by
  obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
    booted_integer_binary_dispatch_facts_for m "-@" "Integer#-@" hheap hself
      (by
        obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
          booted_integer_neg_dispatch_facts (0 : Int)
        exact ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩) x
  have hdefer : RubyCore.Builtins.deferTwin? m.heap "Integer#-@"
      (.int x) [] = none := integer_neg_never_defers m.heap x
  simp [RubyCore.Interp.invoke, RubyCore.Interp.invoke.invokeDispatch,
    hlookup, hbuiltin, hdefined, hshadow, hvisible, hdefer,
    integer_neg_builtin_run, RubyCore.Interp.nativeDupBid,
    RubyCore.Interp.nativeCloneBid, RubyCore.Interp.requireBid,
    RubyCore.Interp.enumBid, RubyCore.Interp.nativeIteratorBid,
    RubyCore.Interp.procCallBid, RubyCore.Interp.arrayMapBid,
    RubyCore.Interp.appendKwHash, RubyCore.Builtins.dupBids,
    RubyCore.Builtins.cloneBids]

/-- The booted Integer#+ dispatch facts transport to any machine state on the
same generated heap and with the same toplevel caller self. -/
theorem booted_integer_plus_dispatch_facts_for (m : DynamicMachine)
    (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (x : Int) :
    ∃ md : RubyCore.MethodDef,
      RubyCore.lookup m.heap (.int x) "+" = some (RubyCore.Boot.integerId, md) ∧
      md.builtin = some "Integer#+" ∧ md.undefined = false ∧
      RubyCore.Interp.crubyResolvedShadow m.heap
        (if md.fromPrelude then [] else
          (RubyCore.ancestors m.heap (RubyCore.classOf m.heap (.int x))).takeWhile
            (· != RubyCore.Boot.integerId)) "+" md = none ∧
      RubyCore.Interp.visError? m (.int x) .explicit md "+" = none := by
  let base := RubyCore.Machine.initOn RubyCore.Booted.heap (.nil)
  obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
    booted_integer_plus_dispatch_facts x
  have hvisible' := visible_machine_irrel base m md (.int x) "+"
    (by simpa [base, RubyCore.Machine.initOn] using hheap)
    (by simpa [base, RubyCore.Machine.currentFrame, RubyCore.Machine.initOn] using hself)
    hvisible
  refine ⟨md, ?_, hbuiltin, hdefined, ?_, hvisible'⟩
  · simpa [hheap] using hlookup
  · simpa [hheap] using hshadow

/-- Two Integer operands can never trigger builtin-to-prelude deferral. This is
independent of the concrete integer values and heap: the coerce dispatcher
recognizes every integer argument as numeric before inspecting user methods. -/
theorem integer_add_never_defers (h : RubyCore.Heap) (x y : Int) :
    RubyCore.Builtins.deferTwin? h "Integer#+" (.int x) [.int y] = none := by
  cases y <;> simp [RubyCore.Builtins.deferTwin?, RubyCore.Builtins.reprDefer?,
    RubyCore.Builtins.coerceDefer?, RubyCore.Builtins.toAryDefer?,
    RubyCore.Builtins.strCmpDefer?, RubyCore.Builtins.strCmpTwin?,
    RubyCore.Builtins.num?, RubyCore.nativeReal, RubyCore.rationalPayload?,
    RubyCore.complexPayload?]

/-- CESK's ordinary method-dispatch step preserves integer addition whenever
lookup resolves to the public native Integer#+ entry and the CRuby shadow and
visibility checks succeed. These hypotheses are explicit because Ruby permits
Integer#+ to be replaced at runtime. -/
theorem invoke_resolved_integer_add (m : DynamicMachine) (md : RubyCore.MethodDef)
    (x y : Int)
    (hlookup : RubyCore.lookup m.heap (.int x) "+" = some (RubyCore.Boot.integerId, md))
    (hbuiltin : md.builtin = some "Integer#+")
    (hdefined : md.undefined = false)
    (hshadow : RubyCore.Interp.crubyResolvedShadow m.heap
      (if md.fromPrelude then [] else
        (RubyCore.ancestors m.heap (RubyCore.classOf m.heap (.int x))).takeWhile
          (· != RubyCore.Boot.integerId)) "+" md = none)
    (hvisible : RubyCore.Interp.visError? m (.int x) .explicit md "+" = none)
    (hdefer : RubyCore.Builtins.deferTwin? m.heap "Integer#+" (.int x) [.int y] = none) :
    RubyCore.Interp.invoke m (.int x) .explicit "+" [.int y] none =
      .next (RubyCore.Interp.withCtl m (.value (.int (x + y)))) := by
  simp [RubyCore.Interp.invoke, RubyCore.Interp.invoke.invokeDispatch,
    hlookup, hbuiltin, hdefined, hshadow, hvisible, hdefer, integer_add_builtin_run,
    RubyCore.Interp.nativeDupBid, RubyCore.Interp.nativeCloneBid,
    RubyCore.Interp.requireBid, RubyCore.Interp.enumBid,
    RubyCore.Interp.nativeIteratorBid, RubyCore.Interp.procCallBid,
    RubyCore.Interp.arrayMapBid, RubyCore.Interp.appendKwHash,
    RubyCore.Builtins.dupBids, RubyCore.Builtins.cloneBids]

/-- Integer receivers and arguments cannot request a prelude-twin deferral, so
the ordinary CESK dispatch theorem needs only lookup, shadow, and visibility
facts from the caller. The heap and both operands remain arbitrary. -/
theorem invoke_resolved_integer_add_without_defer (m : DynamicMachine)
    (md : RubyCore.MethodDef) (x y : Int)
    (hlookup : RubyCore.lookup m.heap (.int x) "+" =
      some (RubyCore.Boot.integerId, md))
    (hbuiltin : md.builtin = some "Integer#+")
    (hdefined : md.undefined = false)
    (hshadow : RubyCore.Interp.crubyResolvedShadow m.heap
      (if md.fromPrelude then [] else
        (RubyCore.ancestors m.heap (RubyCore.classOf m.heap (.int x))).takeWhile
          (· != RubyCore.Boot.integerId)) "+" md = none)
    (hvisible : RubyCore.Interp.visError? m (.int x) .explicit md "+" = none) :
    RubyCore.Interp.invoke m (.int x) .explicit "+" [.int y] none =
      .next (RubyCore.Interp.withCtl m (.value (.int (x + y)))) := by
  apply invoke_resolved_integer_add m md x y hlookup hbuiltin hdefined hshadow hvisible
  exact integer_add_never_defers m.heap x y

/-- On the generated boot heap, invoking explicit `Integer#+` takes the native
addition step for every pair of integers. This theorem reaches CESK dispatch,
not just the builtin implementation table. -/
theorem booted_integer_plus_invoke (x y : Int) :
    RubyCore.Interp.invoke
        (RubyCore.Machine.initOn RubyCore.Booted.heap (.nil))
        (.int x) .explicit "+" [.int y] none =
      .next (RubyCore.Interp.withCtl
        (RubyCore.Machine.initOn RubyCore.Booted.heap (.nil))
        (.value (.int (x + y)))) := by
  obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
    booted_integer_plus_dispatch_facts x
  exact invoke_resolved_integer_add_without_defer
    (RubyCore.Machine.initOn RubyCore.Booted.heap (.nil)) md x y
    hlookup hbuiltin hdefined hshadow hvisible

/-- The same native dispatch result holds after changing control, continuation,
or feature fields, provided the heap and top-level caller frame are preserved. -/
theorem booted_integer_plus_invoke_for (m : DynamicMachine)
    (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (x y : Int) :
    RubyCore.Interp.invoke m (.int x) .explicit "+" [.int y] none =
      .next (RubyCore.Interp.withCtl m (.value (.int (x + y)))) := by
  obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
    booted_integer_plus_dispatch_facts_for m hheap hself x
  exact invoke_resolved_integer_add_without_defer m md x y
    hlookup hbuiltin hdefined hshadow hvisible

/-- Native subtraction dispatch on any generated-boot-heap state whose caller
is the toplevel frame. -/
theorem booted_integer_minus_invoke_for (m : DynamicMachine)
    (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (x y : Int) :
    RubyCore.Interp.invoke m (.int x) .explicit "-" [.int y] none =
      .next (RubyCore.Interp.withCtl m (.value (.int (x - y)))) := by
  obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
    booted_integer_binary_dispatch_facts_for m "-" "Integer#-" hheap hself
      (by
        obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
          booted_integer_minus_dispatch_facts (0 : Int)
        exact ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩) x
  have hdefer : RubyCore.Builtins.deferTwin? m.heap "Integer#-"
      (.int x) [.int y] = none :=
    (integer_sub_mul_never_defer m.heap x y).1
  simp [RubyCore.Interp.invoke, RubyCore.Interp.invoke.invokeDispatch,
    hlookup, hbuiltin, hdefined, hshadow, hvisible, hdefer,
    integer_sub_builtin_run, RubyCore.Interp.nativeDupBid,
    RubyCore.Interp.nativeCloneBid, RubyCore.Interp.requireBid,
    RubyCore.Interp.enumBid, RubyCore.Interp.nativeIteratorBid,
    RubyCore.Interp.procCallBid, RubyCore.Interp.arrayMapBid,
    RubyCore.Interp.appendKwHash, RubyCore.Builtins.dupBids,
    RubyCore.Builtins.cloneBids]

/-- Native multiplication dispatch on any generated-boot-heap state whose
caller is the toplevel frame. -/
theorem booted_integer_mul_invoke_for (m : DynamicMachine)
    (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (x y : Int) :
    RubyCore.Interp.invoke m (.int x) .explicit "*" [.int y] none =
      .next (RubyCore.Interp.withCtl m (.value (.int (x * y)))) := by
  obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
    booted_integer_binary_dispatch_facts_for m "*" "Integer#*" hheap hself
      (by
        obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
          booted_integer_mul_dispatch_facts (0 : Int)
        exact ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩) x
  have hdefer : RubyCore.Builtins.deferTwin? m.heap "Integer#*"
      (.int x) [.int y] = none :=
    (integer_sub_mul_never_defer m.heap x y).2
  simp [RubyCore.Interp.invoke, RubyCore.Interp.invoke.invokeDispatch,
    hlookup, hbuiltin, hdefined, hshadow, hvisible, hdefer,
    integer_mul_builtin_run, RubyCore.Interp.nativeDupBid,
    RubyCore.Interp.nativeCloneBid, RubyCore.Interp.requireBid,
    RubyCore.Interp.enumBid, RubyCore.Interp.nativeIteratorBid,
    RubyCore.Interp.procCallBid, RubyCore.Interp.arrayMapBid,
    RubyCore.Interp.appendKwHash, RubyCore.Builtins.dupBids,
    RubyCore.Builtins.cloneBids]

/-- Native Integer#/ dispatch on the generated boot heap. The nonzero
precondition excludes Ruby's ZeroDivisionError branch. -/
theorem booted_integer_div_invoke_for (m : DynamicMachine)
    (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (x y : Int) (hy : y ≠ 0) :
    RubyCore.Interp.invoke m (.int x) .explicit "/" [.int y] none =
      .next (RubyCore.Interp.withCtl m (.value (.int (Int.fdiv x y)))) := by
  obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
    booted_integer_binary_dispatch_facts_for m "/" "Integer#/" hheap hself
      (by
        obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
          booted_integer_div_dispatch_facts (0 : Int)
        exact ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩) x
  have hdefer := integer_div_never_defers m.heap x y
  simp [RubyCore.Interp.invoke, RubyCore.Interp.invoke.invokeDispatch,
    hlookup, hbuiltin, hdefined, hshadow, hvisible, hdefer,
    integer_div_builtin_run, hy, RubyCore.Interp.nativeDupBid,
    RubyCore.Interp.nativeCloneBid, RubyCore.Interp.requireBid,
    RubyCore.Interp.enumBid, RubyCore.Interp.nativeIteratorBid,
    RubyCore.Interp.procCallBid, RubyCore.Interp.arrayMapBid,
    RubyCore.Interp.appendKwHash, RubyCore.Builtins.dupBids,
    RubyCore.Builtins.cloneBids]

/-- Native Integer#% dispatch on the generated boot heap. The nonzero
precondition excludes Ruby's ZeroDivisionError branch. -/
theorem booted_integer_mod_invoke_for (m : DynamicMachine)
    (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (x y : Int) (hy : y ≠ 0) :
    RubyCore.Interp.invoke m (.int x) .explicit "%" [.int y] none =
      .next (RubyCore.Interp.withCtl m (.value (.int (Int.fmod x y)))) := by
  obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
    booted_integer_binary_dispatch_facts_for m "%" "Integer#%" hheap hself
      (by
        obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
          booted_integer_mod_dispatch_facts (0 : Int)
        exact ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩) x
  have hdefer := integer_mod_never_defers m.heap x y
  simp [RubyCore.Interp.invoke, RubyCore.Interp.invoke.invokeDispatch,
    hlookup, hbuiltin, hdefined, hshadow, hvisible, hdefer,
    integer_mod_builtin_run, hy, RubyCore.Interp.nativeDupBid,
    RubyCore.Interp.nativeCloneBid, RubyCore.Interp.requireBid,
    RubyCore.Interp.enumBid, RubyCore.Interp.nativeIteratorBid,
    RubyCore.Interp.procCallBid, RubyCore.Interp.arrayMapBid,
    RubyCore.Interp.appendKwHash, RubyCore.Builtins.dupBids,
    RubyCore.Builtins.cloneBids]

/-- Full small-step execution of an explicit Integer#+ expression on the
generated boot heap returns the mathematical sum for every pair of integers.
The final machine is included to make the CESK observation exact. -/
theorem rubyCore_runs_integer_add (x y : Int) :
    RubyCore.Interp.run 8
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send (some (.int x)) "+" [.int y] none)) =
      .value (.int (x + y))
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send (some (.int x)) "+" [.int y] none) with
          ctl := .value (.int (x + y)) } := by
  let m0 := RubyCore.Machine.initOn RubyCore.Booted.heap
    (.send (some (.int x)) "+" [.int y] none)
  let m1 := RubyCore.Interp.withKont m0 (.eval (.int x))
    (.recvK "+" [.int y] .none .explicit)
  let m2 := RubyCore.Interp.withCtl m1 (.value (.int x))
  let m3base := { m2 with kont := [] }
  let m3 := RubyCore.Interp.withKont m3base (.eval (.int y))
    (.argsK (.int x) .explicit "+" [] [] .none)
  let m4 := RubyCore.Interp.withCtl m3 (.value (.int y))
  let m5 := { m4 with kont := [] }
  let m6 := RubyCore.Interp.withCtl m5 (.value (.int (x + y)))
  have h1 : RubyCore.Interp.stepFn m0 = .next m1 := by
    change RubyCore.Interp.evalExpr m0
      (.send (some (.int x)) "+" [.int y] none) = .next m1
    simp [RubyCore.Interp.evalExpr, m1, RubyCore.Interp.withKont]
  have h2 : RubyCore.Interp.stepFn m1 = .next m2 := by
    change RubyCore.Interp.evalExpr m1 (.int x) = .next m2
    simp [RubyCore.Interp.evalExpr, m2, RubyCore.Interp.withCtl]
  have h3 : RubyCore.Interp.stepFn m2 = .next m3 := by
    change RubyCore.Interp.startArgs { m2 with kont := [] }
      (.int x) .explicit "+" [] [.int y] .none = .next m3
    simp [RubyCore.Interp.startArgs,
      m3, m3base, m2, m1, m0, RubyCore.Interp.withKont]
  have h4 : RubyCore.Interp.stepFn m3 = .next m4 := by
    change RubyCore.Interp.evalExpr m3 (.int y) = .next m4
    simp [RubyCore.Interp.evalExpr, m4, m3, m2, m1, m0,
      RubyCore.Interp.withCtl]
  have h5 : RubyCore.Interp.stepFn m4 = .next m6 := by
    have hdispatch : RubyCore.Interp.invoke m5 (.int x) .explicit "+"
        [.int y] none = .next (RubyCore.Interp.withCtl m5
          (.value (.int (x + y)))) := by
      apply booted_integer_plus_invoke_for m5
      · rfl
      · rfl
    change RubyCore.Interp.startArgs m5 (.int x) .explicit "+"
      [.int y] [] .none = .next m6
    simpa [m6, RubyCore.Interp.startArgs,
      RubyCore.Interp.finishSend] using hdispatch
  calc
    RubyCore.Interp.run 8 m0 = RubyCore.Interp.run 7 m1 := by
      rw [RubyCore.Interp.run]
      simp [h1]
    _ = RubyCore.Interp.run 6 m2 := by
      rw [RubyCore.Interp.run]
      simp [h2]
    _ = RubyCore.Interp.run 5 m3 := by
      rw [RubyCore.Interp.run]
      simp [h3]
    _ = RubyCore.Interp.run 4 m4 := by
      rw [RubyCore.Interp.run]
      simp [h4]
    _ = RubyCore.Interp.run 3 m6 := by
      rw [RubyCore.Interp.run]
      simp [h5]
    _ = .value (.int (x + y)) m6 := by
      rw [RubyCore.Interp.run]
      have hdone : RubyCore.Interp.stepFn m6 =
          .done (.int (x + y)) m6 := by
        change RubyCore.Interp.applyKont m6 (.int (x + y)) =
          .done (.int (x + y)) m6
        simp [RubyCore.Interp.applyKont, m6, m5, m4, m3, m3base,
          m2, m1, m0, RubyCore.Interp.withCtl, RubyCore.Interp.withKont]
      simp [hdone]

/-- One unit of `Interp.run` follows a successful machine transition. -/
theorem rubyCore_run_next {fuel : Nat} {m m' : DynamicMachine}
    (hstep : RubyCore.Interp.stepFn m = .next m') :
    RubyCore.Interp.run (fuel + 1) m = RubyCore.Interp.run fuel m' := by
  simp [RubyCore.Interp.run, hstep]

/-- Continue a CESK run from the exact state reported by `outOfFuel`. -/
theorem rubyCore_run_outOfFuel_append {fuel extra : Nat}
    {m state : DynamicMachine}
    (h : RubyCore.Interp.run fuel m = .outOfFuel state) :
    RubyCore.Interp.run (fuel + extra) m = RubyCore.Interp.run extra state := by
  induction fuel generalizing m state with
  | zero =>
      simp only [RubyCore.Interp.run] at h
      cases h
      simp
  | succ fuel ih =>
      cases hstep : RubyCore.Interp.stepFn m with
      | next nextMachine =>
          have hrec : RubyCore.Interp.run fuel nextMachine = .outOfFuel state := by
            simpa [RubyCore.Interp.run, hstep] using h
          have hsum : fuel + 1 + extra = (fuel + extra) + 1 := by omega
          rw [hsum, rubyCore_run_next hstep]
          exact ih hrec
      | done value nextMachine => simp [RubyCore.Interp.run, hstep] at h
      | uncaught exception nextMachine => simp [RubyCore.Interp.run, hstep] at h
      | unsupported reason => simp [RubyCore.Interp.run, hstep] at h
      | stuck message => simp [RubyCore.Interp.run, hstep] at h

/-- Binary CESK case with recursive proofs for receiver and argument. -/
theorem rubyCore_runs_integer_tree_send
    (name : String) (result : Int) (left right : IntExpr)
    (ihLeft : ∀ (m : DynamicMachine) (tail : List RubyCore.Kont),
      m.heap = RubyCore.Booted.heap →
      (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
      RubyCore.Interp.run left.ceskCost
          { m with ctl := .eval left.toRubyCore, kont := tail } =
        .outOfFuel { m with ctl := .value (.int left.value), kont := tail })
    (ihRight : ∀ (m : DynamicMachine) (tail : List RubyCore.Kont),
      m.heap = RubyCore.Booted.heap →
      (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
      RubyCore.Interp.run right.ceskCost
          { m with ctl := .eval right.toRubyCore, kont := tail } =
        .outOfFuel { m with ctl := .value (.int right.value), kont := tail })
    (hdispatch : ∀ (m : DynamicMachine),
      m.heap = RubyCore.Booted.heap →
      (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
      RubyCore.Interp.invoke m (.int left.value) .explicit name
          [.int right.value] none =
        .next (RubyCore.Interp.withCtl m
          (.value (.int result)))) :
    ∀ (m : DynamicMachine) (tail : List RubyCore.Kont),
      m.heap = RubyCore.Booted.heap →
      (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
      RubyCore.Interp.run (left.ceskCost + right.ceskCost + 3)
          { m with ctl := .eval (.send (some left.toRubyCore) name [right.toRubyCore] none), kont := tail } =
        .outOfFuel
          { m with ctl := .value (.int result), kont := tail } := by
  intro m tail hheap hself
  let recvKont : RubyCore.Kont :=
    .recvK name [right.toRubyCore] .none .explicit
  let argsKont : RubyCore.Kont :=
    .argsK (.int left.value) .explicit name [] [] .none
  let start := { m with ctl := .eval (.send (some left.toRubyCore) name [right.toRubyCore] none), kont := tail }
  let afterSend := RubyCore.Interp.withKont start (.eval left.toRubyCore) recvKont
  let leftValue := { m with ctl := .value (.int left.value), kont := recvKont :: tail }
  let afterArgs := { m with ctl := .eval right.toRubyCore, kont := argsKont :: tail }
  let rightValue := { m with ctl := .value (.int right.value), kont := argsKont :: tail }
  let afterOp := RubyCore.Interp.withCtl
    { m with kont := tail } (.value (.int result))
  have hexpr : RubyCore.Expr.send (some left.toRubyCore) name [right.toRubyCore] none =
      RubyCore.Expr.send (some left.toRubyCore) name [right.toRubyCore] none := rfl
  have hleftNotSelf := intExpr_toRubyCore_ne_self left
  have hsend : RubyCore.Interp.stepFn start = .next afterSend := by
    simp [start, afterSend, recvKont, hexpr, hleftNotSelf, RubyCore.Interp.stepFn,
      RubyCore.Interp.evalExpr, RubyCore.Interp.withKont]
  have hleft := ihLeft m (recvKont :: tail) hheap hself
  have hargs : RubyCore.Interp.stepFn leftValue = .next afterArgs := by
    change RubyCore.Interp.startArgs
      { m with ctl := .value (.int left.value), kont := tail }
      (.int left.value) .explicit name [] [right.toRubyCore] .none =
        .next afterArgs
    rw [intExpr_startArgs_single]
    simp [afterArgs, argsKont, RubyCore.Interp.withKont]
  have hright := ihRight m (argsKont :: tail) hheap hself
  have hdispatch' := hdispatch
    ({ m with ctl := .value (.int right.value), kont := tail } : DynamicMachine)
    hheap hself
  have hop : RubyCore.Interp.stepFn rightValue = .next afterOp := by
    change RubyCore.Interp.startArgs
      ({ m with ctl := .value (.int right.value), kont := tail })
      (.int left.value) .explicit name [.int right.value] [] .none =
        .next afterOp
    simpa [afterOp, RubyCore.Interp.startArgs,
      RubyCore.Interp.finishSend, RubyCore.Interp.withCtl] using hdispatch'
  have hmoreLeft := rubyCore_run_outOfFuel_append
    (extra := right.ceskCost + 2) hleft
  have hmoreRight := rubyCore_run_outOfFuel_append (extra := 1) hright
  have hcost : left.ceskCost + right.ceskCost + 3 =
      (left.ceskCost + right.ceskCost + 2) + 1 := by omega
  rw [hcost]
  calc
    RubyCore.Interp.run
        ((left.ceskCost + right.ceskCost + 2) + 1) start =
        RubyCore.Interp.run (left.ceskCost + right.ceskCost + 2) afterSend :=
      rubyCore_run_next hsend
    _ = RubyCore.Interp.run (right.ceskCost + 2) leftValue := by
      simpa [afterSend, start, leftValue, hexpr,
        RubyCore.Interp.withKont, Nat.add_assoc] using hmoreLeft
    _ = RubyCore.Interp.run (right.ceskCost + 1) afterArgs :=
      rubyCore_run_next hargs
    _ = RubyCore.Interp.run 1 rightValue := by
      simpa [afterArgs, rightValue] using hmoreRight
    _ = .outOfFuel afterOp := by
      rw [rubyCore_run_next hop]
      simp [RubyCore.Interp.run, afterOp]

/-- Specialized wrapper for the registered integer binary operations. -/
theorem rubyCore_runs_integer_tree_binary
    (op : IntBinaryOp) (left right : IntExpr)
    (ihLeft : ∀ (m : DynamicMachine) (tail : List RubyCore.Kont),
      m.heap = RubyCore.Booted.heap →
      (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
      RubyCore.Interp.run left.ceskCost
          { m with ctl := .eval left.toRubyCore, kont := tail } =
        .outOfFuel { m with ctl := .value (.int left.value), kont := tail })
    (ihRight : ∀ (m : DynamicMachine) (tail : List RubyCore.Kont),
      m.heap = RubyCore.Booted.heap →
      (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
      RubyCore.Interp.run right.ceskCost
          { m with ctl := .eval right.toRubyCore, kont := tail } =
        .outOfFuel { m with ctl := .value (.int right.value), kont := tail })
    (hdispatch : ∀ (m : DynamicMachine),
      m.heap = RubyCore.Booted.heap →
      (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
      RubyCore.Interp.invoke m (.int left.value) .explicit op.methodName
          [.int right.value] none =
        .next (RubyCore.Interp.withCtl m
          (.value (.int (op.apply left.value right.value))))) :
    ∀ (m : DynamicMachine) (tail : List RubyCore.Kont),
      m.heap = RubyCore.Booted.heap →
      (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
      RubyCore.Interp.run (left.ceskCost + right.ceskCost + 3)
          { m with ctl := .eval (op.expr left right).toRubyCore, kont := tail } =
        .outOfFuel
          { m with ctl := .value (.int (op.apply left.value right.value)), kont := tail } := by
  cases op with
  | add =>
      change ∀ (m : DynamicMachine) (tail : List RubyCore.Kont),
        m.heap = RubyCore.Booted.heap →
        (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
        RubyCore.Interp.run (left.ceskCost + right.ceskCost + 3)
            { m with ctl := .eval (.send (some left.toRubyCore) "+" [right.toRubyCore] none), kont := tail } =
          .outOfFuel { m with ctl := .value (.int (left.value + right.value)), kont := tail }
      exact rubyCore_runs_integer_tree_send "+" (left.value + right.value)
        left right ihLeft ihRight (by
          intro m hheap hself
          simpa [IntBinaryOp.methodName, IntBinaryOp.apply] using hdispatch m hheap hself)
  | sub =>
      change ∀ (m : DynamicMachine) (tail : List RubyCore.Kont),
        m.heap = RubyCore.Booted.heap →
        (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
        RubyCore.Interp.run (left.ceskCost + right.ceskCost + 3)
            { m with ctl := .eval (.send (some left.toRubyCore) "-" [right.toRubyCore] none), kont := tail } =
          .outOfFuel { m with ctl := .value (.int (left.value - right.value)), kont := tail }
      exact rubyCore_runs_integer_tree_send "-" (left.value - right.value)
        left right ihLeft ihRight (by
          intro m hheap hself
          simpa [IntBinaryOp.methodName, IntBinaryOp.apply] using hdispatch m hheap hself)
  | mul =>
      change ∀ (m : DynamicMachine) (tail : List RubyCore.Kont),
        m.heap = RubyCore.Booted.heap →
        (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
        RubyCore.Interp.run (left.ceskCost + right.ceskCost + 3)
            { m with ctl := .eval (.send (some left.toRubyCore) "*" [right.toRubyCore] none), kont := tail } =
          .outOfFuel { m with ctl := .value (.int (left.value * right.value)), kont := tail }
      exact rubyCore_runs_integer_tree_send "*" (left.value * right.value)
        left right ihLeft ihRight (by
          intro m hheap hself
          simpa [IntBinaryOp.methodName, IntBinaryOp.apply] using hdispatch m hheap hself)

/-- Boot-heap dispatch is proved for every binary integer operator in the
verified subset, preserving the operator's mathematical result. -/
theorem booted_integer_binary_invoke_for (op : IntBinaryOp)
    (m : DynamicMachine)
    (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (x y : Int) :
    RubyCore.Interp.invoke m (.int x) .explicit op.methodName [.int y] none =
      .next (RubyCore.Interp.withCtl m
        (.value (.int (op.apply x y)))) := by
  cases op with
  | add => exact booted_integer_plus_invoke_for m hheap hself x y
  | sub => exact booted_integer_minus_invoke_for m hheap hself x y
  | mul => exact booted_integer_mul_invoke_for m hheap hself x y

/-- Every finite integer tree reaches its value without consuming the
continuation below it. The cost is linear in the AST size. -/
theorem rubyCore_runs_integer_tree_prefix (expr : IntExpr) :
    ∀ (m : DynamicMachine) (tail : List RubyCore.Kont),
      m.heap = RubyCore.Booted.heap →
      (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
      RubyCore.Interp.run expr.ceskCost
        { m with ctl := .eval expr.toRubyCore, kont := tail } =
      .outOfFuel { m with ctl := .value (.int expr.value), kont := tail } := by
  induction expr with
  | lit value =>
      intro m tail hheap hself
      simp [IntExpr.ceskCost, IntExpr.toRubyCore, RubyCore.Interp.run,
        IntExpr.value, RubyCore.Interp.stepFn, RubyCore.Interp.evalExpr,
        RubyCore.Interp.withCtl]
  | neg child ih =>
      intro m tail hheap hself
      let recvKont : RubyCore.Kont := .recvK "-@" [] .none .explicit
      let start := { m with ctl := .eval (.send (some child.toRubyCore) "-@" [] none), kont := tail }
      let afterSend := RubyCore.Interp.withKont start (.eval child.toRubyCore) recvKont
      let childValue := { m with ctl := .value (.int child.value), kont := recvKont :: tail }
      let afterNeg := RubyCore.Interp.withCtl { m with kont := tail }
        (.value (.int (-child.value)))
      have hsend : RubyCore.Interp.stepFn start = .next afterSend := by
        simp [start, afterSend, recvKont, intExpr_toRubyCore_ne_self child,
          RubyCore.Interp.stepFn, RubyCore.Interp.evalExpr, RubyCore.Interp.withKont]
      have hchild := ih m (recvKont :: tail) hheap hself
      have hdispatch := booted_integer_neg_invoke_for
        ({ m with ctl := .value (.int child.value), kont := tail } : DynamicMachine)
        hheap hself child.value
      have hneg : RubyCore.Interp.stepFn childValue = .next afterNeg := by
        change RubyCore.Interp.startArgs
          { m with ctl := .value (.int child.value), kont := tail }
          (.int child.value) .explicit "-@" [] [] .none = .next afterNeg
        simpa [afterNeg, RubyCore.Interp.startArgs,
          RubyCore.Interp.finishSend, RubyCore.Interp.withCtl] using hdispatch
      have hmore := rubyCore_run_outOfFuel_append (extra := 1) hchild
      calc
        RubyCore.Interp.run (child.ceskCost + 2) start =
            RubyCore.Interp.run (child.ceskCost + 1) afterSend := by
          rw [show child.ceskCost + 2 = (child.ceskCost + 1) + 1 by omega]
          exact rubyCore_run_next hsend
        _ = RubyCore.Interp.run 1 childValue := by
          simpa [afterSend, start, childValue, RubyCore.Interp.withKont] using hmore
        _ = .outOfFuel afterNeg := by
          rw [rubyCore_run_next hneg]
          simp [RubyCore.Interp.run, afterNeg]
  | add left right ihLeft ihRight =>
      intro m tail hheap hself
      exact rubyCore_runs_integer_tree_binary .add left right ihLeft ihRight
        (by intro m' hp hs; exact booted_integer_binary_invoke_for .add m' hp hs left.value right.value)
        m tail hheap hself
  | sub left right ihLeft ihRight =>
      intro m tail hheap hself
      exact rubyCore_runs_integer_tree_binary .sub left right ihLeft ihRight
        (by intro m' hp hs; exact booted_integer_binary_invoke_for .sub m' hp hs left.value right.value)
        m tail hheap hself
  | mul left right ihLeft ihRight =>
      intro m tail hheap hself
      exact rubyCore_runs_integer_tree_binary .mul left right ihLeft ihRight
        (by intro m' hp hs; exact booted_integer_binary_invoke_for .mul m' hp hs left.value right.value)
        m tail hheap hself
  | divPositive numerator divisor ih =>
      intro m tail hheap hself
      let denominator : IntExpr := .lit (Int.ofNat divisor + 1)
      have hdenominator : ∀ (m' : DynamicMachine) (tail' : List RubyCore.Kont),
          m'.heap = RubyCore.Booted.heap →
          (RubyCore.Machine.currentFrame m').self = .ref RubyCore.Boot.mainId →
          RubyCore.Interp.run denominator.ceskCost
              { m' with ctl := .eval denominator.toRubyCore, kont := tail' } =
            .outOfFuel { m' with ctl := .value (.int denominator.value), kont := tail' } := by
        intro m' tail' _ _
        simp [denominator, IntExpr.ceskCost, IntExpr.toRubyCore, IntExpr.value,
          RubyCore.Interp.run, RubyCore.Interp.stepFn, RubyCore.Interp.evalExpr,
          RubyCore.Interp.withCtl]
      have hdenPos : 0 < denominator.value := by
        dsimp [denominator, IntExpr.value]
        omega
      have hquot : Int.ediv numerator.value denominator.value =
          Int.fdiv numerator.value denominator.value := by
        have h := int_ediv_bridge numerator.value denominator.value
        have hne : denominator.value ≠ 0 := Int.ne_of_gt hdenPos
        simpa [hne, hdenPos] using h.symm
      have hdispatch : ∀ (m' : DynamicMachine),
          m'.heap = RubyCore.Booted.heap →
          (RubyCore.Machine.currentFrame m').self = .ref RubyCore.Boot.mainId →
          RubyCore.Interp.invoke m' (.int numerator.value) .explicit "/"
              [.int denominator.value] none =
            .next (RubyCore.Interp.withCtl m'
              (.value (.int (Int.ediv numerator.value denominator.value)))) := by
        intro m' hp hs
        have hrun := booted_integer_div_invoke_for m' hp hs
          numerator.value denominator.value
            (Int.ne_of_gt hdenPos)
        simpa [hquot] using hrun
      have htree := rubyCore_runs_integer_tree_send "/"
        (Int.ediv numerator.value denominator.value) numerator denominator ih hdenominator hdispatch
      simpa [IntExpr.ceskCost, IntExpr.toRubyCore, IntExpr.value, denominator] using
        htree m tail hheap hself

  | modPositive numerator divisor ih =>
      intro m tail hheap hself
      let denominator : IntExpr := .lit (Int.ofNat divisor + 1)
      have hdenominator : ∀ (m' : DynamicMachine) (tail' : List RubyCore.Kont),
          m'.heap = RubyCore.Booted.heap →
          (RubyCore.Machine.currentFrame m').self = .ref RubyCore.Boot.mainId →
          RubyCore.Interp.run denominator.ceskCost
              { m' with ctl := .eval denominator.toRubyCore, kont := tail' } =
            .outOfFuel { m' with ctl := .value (.int denominator.value), kont := tail' } := by
        intro m' tail' _ _
        simp [denominator, IntExpr.ceskCost, IntExpr.toRubyCore, IntExpr.value,
          RubyCore.Interp.run, RubyCore.Interp.stepFn, RubyCore.Interp.evalExpr,
          RubyCore.Interp.withCtl]
      have hdenPos : 0 < denominator.value := by
        dsimp [denominator, IntExpr.value]
        omega
      have hrem : Int.emod numerator.value denominator.value =
          Int.fmod numerator.value denominator.value := by
        have h := int_emod_bridge numerator.value denominator.value
        have hne : denominator.value ≠ 0 := Int.ne_of_gt hdenPos
        have hzero : (denominator.value == 0) = false := by simp [hne]
        have hnonneg : 0 ≤ denominator.value := by omega
        have hpositive_repr : denominator.value = Int.ofNat denominator.value.natAbs :=
          (Int.natAbs_of_nonneg hnonneg).symm
        rw [hzero] at h
        rw [← hpositive_repr] at h
        exact h.symm
      have hdispatch : ∀ (m' : DynamicMachine),
          m'.heap = RubyCore.Booted.heap →
          (RubyCore.Machine.currentFrame m').self = .ref RubyCore.Boot.mainId →
          RubyCore.Interp.invoke m' (.int numerator.value) .explicit "%"
              [.int denominator.value] none =
            .next (RubyCore.Interp.withCtl m'
              (.value (.int (Int.emod numerator.value denominator.value)))) := by
        intro m' hp hs
        have hrun := booted_integer_mod_invoke_for m' hp hs
          numerator.value denominator.value
            (Int.ne_of_gt hdenPos)
        simpa [hrem] using hrun
      have htree := rubyCore_runs_integer_tree_send "%"
        (Int.emod numerator.value denominator.value) numerator denominator ih hdenominator hdispatch
      simpa [IntExpr.ceskCost, IntExpr.toRubyCore, IntExpr.value, denominator] using
        htree m tail hheap hself

/-- Three-layer semantic preservation for every finite closed integer
expression built from literals, negation, addition, subtraction,
multiplication, division, and remainder by positive integer literals. -/
theorem intExpr_three_semantics (expr : IntExpr) :
    evalCore {} expr.height [] expr.toStatic = .ok (.int expr.value) ∧
    evalRuby {} expr.height [] (compileExpr expr.toStatic) =
      .ok (.int expr.value) ∧
    RubyCore.Interp.run (expr.ceskCost + 1)
        (RubyCore.Machine.initOn RubyCore.Booted.heap expr.toRubyCore) =
      .value (.int expr.value)
        { RubyCore.Machine.initOn RubyCore.Booted.heap expr.toRubyCore with
          ctl := .value (.int expr.value) } := by
  have hcore := intExpr_evalCore_of_height expr expr.height (Nat.le_refl _)
  have hruby := intExpr_evalRuby_of_height expr expr.height (Nat.le_refl _)
  have hprefix := rubyCore_runs_integer_tree_prefix expr
    (RubyCore.Machine.initOn RubyCore.Booted.heap expr.toRubyCore) [] rfl rfl
  have hmore := rubyCore_run_outOfFuel_append (extra := 1) hprefix
  refine ⟨hcore, hruby, ?_⟩
  calc
    RubyCore.Interp.run (expr.ceskCost + 1)
        (RubyCore.Machine.initOn RubyCore.Booted.heap expr.toRubyCore) =
      RubyCore.Interp.run 1
        { RubyCore.Machine.initOn RubyCore.Booted.heap expr.toRubyCore with
          ctl := .value (.int expr.value) } := by
        simpa [RubyCore.Machine.initOn] using hmore
    _ = .value (.int expr.value)
        { RubyCore.Machine.initOn RubyCore.Booted.heap expr.toRubyCore with
          ctl := .value (.int expr.value) } := by
        simp [RubyCore.Interp.run, RubyCore.Interp.stepFn,
          RubyCore.Interp.applyKont, RubyCore.Machine.initOn]

/-- For every numerator expression and positive literal divisor, Ruby's
Euclidean remainder is nonnegative and strictly smaller than the divisor.
This general property complements the finite cross-runtime smoke examples. -/
theorem intExpr_modPositive_bounds (numerator : IntExpr) (divisor : Nat) :
    0 ≤ (IntExpr.modPositive numerator divisor).value ∧
    (IntExpr.modPositive numerator divisor).value < Int.ofNat divisor + 1 := by
  simp only [IntExpr.value]
  have hnat : 0 ≤ (Int.ofNat divisor : Int) := Int.natCast_nonneg divisor
  have hpositive : 0 < (Int.ofNat divisor + 1 : Int) := by omega
  exact ⟨Int.emod_nonneg _ (Int.ne_of_gt hpositive),
    Int.emod_lt_of_pos _ hpositive⟩

/-- A stack of integer receiver continuations composes for any list length.
Each frame evaluates its literal argument, performs the proved native dispatch,
and passes the result to the next frame. -/
theorem rubyCore_runs_integer_binary_frames (frames : List IntBinaryFrame) :
    ∀ (m : DynamicMachine) (x : Int),
      m.heap = RubyCore.Booted.heap →
      (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
      m.kont = frames.map intBinaryFrameKont →
      RubyCore.Interp.run (3 * frames.length + 1)
          { m with ctl := .value (.int x) } =
        .value (.int (intBinaryFramesValue frames x))
          { m with kont := [], ctl := .value (.int (intBinaryFramesValue frames x)) } := by
  induction frames with
  | nil =>
      intro m x hheap hself hkont
      simp [RubyCore.Interp.run, RubyCore.Interp.stepFn,
        RubyCore.Interp.applyKont, intBinaryFramesValue, hkont]
  | cons frame rest ih =>
      intro m x hheap hself hkont
      rcases frame with ⟨op, rhs⟩
      let tailKont := rest.map intBinaryFrameKont
      let m0 := { m with ctl := .value (.int x) }
      let m1 := RubyCore.Interp.withKont { m0 with kont := tailKont }
        (.eval (.int rhs)) (.argsK (.int x) .explicit op.methodName [] [] .none)
      let m2 := RubyCore.Interp.withCtl m1 (.value (.int rhs))
      let m2base := { m2 with kont := tailKont }
      let result := op.apply x rhs
      let allResult := intBinaryFramesValue ((op, rhs) :: rest) x
      let m3 := RubyCore.Interp.withCtl m2base (.value (.int result))
      have hframeKont : m0.kont =
          .recvK op.methodName [.int rhs] .none .explicit :: tailKont := by
        simp [m0, hkont, intBinaryFrameKont, tailKont]
      have h1 : RubyCore.Interp.stepFn m0 = .next m1 := by
        change RubyCore.Interp.applyKont m0 (.int x) = .next m1
        simp [RubyCore.Interp.applyKont, RubyCore.Interp.startArgs,
          m1, m0, tailKont, RubyCore.Interp.withKont,
          intBinaryFrameKont, hkont]
      have h2 : RubyCore.Interp.stepFn m1 = .next m2 := by
        change RubyCore.Interp.evalExpr m1 (.int rhs) = .next m2
        simp [RubyCore.Interp.evalExpr, m2, RubyCore.Interp.withCtl]
      have hheap2 : m2base.heap = RubyCore.Booted.heap := by
        simpa [m2base, m2, m1, m0, RubyCore.Interp.withCtl,
          RubyCore.Interp.withKont] using hheap
      have hself2 : (RubyCore.Machine.currentFrame m2base).self =
          .ref RubyCore.Boot.mainId := by
        simpa [m2base, m2, m1, m0, RubyCore.Interp.withCtl,
          RubyCore.Interp.withKont, RubyCore.Machine.currentFrame] using hself
      have hdispatch := booted_integer_binary_invoke_for
        op m2base hheap2 hself2 x rhs
      have h3 : RubyCore.Interp.stepFn m2 = .next m3 := by
        change RubyCore.Interp.startArgs m2base (.int x) .explicit
          op.methodName [.int rhs] [] .none = .next m3
        simpa [m3, result, RubyCore.Interp.startArgs,
          RubyCore.Interp.finishSend] using hdispatch
      have hheap3 : m3.heap = RubyCore.Booted.heap := by
        simpa [m3, m2base, RubyCore.Interp.withCtl] using hheap2
      have hself3 : (RubyCore.Machine.currentFrame m3).self =
          .ref RubyCore.Boot.mainId := by
        simpa [m3, m2base, RubyCore.Interp.withCtl,
          RubyCore.Machine.currentFrame] using hself2
      have hkont3 : m3.kont = tailKont := by
        simp [m3, m2base, RubyCore.Interp.withCtl]
      have hlength : 3 * (rest.length + 1) + 1 = 3 * rest.length + 4 := by
        omega
      calc
        RubyCore.Interp.run (3 * (rest.length + 1) + 1) m0 =
            RubyCore.Interp.run (3 * rest.length + 3) m1 := by
          rw [hlength]
          exact rubyCore_run_next h1
        _ = RubyCore.Interp.run (3 * rest.length + 2) m2 :=
          rubyCore_run_next h2
        _ = RubyCore.Interp.run (3 * rest.length + 1) m3 :=
          rubyCore_run_next h3
        _ = .value (.int allResult)
            { m with kont := [], ctl := .value (.int allResult) } := by
          have hrest := ih m3 result hheap3 hself3 hkont3
          simpa [m3, m2base, m2, m1, m0, result,
            intBinaryFramesValue, RubyCore.Interp.withCtl,
            RubyCore.Interp.withKont, allResult, hkont] using hrest

/-- Descend through the nested send AST, pushing one receiver continuation per
chain element, then evaluate the base integer. The result is a stack invariant
for any chain length and any pre-existing continuation suffix. -/
theorem rubyCore_descend_integer_binary_chain (frames : List IntBinaryFrame)
    (base : Int) :
    ∀ (m : DynamicMachine) (fuel : Nat),
      RubyCore.Interp.run (frames.length + 1 + fuel)
          (intBinaryUpdateControl m (.eval (intBinaryChainExpr base frames)) m.kont) =
        RubyCore.Interp.run fuel
          (intBinaryUpdateControl m (.value (.int base))
            (frames.reverse.map intBinaryFrameKont ++ m.kont)) := by
  induction frames with
  | nil =>
      intro m fuel
      have hstep : RubyCore.Interp.stepFn
          { m with ctl := .eval (.int base) } =
          .next { m with ctl := .value (.int base) } := by
        simp [RubyCore.Interp.stepFn, RubyCore.Interp.evalExpr,
          RubyCore.Interp.withCtl]
      change RubyCore.Interp.run (1 + fuel)
          { m with ctl := .eval (.int base) } =
        RubyCore.Interp.run fuel { m with ctl := .value (.int base) }
      simpa [Nat.add_comm] using (rubyCore_run_next hstep)
  | cons frame rest ih =>
      intro m fuel
      rcases frame with ⟨op, rhs⟩
      let m0 := intBinaryUpdateControl m
        (.eval (intBinaryChainExpr base ((op, rhs) :: rest))) m.kont
      let m1 := RubyCore.Interp.withKont m
        (.eval (intBinaryChainExpr base rest))
        (.recvK op.methodName [.int rhs] .none .explicit)
      have hstep : RubyCore.Interp.stepFn m0 = .next m1 := by
        change RubyCore.Interp.evalExpr m0
          (.send (some (intBinaryChainExpr base rest)) op.methodName
            [.int rhs] none) = .next m1
        simp only [RubyCore.Interp.evalExpr, m0, intBinaryUpdateControl,
          RubyCore.Interp.withKont, intBinaryChainExpr_ne_self]
        congr 1
        simp [m1, RubyCore.Interp.withKont, intBinaryFrameKont]
      calc
        RubyCore.Interp.run (((op, rhs) :: rest).length + 1 + fuel) m0 =
            RubyCore.Interp.run (rest.length + 1 + fuel) m1 := by
          have hlen : (((op, rhs) :: rest).length + 1 + fuel) =
              (rest.length + 1 + fuel) + 1 := by simp [List.length]; omega
          rw [hlen]
          exact rubyCore_run_next hstep
        _ = RubyCore.Interp.run fuel
            (intBinaryUpdateControl m1 (.value (.int base))
              (rest.reverse.map intBinaryFrameKont ++ m1.kont)) := by
          exact ih m1 fuel
        _ = RubyCore.Interp.run fuel
            (intBinaryUpdateControl m (.value (.int base))
              (((op, rhs) :: rest).reverse.map intBinaryFrameKont ++ m.kont)) := by
          simp [intBinaryUpdateControl, m1, List.reverse_cons,
            List.map_append, List.append_assoc, intBinaryFrameKont,
            RubyCore.Interp.withKont]

/-- Full CESK execution of any finite left-associated integer binary chain.
The fuel bound is linear in chain length, and each frame may use any of the
proved addition, subtraction, and multiplication dispatches. -/
theorem rubyCore_runs_integer_binary_chain (frames : List IntBinaryFrame)
    (base : Int) :
    let program := intBinaryChainExpr base frames
    RubyCore.Interp.run (4 * frames.length + 2)
        (RubyCore.Machine.initOn RubyCore.Booted.heap program) =
      .value (.int (intBinaryFramesValue frames.reverse base))
        { RubyCore.Machine.initOn RubyCore.Booted.heap program with
          ctl := .value (.int (intBinaryFramesValue frames.reverse base)) } := by
  let program := intBinaryChainExpr base frames
  let initial := RubyCore.Machine.initOn RubyCore.Booted.heap program
  let afterDesc := { initial with
    ctl := .value (.int base)
    kont := frames.reverse.map intBinaryFrameKont }
  have hdesc := rubyCore_descend_integer_binary_chain frames base
    initial (3 * frames.length + 1)
  have hinitkont : initial.kont = [] := by
    simp [initial, RubyCore.Machine.initOn]
  have hheap : afterDesc.heap = RubyCore.Booted.heap := by
    simp [afterDesc, initial, RubyCore.Machine.initOn]
  have hself : (RubyCore.Machine.currentFrame afterDesc).self =
      .ref RubyCore.Boot.mainId := by
    simp [afterDesc, initial, RubyCore.Machine.initOn,
      RubyCore.Machine.currentFrame]
  have hkont : afterDesc.kont = frames.reverse.map intBinaryFrameKont := by
    rfl
  have hdesc' : RubyCore.Interp.run
        (frames.length + 1 + (3 * frames.length + 1)) initial =
      RubyCore.Interp.run (3 * frames.length + 1) afterDesc := by
    have hleft : intBinaryUpdateControl initial
        (.eval (intBinaryChainExpr base frames)) initial.kont = initial := by
      simp [intBinaryUpdateControl, initial, program, RubyCore.Machine.initOn]
    have hright : intBinaryUpdateControl initial (.value (.int base))
        (frames.reverse.map intBinaryFrameKont ++ initial.kont) = afterDesc := by
      simp [intBinaryUpdateControl, afterDesc, initial,
        program, RubyCore.Machine.initOn, hinitkont]
    rw [hleft, hright] at hdesc
    exact hdesc
  let result := intBinaryFramesValue frames.reverse base
  have hframes := rubyCore_runs_integer_binary_frames
    frames.reverse afterDesc base hheap hself hkont
  have hlength : 4 * frames.length + 2 =
      frames.length + 1 + (3 * frames.length + 1) := by omega
  calc
    RubyCore.Interp.run (4 * frames.length + 2) initial =
        RubyCore.Interp.run (3 * frames.length + 1) afterDesc := by
      rw [hlength]
      exact hdesc'
    _ = .value (.int (intBinaryFramesValue frames.reverse base))
        { initial with ctl := .value (.int result) } := by
      simpa [List.length_reverse, afterDesc, initial, program,
        intBinaryFramesValue, result, RubyCore.Machine.initOn,
        RubyCore.Interp.withCtl, RubyCore.Interp.withKont] using hframes

theorem intBinaryChainTree_toRubyCore (frames : List IntBinaryFrame)
    (base : Int) :
    (intBinaryChainTree base frames).toRubyCore = intBinaryChainExpr base frames := by
  induction frames with
  | nil => rfl
  | cons frame rest ih =>
      rcases frame with ⟨op, rhs⟩
      cases op <;>
        simp [intBinaryChainTree, IntBinaryOp.expr, IntBinaryOp.methodName,
          IntExpr.toRubyCore, intBinaryChainExpr, ih]

theorem intBinaryChainTree_value (frames : List IntBinaryFrame)
    (base : Int) :
    (intBinaryChainTree base frames).value =
      intBinaryFramesValue frames.reverse base := by
  induction frames with
  | nil => rfl
  | cons frame rest ih =>
      rcases frame with ⟨op, rhs⟩
      cases op <;>
        simp only [intBinaryChainTree, IntBinaryOp.expr, IntExpr.value,
          List.reverse_cons] <;>
        rw [ih, intBinaryFramesValue_append_one] <;> rfl

/-- Three-level semantic agreement for every finite left-associated integer
chain with literal right operands. The theorem composes the compiler's Core
evaluator, generated Ruby-AST evaluator, and ruby-lean's booted CESK machine. -/
theorem intBinaryChain_three_semantics (frames : List IntBinaryFrame)
    (base : Int) :
    let expr := intBinaryChainTree base frames
    evalCore {} expr.height [] expr.toStatic = .ok (.int expr.value) ∧
    evalRuby {} expr.height [] (compileExpr expr.toStatic) =
      .ok (.int expr.value) ∧
    RubyCore.Interp.run (4 * frames.length + 2)
        (RubyCore.Machine.initOn RubyCore.Booted.heap expr.toRubyCore) =
      .value (.int expr.value)
        { RubyCore.Machine.initOn RubyCore.Booted.heap expr.toRubyCore with
          ctl := .value (.int expr.value) } := by
  let expr := intBinaryChainTree base frames
  have hcore := intExpr_evalCore_of_height expr expr.height (Nat.le_refl _)
  have hruby := intExpr_evalRuby_of_height expr expr.height (Nat.le_refl _)
  have hcesk := rubyCore_runs_integer_binary_chain frames base
  refine ⟨hcore, hruby, ?_⟩
  change RubyCore.Interp.run (4 * frames.length + 2)
      (RubyCore.Machine.initOn RubyCore.Booted.heap
        (intBinaryChainTree base frames).toRubyCore) = _
  rw [intBinaryChainTree_toRubyCore]
  rw [intBinaryChainTree_value]
  simpa [intBinaryChainExpr] using hcesk

/-- Common CESK evaluation path for an integer binary send. The caller supplies
the result of RubyCore method resolution; this lemma proves the expression
evaluation and continuation plumbing around that dispatch. -/
theorem rubyCore_runs_integer_binary_send (op : String) (x y result : Int)
    (hdispatch : ∀ m, m.heap = RubyCore.Booted.heap →
      (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
      RubyCore.Interp.invoke m (.int x) .explicit op [.int y] none =
        .next (RubyCore.Interp.withCtl m (.value (.int result)))) :
    RubyCore.Interp.run 8
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send (some (.int x)) op [.int y] none)) =
      .value (.int result)
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send (some (.int x)) op [.int y] none) with
          ctl := .value (.int result) } := by
  let m0 := RubyCore.Machine.initOn RubyCore.Booted.heap
    (.send (some (.int x)) op [.int y] none)
  let m1 := RubyCore.Interp.withKont m0 (.eval (.int x))
    (.recvK op [.int y] .none .explicit)
  let m2 := RubyCore.Interp.withCtl m1 (.value (.int x))
  let m3base := { m2 with kont := [] }
  let m3 := RubyCore.Interp.withKont m3base (.eval (.int y))
    (.argsK (.int x) .explicit op [] [] .none)
  let m4 := RubyCore.Interp.withCtl m3 (.value (.int y))
  let m5 := { m4 with kont := [] }
  let m6 := RubyCore.Interp.withCtl m5 (.value (.int result))
  have h1 : RubyCore.Interp.stepFn m0 = .next m1 := by
    change RubyCore.Interp.evalExpr m0
      (.send (some (.int x)) op [.int y] none) = .next m1
    simp [RubyCore.Interp.evalExpr, m1, RubyCore.Interp.withKont]
  have h2 : RubyCore.Interp.stepFn m1 = .next m2 := by
    change RubyCore.Interp.evalExpr m1 (.int x) = .next m2
    simp [RubyCore.Interp.evalExpr, m2, RubyCore.Interp.withCtl]
  have h3 : RubyCore.Interp.stepFn m2 = .next m3 := by
    change RubyCore.Interp.startArgs { m2 with kont := [] }
      (.int x) .explicit op [] [.int y] .none = .next m3
    simp [RubyCore.Interp.startArgs,
      m3, m3base, m2, m1, m0, RubyCore.Interp.withKont]
  have h4 : RubyCore.Interp.stepFn m3 = .next m4 := by
    change RubyCore.Interp.evalExpr m3 (.int y) = .next m4
    simp [RubyCore.Interp.evalExpr, m4, m3, m2, m1, m0,
      RubyCore.Interp.withCtl]
  have h5 : RubyCore.Interp.stepFn m4 = .next m6 := by
    have hdispatch' := hdispatch m5 rfl rfl
    change RubyCore.Interp.startArgs m5 (.int x) .explicit op
      [.int y] [] .none = .next m6
    simpa [m6, RubyCore.Interp.startArgs,
      RubyCore.Interp.finishSend] using hdispatch'
  calc
    RubyCore.Interp.run 8 m0 = RubyCore.Interp.run 7 m1 := by
      rw [RubyCore.Interp.run]
      simp [h1]
    _ = RubyCore.Interp.run 6 m2 := by
      rw [RubyCore.Interp.run]
      simp [h2]
    _ = RubyCore.Interp.run 5 m3 := by
      rw [RubyCore.Interp.run]
      simp [h3]
    _ = RubyCore.Interp.run 4 m4 := by
      rw [RubyCore.Interp.run]
      simp [h4]
    _ = RubyCore.Interp.run 3 m6 := by
      rw [RubyCore.Interp.run]
      simp [h5]
    _ = .value (.int result) m6 := by
      rw [RubyCore.Interp.run]
      have hdone : RubyCore.Interp.stepFn m6 =
          .done (.int result) m6 := by
        change RubyCore.Interp.applyKont m6 (.int result) =
          .done (.int result) m6
        simp [RubyCore.Interp.applyKont, m6, m5, m4, m3, m3base,
          m2, m1, m0, RubyCore.Interp.withCtl, RubyCore.Interp.withKont]
      simp [hdone]

/-- End-to-end Integer#/ agreement for positive integer divisors. The Core
division primitive and the generated booted CESK implementation agree with
Ruby's floor quotient in this domain; zero and negative divisors are excluded
because the current static primitive does not model Ruby's ZeroDivisionError
and negative-divisor floor behavior. -/
theorem integer_div_positive_three_semantics (x y : Int) (hy : 0 < y) :
    evalCore {} 3 []
        (.prim .intEdiv [.lit (.int x), .lit (.int y)]) =
      .ok (.int (Int.fdiv x y)) ∧
    evalRuby {} 3 []
        (compileExpr (.prim .intEdiv [.lit (.int x), .lit (.int y)])) =
      .ok (.int (Int.fdiv x y)) ∧
    RubyCore.Interp.run 8
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send (some (.int x)) "/" [.int y] none)) =
      .value (.int (Int.fdiv x y))
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send (some (.int x)) "/" [.int y] none) with
          ctl := .value (.int (Int.fdiv x y)) } := by
  have hy0 : y ≠ 0 := by omega
  have hdiv : Int.ediv x y = Int.fdiv x y := by
    have h := int_ediv_bridge x y
    simpa [hy0, hy] using h.symm
  have hCore : evalCore {} 3 []
      (.prim .intEdiv [.lit (.int x), .lit (.int y)]) =
      .ok (.int (Int.fdiv x y)) := by
    simp [evalCore, coreSemantics, Semantics.eval, Semantics.evalList,
      evalPrim, evalLit, bind, Except.bind, hdiv]
  have hRuby := compileExpr_sound {} 3 []
    (.prim .intEdiv [.lit (.int x), .lit (.int y)])
    (.int (Int.fdiv x y)) hCore
  have hdispatch : ∀ m, m.heap = RubyCore.Booted.heap →
      (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
      RubyCore.Interp.invoke m (.int x) .explicit "/" [.int y] none =
        .next (RubyCore.Interp.withCtl m (.value (.int (Int.fdiv x y)))) := by
    intro m hheap hself
    exact booted_integer_div_invoke_for m hheap hself x y hy0
  have hRubyCore := rubyCore_runs_integer_binary_send "/" x y
    (Int.fdiv x y) hdispatch
  refine ⟨hCore, ?_, ?_⟩
  · simpa [compileProg, Program.map, compileEnv, mapEnv, compileVal] using hRuby
  · exact hRubyCore

/-- The current static `intEdiv` translation does not preserve Ruby#/ for a
negative divisor: Lean's Euclidean quotient is -2 for 5 / -2, while CRuby and
RubyCore floor division return -3. This checked counterexample keeps that
semantic gap explicit and prevents widening the positive-divisor theorem. -/
theorem integer_div_negative_divisor_mismatch :
    evalCore {} 3 []
        (.prim .intEdiv [.lit (.int 5), .lit (.int (-2))]) =
      .ok (.int (-2)) ∧
    evalRuby {} 3 []
        (compileExpr (.prim .intEdiv [.lit (.int 5), .lit (.int (-2))])) =
      .ok (.int (-2)) ∧
    RubyCore.Interp.run 8
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send (some (.int 5)) "/" [.int (-2)] none)) =
      .value (.int (-3))
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send (some (.int 5)) "/" [.int (-2)] none) with
          ctl := .value (.int (-3)) } := by
  have hcore : evalCore {} 3 []
      (.prim .intEdiv [.lit (.int 5), .lit (.int (-2))]) =
      .ok (.int (-2)) := by
    simp only [evalCore, coreSemantics, Semantics.eval, evalPrim,
      Semantics.evalList, evalLit, Int.ediv]
    rfl
  have hruby := compileExpr_sound {} 3 []
    (.prim .intEdiv [.lit (.int 5), .lit (.int (-2))]) (.int (-2)) hcore
  have hdispatch : ∀ m, m.heap = RubyCore.Booted.heap →
      (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
      RubyCore.Interp.invoke m (.int 5) .explicit "/" [.int (-2)] none =
        .next (RubyCore.Interp.withCtl m (.value (.int (-3)))) := by
    intro m hheap hself
    have h := booted_integer_div_invoke_for m hheap hself 5 (-2) (by decide)
    rw [h]
    have hf : Int.fdiv 5 (-2) = -3 := by decide
    rw [hf]
  have hcesk := rubyCore_runs_integer_binary_send "/" 5 (-2) (-3) hdispatch
  refine ⟨hcore, ?_, hcesk⟩
  simpa [compileProg, Program.map, compileEnv, mapEnv, compileVal] using hruby

/-- The current static `intEmod` translation does not preserve Ruby#% for a
negative divisor: Lean's Euclidean remainder is 1 for 5 % -2, while CRuby and
RubyCore follow the divisor sign and return -1. -/
theorem integer_mod_negative_divisor_mismatch :
    evalCore {} 3 []
        (.prim .intEmod [.lit (.int 5), .lit (.int (-2))]) =
      .ok (.int 1) ∧
    evalRuby {} 3 []
        (compileExpr (.prim .intEmod [.lit (.int 5), .lit (.int (-2))])) =
      .ok (.int 1) ∧
    RubyCore.Interp.run 8
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send (some (.int 5)) "%" [.int (-2)] none)) =
      .value (.int (-1))
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send (some (.int 5)) "%" [.int (-2)] none) with
          ctl := .value (.int (-1)) } := by
  have hcore : evalCore {} 3 []
      (.prim .intEmod [.lit (.int 5), .lit (.int (-2))]) =
      .ok (.int 1) := by
    simp [evalCore, coreSemantics, Semantics.eval, Semantics.evalList,
      evalPrim, evalLit, bind, Except.bind, Int.emod]
  have hruby := compileExpr_sound {} 3 []
    (.prim .intEmod [.lit (.int 5), .lit (.int (-2))]) (.int 1) hcore
  have hdispatch : ∀ m, m.heap = RubyCore.Booted.heap →
      (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
      RubyCore.Interp.invoke m (.int 5) .explicit "%" [.int (-2)] none =
        .next (RubyCore.Interp.withCtl m (.value (.int (-1)))) := by
    intro m hheap hself
    have h := booted_integer_mod_invoke_for m hheap hself 5 (-2) (by decide)
    rw [h]
    have hf : Int.fmod 5 (-2) = -1 := by decide
    rw [hf]
  have hcesk := rubyCore_runs_integer_binary_send "%" 5 (-2) (-1) hdispatch
  refine ⟨hcore, ?_, hcesk⟩
  simpa [compileProg, Program.map, compileEnv, mapEnv, compileVal] using hruby

/-- CESK execution of a zero-argument integer send, parameterized by the
resolved dispatch step. -/
theorem rubyCore_runs_integer_unary_send (op : String) (x result : Int)
    (hdispatch : ∀ m, m.heap = RubyCore.Booted.heap →
      (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
      RubyCore.Interp.invoke m (.int x) .explicit op [] none =
        .next (RubyCore.Interp.withCtl m (.value (.int result)))) :
    RubyCore.Interp.run 6
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send (some (.int x)) op [] none)) =
      .value (.int result)
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send (some (.int x)) op [] none) with
          ctl := .value (.int result) } := by
  let m0 := RubyCore.Machine.initOn RubyCore.Booted.heap
    (.send (some (.int x)) op [] none)
  let m1 := RubyCore.Interp.withKont m0 (.eval (.int x))
    (.recvK op [] .none .explicit)
  let m2 := RubyCore.Interp.withCtl m1 (.value (.int x))
  let m2base := { m2 with kont := [] }
  let m3 := RubyCore.Interp.withCtl m2base (.value (.int result))
  have h1 : RubyCore.Interp.stepFn m0 = .next m1 := by
    change RubyCore.Interp.evalExpr m0
      (.send (some (.int x)) op [] none) = .next m1
    simp [RubyCore.Interp.evalExpr, m1, RubyCore.Interp.withKont]
  have h2 : RubyCore.Interp.stepFn m1 = .next m2 := by
    change RubyCore.Interp.evalExpr m1 (.int x) = .next m2
    simp [RubyCore.Interp.evalExpr, m2, RubyCore.Interp.withCtl]
  have h3 : RubyCore.Interp.stepFn m2 = .next m3 := by
    have hdispatch' := hdispatch m2base rfl rfl
    change RubyCore.Interp.startArgs m2base (.int x) .explicit op
      [] [] .none = .next m3
    simpa [m3, RubyCore.Interp.startArgs, RubyCore.Interp.finishSend] using hdispatch'
  calc
    RubyCore.Interp.run 6 m0 = RubyCore.Interp.run 5 m1 := by
      rw [RubyCore.Interp.run]
      simp [h1]
    _ = RubyCore.Interp.run 4 m2 := by
      rw [RubyCore.Interp.run]
      simp [h2]
    _ = RubyCore.Interp.run 3 m3 := by
      rw [RubyCore.Interp.run]
      simp [h3]
    _ = .value (.int result) m3 := by
      rw [RubyCore.Interp.run]
      have hdone : RubyCore.Interp.stepFn m3 = .done (.int result) m3 := by
        change RubyCore.Interp.applyKont m3 (.int result) =
          .done (.int result) m3
        simp [RubyCore.Interp.applyKont, m3, m2base, m2, m1, m0,
          RubyCore.Interp.withCtl, RubyCore.Interp.withKont]
      simp [hdone]

/-- End-to-end CESK run of Integer#-@ for every mathematical integer. -/
theorem rubyCore_runs_integer_neg (x : Int) :
    RubyCore.Interp.run 6
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send (some (.int x)) "-@" [] none)) =
      .value (.int (-x))
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send (some (.int x)) "-@" [] none) with
          ctl := .value (.int (-x)) } := by
  apply rubyCore_runs_integer_unary_send "-@" x (-x)
  intro m hheap hself
  exact booted_integer_neg_invoke_for m hheap hself x

/-- Descend through arbitrarily many nested unary Integer sends while
collecting their receiver continuations. -/
theorem rubyCore_descend_integer_neg_chain (depth : Nat) (base : Int) :
    ∀ (m : DynamicMachine) (fuel : Nat),
      RubyCore.Interp.run (depth + 1 + fuel)
          (intBinaryUpdateControl m (.eval (intNegChainExpr base depth)) m.kont) =
        RubyCore.Interp.run fuel
          (intBinaryUpdateControl m (.value (.int base))
            (List.replicate depth intNegFrameKont ++ m.kont)) := by
  induction depth with
  | zero =>
      intro m fuel
      have hstep : RubyCore.Interp.stepFn
          { m with ctl := .eval (.int base) } =
          .next { m with ctl := .value (.int base) } := by
        simp [RubyCore.Interp.stepFn, RubyCore.Interp.evalExpr,
          RubyCore.Interp.withCtl]
      change RubyCore.Interp.run (1 + fuel)
          { m with ctl := .eval (.int base) } =
        RubyCore.Interp.run fuel { m with ctl := .value (.int base) }
      rw [show 1 + fuel = fuel + 1 by omega]
      exact rubyCore_run_next hstep
  | succ depth ih =>
      intro m fuel
      let m0 := intBinaryUpdateControl m (.eval (intNegChainExpr base (depth + 1))) m.kont
      let m1 := RubyCore.Interp.withKont m
        (.eval (intNegChainExpr base depth)) intNegFrameKont
      have hstep : RubyCore.Interp.stepFn m0 = .next m1 := by
        change RubyCore.Interp.evalExpr m0
          (.send (some (intNegChainExpr base depth)) "-@" [] none) = .next m1
        simp [RubyCore.Interp.evalExpr, m0, m1, intBinaryUpdateControl,
          intNegChainExpr, intNegChainExpr_ne_self, RubyCore.Interp.withKont,
          intNegFrameKont]
      calc
        RubyCore.Interp.run ((depth + 1) + 1 + fuel) m0 =
            RubyCore.Interp.run (depth + 1 + fuel) m1 := by
          have hlen : (depth + 1) + 1 + fuel = (depth + 1 + fuel) + 1 := by omega
          rw [hlen]
          exact rubyCore_run_next hstep
        _ = RubyCore.Interp.run fuel
            (intBinaryUpdateControl m1 (.value (.int base))
              (List.replicate depth intNegFrameKont ++ m1.kont)) := by
          exact ih m1 fuel
        _ = RubyCore.Interp.run fuel
            (intBinaryUpdateControl m (.value (.int base))
              (List.replicate (depth + 1) intNegFrameKont ++ m.kont)) := by
          have hkont_aux : ∀ n (xs : List RubyCore.Kont),
              List.replicate n intNegFrameKont ++ intNegFrameKont :: xs =
                intNegFrameKont :: (List.replicate n intNegFrameKont ++ xs) := by
            intro n xs
            induction n with
            | zero => rfl
            | succ n ih =>
                simp only [List.replicate_succ]
                exact congrArg (List.cons intNegFrameKont) ih
          have hmachine :
              intBinaryUpdateControl m1 (.value (.int base))
                  (List.replicate depth intNegFrameKont ++ m1.kont) =
                intBinaryUpdateControl m (.value (.int base))
                  (List.replicate (depth + 1) intNegFrameKont ++ m.kont) := by
            simp [intBinaryUpdateControl, m1, List.replicate_succ,
              RubyCore.Interp.withKont, hkont_aux]
          exact congrArg (RubyCore.Interp.run fuel) hmachine

/-- Consume a stack of unary negation receiver continuations. Each continuation
performs one native Integer#-@ dispatch, followed by one final observation. -/
theorem rubyCore_runs_integer_neg_frames (depth : Nat) :
    ∀ (m : DynamicMachine) (value : Int),
      m.heap = RubyCore.Booted.heap →
      (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
      m.kont = List.replicate depth intNegFrameKont →
      RubyCore.Interp.run (depth + 1) { m with ctl := .value (.int value) } =
        .value (.int (intNegChainValue depth value))
          { m with kont := [], ctl := .value (.int (intNegChainValue depth value)) } := by
  induction depth with
  | zero =>
      intro m value hheap hself hkont
      simp [RubyCore.Interp.run, RubyCore.Interp.stepFn,
        RubyCore.Interp.applyKont, intNegChainValue, hkont]
  | succ depth ih =>
      intro m value hheap hself hkont
      let m0 := { m with ctl := .value (.int value) }
      let mbase := { m0 with kont := List.replicate depth intNegFrameKont }
      let mnext := RubyCore.Interp.withCtl mbase (.value (.int (-value)))
      have hkontHead : m.kont = intNegFrameKont :: List.replicate depth intNegFrameKont := by
        rw [hkont]
        simp [List.replicate_succ]
      have hheap' : mbase.heap = RubyCore.Booted.heap := by
        simpa [mbase, m0] using hheap
      have hself' : (RubyCore.Machine.currentFrame mbase).self =
          .ref RubyCore.Boot.mainId := by
        simpa [mbase, m0, RubyCore.Machine.currentFrame] using hself
      have hdispatch := booted_integer_neg_invoke_for mbase hheap' hself' value
      have hstep : RubyCore.Interp.stepFn m0 = .next mnext := by
        change RubyCore.Interp.applyKont { m with ctl := .value (.int value) }
          (.int value) = .next mnext
        rw [hkontHead]
        simp only [RubyCore.Interp.applyKont]
        change RubyCore.Interp.startArgs mbase (.int value) .explicit "-@"
          [] [] .none = .next mnext
        simpa [mnext, RubyCore.Interp.startArgs, RubyCore.Interp.finishSend] using hdispatch
      have hheapNext : mnext.heap = RubyCore.Booted.heap := by
        simpa [mnext, mbase, m0, RubyCore.Interp.withCtl] using hheap
      have hselfNext : (RubyCore.Machine.currentFrame mnext).self =
          .ref RubyCore.Boot.mainId := by
        simpa [mnext, mbase, m0, RubyCore.Interp.withCtl,
          RubyCore.Machine.currentFrame] using hself
      have hkontNext : mnext.kont = List.replicate depth intNegFrameKont := by
        rfl
      calc
        RubyCore.Interp.run (depth + 1 + 1) m0 =
            RubyCore.Interp.run (depth + 1) mnext := by
          have hlen : depth + 1 + 1 = (depth + 1) + 1 := by omega
          rw [hlen]
          exact rubyCore_run_next hstep
        _ = .value (.int (intNegChainValue depth (-value)))
            { mbase with kont := [], ctl := .value (.int (intNegChainValue depth (-value))) } := by
          have hrest := ih mnext (-value) hheapNext hselfNext hkontNext
          simpa [mnext, mbase, m0, intNegChainValue,
            RubyCore.Interp.withCtl] using hrest
        _ = .value (.int (intNegChainValue (depth + 1) value))
            { m with kont := [], ctl := .value (.int (intNegChainValue (depth + 1) value)) } := by
          simp [mbase, m0, intNegChainValue]

/-- Arbitrarily nested unary negation agrees in ruby-lean CESK for all
integer inputs and all finite nesting depths. -/
theorem rubyCore_runs_integer_neg_chain (depth : Nat) (base : Int) :
    RubyCore.Interp.run (2 * depth + 2)
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (intNegChainExpr base depth)) =
      .value (.int (intNegChainValue depth base))
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (intNegChainExpr base depth) with
          ctl := .value (.int (intNegChainValue depth base)) } := by
  let initial := RubyCore.Machine.initOn RubyCore.Booted.heap
    (intNegChainExpr base depth)
  let afterDesc : DynamicMachine := { initial with
    ctl := .value (.int base)
    kont := List.replicate depth intNegFrameKont
  }
  have hdesc := rubyCore_descend_integer_neg_chain depth base initial (depth + 1)
  have hleft : intBinaryUpdateControl initial
      (.eval (intNegChainExpr base depth)) initial.kont = initial := by
    simp [intBinaryUpdateControl, initial, RubyCore.Machine.initOn]
  have hright : intBinaryUpdateControl initial (.value (.int base))
      (List.replicate depth intNegFrameKont ++ initial.kont) = afterDesc := by
    simp [intBinaryUpdateControl, afterDesc, initial, RubyCore.Machine.initOn]
  have hdesc' : RubyCore.Interp.run (depth + 1 + (depth + 1)) initial =
      RubyCore.Interp.run (depth + 1) afterDesc := by
    rw [hleft, hright] at hdesc
    exact hdesc
  have hheap : afterDesc.heap = RubyCore.Booted.heap := by
    simp [afterDesc, initial, RubyCore.Machine.initOn]
  have hself : (RubyCore.Machine.currentFrame afterDesc).self =
      .ref RubyCore.Boot.mainId := by
    simp [afterDesc, initial, RubyCore.Machine.initOn,
      RubyCore.Machine.currentFrame]
  have hkont : afterDesc.kont = List.replicate depth intNegFrameKont := by
    rfl
  have hframes := rubyCore_runs_integer_neg_frames depth afterDesc base
    hheap hself hkont
  have hlength : 2 * depth + 2 = depth + 1 + (depth + 1) := by omega
  calc
    RubyCore.Interp.run (2 * depth + 2) initial =
        RubyCore.Interp.run (depth + 1) afterDesc := by
      rw [hlength]
      exact hdesc'
    _ = .value (.int (intNegChainValue depth base))
        { initial with ctl := .value (.int (intNegChainValue depth base)) } := by
      simpa [afterDesc, initial, intNegChainValue,
        RubyCore.Machine.initOn, RubyCore.Interp.withCtl] using hframes

/-- The recursive negative-chain fixture has the same syntax and value in the
static integer IR and in ruby-lean's executable AST. -/
theorem intNegChainTree_toRubyCore (depth : Nat) (base : Int) :
    (intNegChainTree base depth).toRubyCore = intNegChainExpr base depth := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      simp [intNegChainTree, IntExpr.toRubyCore, intNegChainExpr, ih]

theorem intNegChainValue_neg (depth : Nat) (base : Int) :
    intNegChainValue depth (-base) = -intNegChainValue depth base := by
  induction depth generalizing base with
  | zero => rfl
  | succ depth ih =>
      simpa [intNegChainValue] using ih (-base)

theorem intNegChainTree_value (depth : Nat) (base : Int) :
    (intNegChainTree base depth).value = intNegChainValue depth base := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      simp [intNegChainTree, IntExpr.value, intNegChainValue,
        intNegChainValue_neg, ih]

/-- Three-level semantic agreement for arbitrarily deep integer negation.
This combines static Core evaluation, generated Ruby evaluation, and the
ruby-lean CESK machine for every finite depth and every integer input. -/
theorem intNegChain_three_semantics (depth : Nat) (base : Int) :
    let expr := intNegChainTree base depth
    evalCore {} expr.height [] expr.toStatic = .ok (.int expr.value) ∧
    evalRuby {} expr.height [] (compileExpr expr.toStatic) =
      .ok (.int expr.value) ∧
    RubyCore.Interp.run (2 * depth + 2)
        (RubyCore.Machine.initOn RubyCore.Booted.heap expr.toRubyCore) =
      .value (.int expr.value)
        { RubyCore.Machine.initOn RubyCore.Booted.heap expr.toRubyCore with
          ctl := .value (.int expr.value) } := by
  let expr := intNegChainTree base depth
  have hcore := intExpr_evalCore_of_height expr expr.height (Nat.le_refl _)
  have hruby := intExpr_evalRuby_of_height expr expr.height (Nat.le_refl _)
  have hcesk := rubyCore_runs_integer_neg_chain depth base
  refine ⟨hcore, hruby, ?_⟩
  rw [intNegChainTree_toRubyCore, intNegChainTree_value]
  exact hcesk

/-- CESK composition for a binary send whose receiver is itself a zero-argument
integer send. This closes one nested evaluation context without assuming that
the receiver expression is already a value. -/
theorem rubyCore_runs_nested_integer_send (op1 op2 : String)
    (x y result1 result : Int)
    (hdispatch1 : ∀ m, m.heap = RubyCore.Booted.heap →
      (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
      RubyCore.Interp.invoke m (.int x) .explicit op1 [] none =
        .next (RubyCore.Interp.withCtl m (.value (.int result1))))
    (hdispatch2 : ∀ m, m.heap = RubyCore.Booted.heap →
      (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
      RubyCore.Interp.invoke m (.int result1) .explicit op2 [.int y] none =
        .next (RubyCore.Interp.withCtl m (.value (.int result)))) :
    RubyCore.Interp.run 8
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send
            (some (.send (some (.int x)) op1 [] none))
            op2 [.int y] none)) =
      .value (.int result)
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send
              (some (.send (some (.int x)) op1 [] none))
              op2 [.int y] none) with
          ctl := .value (.int result) } := by
  let outerKont := RubyCore.Kont.recvK op2 [.int y] .none .explicit
  let innerKont := RubyCore.Kont.recvK op1 [] .none .explicit
  let m0 := RubyCore.Machine.initOn RubyCore.Booted.heap
    (.send (some (.send (some (.int x)) op1 [] none)) op2 [.int y] none)
  let m1 := RubyCore.Interp.withKont m0
    (.eval (.send (some (.int x)) op1 [] none)) outerKont
  let m2 := RubyCore.Interp.withKont m1 (.eval (.int x)) innerKont
  let m3 := RubyCore.Interp.withCtl m2 (.value (.int x))
  let m3base := { m3 with kont := [outerKont] }
  let m4 := RubyCore.Interp.withCtl m3base (.value (.int result1))
  let m4base := { m4 with kont := [] }
  let m5 := RubyCore.Interp.withKont m4base (.eval (.int y))
    (RubyCore.Kont.argsK (.int result1) .explicit op2 [] [] .none)
  let m6 := RubyCore.Interp.withCtl m5 (.value (.int y))
  let m6base := { m6 with kont := [] }
  let m7 := RubyCore.Interp.withCtl m6base (.value (.int result))
  have h1 : RubyCore.Interp.stepFn m0 = .next m1 := by
    change RubyCore.Interp.evalExpr m0
      (.send (some (.send (some (.int x)) op1 [] none)) op2 [.int y] none) =
        .next m1
    simp [RubyCore.Interp.evalExpr, m1, outerKont, RubyCore.Interp.withKont]
  have h2 : RubyCore.Interp.stepFn m1 = .next m2 := by
    change RubyCore.Interp.evalExpr m1 (.send (some (.int x)) op1 [] none) =
      .next m2
    simp [RubyCore.Interp.evalExpr, m2, innerKont, RubyCore.Interp.withKont]
  have h3 : RubyCore.Interp.stepFn m2 = .next m3 := by
    change RubyCore.Interp.evalExpr m2 (.int x) = .next m3
    simp [RubyCore.Interp.evalExpr, m3, RubyCore.Interp.withCtl]
  have h4 : RubyCore.Interp.stepFn m3 = .next m4 := by
    have hdispatch' := hdispatch1 m3base rfl rfl
    change RubyCore.Interp.startArgs m3base (.int x) .explicit op1
      [] [] .none = .next m4
    simpa [m3base, m4, RubyCore.Interp.startArgs,
      RubyCore.Interp.finishSend] using hdispatch'
  have h5 : RubyCore.Interp.stepFn m4 = .next m5 := by
    change RubyCore.Interp.startArgs m4base (.int result1) .explicit op2
      [] [.int y] .none = .next m5
    simp [m5, m4base, RubyCore.Interp.startArgs, RubyCore.Interp.withKont]
  have h6 : RubyCore.Interp.stepFn m5 = .next m6 := by
    change RubyCore.Interp.evalExpr m5 (.int y) = .next m6
    simp [RubyCore.Interp.evalExpr, m6, RubyCore.Interp.withCtl]
  have h7 : RubyCore.Interp.stepFn m6 = .next m7 := by
    have hdispatch' := hdispatch2 m6base rfl rfl
    change RubyCore.Interp.startArgs m6base (.int result1) .explicit op2
      [.int y] [] .none = .next m7
    simpa [m7, RubyCore.Interp.startArgs,
      RubyCore.Interp.finishSend] using hdispatch'
  calc
    RubyCore.Interp.run 8 m0 = RubyCore.Interp.run 7 m1 := by
      rw [RubyCore.Interp.run]
      simp [h1]
    _ = RubyCore.Interp.run 6 m2 := by
      rw [RubyCore.Interp.run]
      simp [h2]
    _ = RubyCore.Interp.run 5 m3 := by
      rw [RubyCore.Interp.run]
      simp [h3]
    _ = RubyCore.Interp.run 4 m4 := by
      rw [RubyCore.Interp.run]
      simp [h4]
    _ = RubyCore.Interp.run 3 m5 := by
      rw [RubyCore.Interp.run]
      simp [h5]
    _ = RubyCore.Interp.run 2 m6 := by
      rw [RubyCore.Interp.run]
      simp [h6]
    _ = RubyCore.Interp.run 1 m7 := by
      rw [RubyCore.Interp.run]
      simp [h7]
    _ = .value (.int result) m7 := by
      rw [RubyCore.Interp.run]
      have hdone : RubyCore.Interp.stepFn m7 = .done (.int result) m7 := by
        change RubyCore.Interp.applyKont m7 (.int result) =
          .done (.int result) m7
        simp [RubyCore.Interp.applyKont, m7, m6base, m6, m5, m4base,
          m4, m3base, m3, m2, m1, m0, RubyCore.Interp.withCtl,
          RubyCore.Interp.withKont]
      simp [hdone]

/-- CESK evaluates binary-send arguments left to right. This theorem closes
the right-nested three-literal case and keeps both dispatches parametric, so
it can be reused for any pair of proved Integer methods. -/
theorem rubyCore_runs_right_nested_integer_send (op1 op2 : String)
    (x y z result2 result : Int)
    (hdispatchInner : ∀ m, m.heap = RubyCore.Booted.heap →
      (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
      RubyCore.Interp.invoke m (.int y) .explicit op2 [.int z] none =
        .next (RubyCore.Interp.withCtl m (.value (.int result2))))
    (hdispatchOuter : ∀ m, m.heap = RubyCore.Booted.heap →
      (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
      RubyCore.Interp.invoke m (.int x) .explicit op1 [.int result2] none =
        .next (RubyCore.Interp.withCtl m (.value (.int result)))) :
    RubyCore.Interp.run 10
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send (some (.int x)) op1
            [.send (some (.int y)) op2 [.int z] none] none)) =
      .value (.int result)
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send (some (.int x)) op1
              [.send (some (.int y)) op2 [.int z] none] none) with
          ctl := .value (.int result) } := by
  let outerArgs := RubyCore.Kont.argsK (.int x) .explicit op1 [] [] .none
  let innerRecv := RubyCore.Kont.recvK op2 [.int z] .none .explicit
  let innerArgs := RubyCore.Kont.argsK (.int y) .explicit op2 [] [] .none
  let m0 := RubyCore.Machine.initOn RubyCore.Booted.heap
    (.send (some (.int x)) op1
      [.send (some (.int y)) op2 [.int z] none] none)
  let m1 := RubyCore.Interp.withKont m0 (.eval (.int x))
    (.recvK op1 [.send (some (.int y)) op2 [.int z] none] .none .explicit)
  let m2 := RubyCore.Interp.withCtl m1 (.value (.int x))
  let m2base := { m2 with kont := [] }
  let m3 := RubyCore.Interp.withKont m2base
    (.eval (.send (some (.int y)) op2 [.int z] none)) outerArgs
  let m4 := RubyCore.Interp.withKont m3 (.eval (.int y)) innerRecv
  let m5 := RubyCore.Interp.withCtl m4 (.value (.int y))
  let m5base := { m5 with kont := [outerArgs] }
  let m6 := RubyCore.Interp.withKont m5base (.eval (.int z)) innerArgs
  let m7 := RubyCore.Interp.withCtl m6 (.value (.int z))
  let m7base := { m7 with kont := [outerArgs] }
  let m8 := RubyCore.Interp.withCtl m7base (.value (.int result2))
  let m8base := { m8 with kont := [] }
  let m9 := RubyCore.Interp.withCtl m8base (.value (.int result))
  have h1 : RubyCore.Interp.stepFn m0 = .next m1 := by
    change RubyCore.Interp.evalExpr m0
      (.send (some (.int x)) op1
        [.send (some (.int y)) op2 [.int z] none] none) = .next m1
    simp [RubyCore.Interp.evalExpr, m1, RubyCore.Interp.withKont]
  have h2 : RubyCore.Interp.stepFn m1 = .next m2 := by
    change RubyCore.Interp.evalExpr m1 (.int x) = .next m2
    simp [RubyCore.Interp.evalExpr, m2, RubyCore.Interp.withCtl]
  have h3 : RubyCore.Interp.stepFn m2 = .next m3 := by
    change RubyCore.Interp.startArgs m2base (.int x) .explicit op1 []
      [.send (some (.int y)) op2 [.int z] none] .none = .next m3
    simp [RubyCore.Interp.startArgs, m3, m2base, outerArgs,
      RubyCore.Interp.withKont]
  have h4 : RubyCore.Interp.stepFn m3 = .next m4 := by
    change RubyCore.Interp.evalExpr m3
      (.send (some (.int y)) op2 [.int z] none) = .next m4
    simp [RubyCore.Interp.evalExpr, m4, innerRecv, RubyCore.Interp.withKont]
  have h5 : RubyCore.Interp.stepFn m4 = .next m5 := by
    change RubyCore.Interp.evalExpr m4 (.int y) = .next m5
    simp [RubyCore.Interp.evalExpr, m5, RubyCore.Interp.withCtl]
  have h6 : RubyCore.Interp.stepFn m5 = .next m6 := by
    change RubyCore.Interp.startArgs m5base (.int y) .explicit op2 []
      [.int z] .none = .next m6
    simp [RubyCore.Interp.startArgs, m6, m5base, m5, m4, m3,
      m2base, m2, m1, m0, innerArgs, outerArgs,
      RubyCore.Interp.withKont, RubyCore.Machine.initOn]
  have h7 : RubyCore.Interp.stepFn m6 = .next m7 := by
    change RubyCore.Interp.evalExpr m6 (.int z) = .next m7
    simp [RubyCore.Interp.evalExpr, m7, RubyCore.Interp.withCtl]
  have h8 : RubyCore.Interp.stepFn m7 = .next m8 := by
    have hdispatch := hdispatchInner m7base rfl rfl
    change RubyCore.Interp.startArgs m7base (.int y) .explicit op2
      [.int z] [] .none = .next m8
    simpa [m8, RubyCore.Interp.startArgs, RubyCore.Interp.finishSend]
      using hdispatch
  have h9 : RubyCore.Interp.stepFn m8 = .next m9 := by
    have hdispatch := hdispatchOuter m8base rfl rfl
    change RubyCore.Interp.startArgs m8base (.int x) .explicit op1
      [.int result2] [] .none = .next m9
    simpa [m9, RubyCore.Interp.startArgs, RubyCore.Interp.finishSend]
      using hdispatch
  calc
    RubyCore.Interp.run 10 m0 = RubyCore.Interp.run 9 m1 := by
      rw [RubyCore.Interp.run]
      simp [h1]
    _ = RubyCore.Interp.run 8 m2 := by
      rw [RubyCore.Interp.run]
      simp [h2]
    _ = RubyCore.Interp.run 7 m3 := by
      rw [RubyCore.Interp.run]
      simp [h3]
    _ = RubyCore.Interp.run 6 m4 := by
      rw [RubyCore.Interp.run]
      simp [h4]
    _ = RubyCore.Interp.run 5 m5 := by
      rw [RubyCore.Interp.run]
      simp [h5]
    _ = RubyCore.Interp.run 4 m6 := by
      rw [RubyCore.Interp.run]
      simp [h6]
    _ = RubyCore.Interp.run 3 m7 := by
      rw [RubyCore.Interp.run]
      simp [h7]
    _ = RubyCore.Interp.run 2 m8 := by
      rw [RubyCore.Interp.run]
      simp [h8]
    _ = RubyCore.Interp.run 1 m9 := by
      rw [RubyCore.Interp.run]
      simp [h9]
    _ = .value (.int result) m9 := by
      rw [RubyCore.Interp.run]
      have hdone : RubyCore.Interp.stepFn m9 = .done (.int result) m9 := by
        change RubyCore.Interp.applyKont m9 (.int result) =
          .done (.int result) m9
        simp [RubyCore.Interp.applyKont, m9, m8base, m8, m7base, m7,
          m6, m5base, m5, m4, m3, m2base, m2, m1, m0,
          RubyCore.Interp.withCtl, RubyCore.Interp.withKont,
          RubyCore.Machine.initOn]
      simp [hdone]

/-- Every supported pair of Integer operators evaluates through the CESK
machine when the inner operation appears in the outer send's argument. -/
theorem rubyCore_runs_integer_binary_right_pair (opOuter opInner : IntBinaryOp)
    (x y z : Int) :
    RubyCore.Interp.run 10
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send (some (.int x)) opOuter.methodName
            [.send (some (.int y)) opInner.methodName [.int z] none] none)) =
      .value (.int (opOuter.apply x (opInner.apply y z)))
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send (some (.int x)) opOuter.methodName
              [.send (some (.int y)) opInner.methodName [.int z] none] none) with
          ctl := .value (.int (opOuter.apply x (opInner.apply y z))) } := by
  apply rubyCore_runs_right_nested_integer_send
    opOuter.methodName opInner.methodName x y z (opInner.apply y z)
      (opOuter.apply x (opInner.apply y z))
  · intro m hheap hself
    exact booted_integer_binary_invoke_for opInner m hheap hself y z
  · intro m hheap hself
    exact booted_integer_binary_invoke_for opOuter m hheap hself x
      (opInner.apply y z)

/-- Three-layer agreement for every pair of supported integer operations in a
right-nested tree `x opOuter (y opInner z)`, universally over all integers. -/
theorem integer_binary_right_pair_three_semantics
    (opOuter opInner : IntBinaryOp) (x y z : Int) :
    let expr := opOuter.expr (.lit x) (opInner.expr (.lit y) (.lit z))
    evalCore {} expr.height [] expr.toStatic = .ok (.int expr.value) ∧
    evalRuby {} expr.height [] (compileExpr expr.toStatic) =
      .ok (.int expr.value) ∧
    RubyCore.Interp.run 10
        (RubyCore.Machine.initOn RubyCore.Booted.heap expr.toRubyCore) =
      .value (.int expr.value)
        { RubyCore.Machine.initOn RubyCore.Booted.heap expr.toRubyCore with
          ctl := .value (.int expr.value) } := by
  let expr := opOuter.expr (.lit x) (opInner.expr (.lit y) (.lit z))
  have hcore := intExpr_evalCore_of_height expr expr.height (Nat.le_refl _)
  have hruby := intExpr_evalRuby_of_height expr expr.height (Nat.le_refl _)
  have hcesk := rubyCore_runs_integer_binary_right_pair opOuter opInner x y z
  refine ⟨hcore, hruby, ?_⟩
  cases opOuter <;> cases opInner <;>
    simpa [expr, IntBinaryOp.expr, IntExpr.toRubyCore, IntExpr.value,
      IntBinaryOp.methodName, IntBinaryOp.apply] using hcesk

/-- CESK composition for two left-associated integer binary sends. This
generalizes the unary-receiver case by evaluating the inner argument under an
outer receiver continuation before dispatching either operation. -/
theorem rubyCore_runs_left_nested_integer_binary_send (op1 op2 : String)
    (x y z result1 result : Int)
    (hdispatch1 : ∀ m, m.heap = RubyCore.Booted.heap →
      (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
      RubyCore.Interp.invoke m (.int x) .explicit op1 [.int y] none =
        .next (RubyCore.Interp.withCtl m (.value (.int result1))))
    (hdispatch2 : ∀ m, m.heap = RubyCore.Booted.heap →
      (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId →
      RubyCore.Interp.invoke m (.int result1) .explicit op2 [.int z] none =
        .next (RubyCore.Interp.withCtl m (.value (.int result)))) :
    RubyCore.Interp.run 10
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send
            (some (.send (some (.int x)) op1 [.int y] none))
            op2 [.int z] none)) =
      .value (.int result)
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send
              (some (.send (some (.int x)) op1 [.int y] none))
              op2 [.int z] none) with
          ctl := .value (.int result) } := by
  let outerKont := RubyCore.Kont.recvK op2 [.int z] .none .explicit
  let innerKont := RubyCore.Kont.recvK op1 [.int y] .none .explicit
  let m0 := RubyCore.Machine.initOn RubyCore.Booted.heap
    (.send (some (.send (some (.int x)) op1 [.int y] none))
      op2 [.int z] none)
  let m1 := RubyCore.Interp.withKont m0
    (.eval (.send (some (.int x)) op1 [.int y] none)) outerKont
  let m2 := RubyCore.Interp.withKont m1 (.eval (.int x)) innerKont
  let m3 := RubyCore.Interp.withCtl m2 (.value (.int x))
  let m3base := { m3 with kont := [outerKont] }
  let m4 := RubyCore.Interp.withKont m3base (.eval (.int y))
    (.argsK (.int x) .explicit op1 [] [] .none)
  let m5 := RubyCore.Interp.withCtl m4 (.value (.int y))
  let m5base := { m5 with kont := [outerKont] }
  let m6 := RubyCore.Interp.withCtl m5base (.value (.int result1))
  let m6base := { m6 with kont := [] }
  let m7 := RubyCore.Interp.withKont m6base (.eval (.int z))
    (.argsK (.int result1) .explicit op2 [] [] .none)
  let m8 := RubyCore.Interp.withCtl m7 (.value (.int z))
  let m8base := { m8 with kont := [] }
  let m9 := RubyCore.Interp.withCtl m8base (.value (.int result))
  have h1 : RubyCore.Interp.stepFn m0 = .next m1 := by
    change RubyCore.Interp.evalExpr m0
      (.send (some (.send (some (.int x)) op1 [.int y] none))
        op2 [.int z] none) = .next m1
    simp [RubyCore.Interp.evalExpr, m1, outerKont, RubyCore.Interp.withKont]
  have h2 : RubyCore.Interp.stepFn m1 = .next m2 := by
    change RubyCore.Interp.evalExpr m1
      (.send (some (.int x)) op1 [.int y] none) = .next m2
    simp [RubyCore.Interp.evalExpr, m2, innerKont, RubyCore.Interp.withKont]
  have h3 : RubyCore.Interp.stepFn m2 = .next m3 := by
    change RubyCore.Interp.evalExpr m2 (.int x) = .next m3
    simp [RubyCore.Interp.evalExpr, m3, RubyCore.Interp.withCtl]
  have h4 : RubyCore.Interp.stepFn m3 = .next m4 := by
    change RubyCore.Interp.startArgs m3base (.int x) .explicit op1
      [] [.int y] .none = .next m4
    simp [RubyCore.Interp.startArgs, m4, m3base, m3, m2, m1, m0,
      innerKont, outerKont, RubyCore.Interp.withKont,
      RubyCore.Machine.initOn]
  have h5 : RubyCore.Interp.stepFn m4 = .next m5 := by
    change RubyCore.Interp.evalExpr m4 (.int y) = .next m5
    simp [RubyCore.Interp.evalExpr, m5, RubyCore.Interp.withCtl]
  have h6 : RubyCore.Interp.stepFn m5 = .next m6 := by
    have hdispatch' := hdispatch1 m5base rfl rfl
    change RubyCore.Interp.startArgs m5base (.int x) .explicit op1
      [.int y] [] .none = .next m6
    simpa [m6, m5base, m5, m4, m3base, m3, m2, m1, m0,
      RubyCore.Interp.startArgs, RubyCore.Interp.finishSend,
      RubyCore.Machine.initOn] using hdispatch'
  have h7 : RubyCore.Interp.stepFn m6 = .next m7 := by
    change RubyCore.Interp.startArgs m6base (.int result1) .explicit op2
      [] [.int z] .none = .next m7
    simp [RubyCore.Interp.startArgs, m7, m6base, m6, m5base, m5,
      m4, m3base, m3, m2, m1, m0, outerKont, RubyCore.Interp.withKont,
      RubyCore.Machine.initOn]
  have h8 : RubyCore.Interp.stepFn m7 = .next m8 := by
    change RubyCore.Interp.evalExpr m7 (.int z) = .next m8
    simp [RubyCore.Interp.evalExpr, m8, RubyCore.Interp.withCtl]
  have h9 : RubyCore.Interp.stepFn m8 = .next m9 := by
    have hdispatch' := hdispatch2 m8base rfl rfl
    change RubyCore.Interp.startArgs m8base (.int result1) .explicit op2
      [.int z] [] .none = .next m9
    simpa [m9, m8base, m8, m7, m6base, m6, m5base, m5, m4,
      m3base, m3, m2, m1, m0, RubyCore.Interp.startArgs,
      RubyCore.Interp.finishSend, RubyCore.Machine.initOn] using hdispatch'
  calc
    RubyCore.Interp.run 10 m0 = RubyCore.Interp.run 9 m1 := by
      rw [RubyCore.Interp.run]
      simp [h1]
    _ = RubyCore.Interp.run 8 m2 := by
      rw [RubyCore.Interp.run]
      simp [h2]
    _ = RubyCore.Interp.run 7 m3 := by
      rw [RubyCore.Interp.run]
      simp [h3]
    _ = RubyCore.Interp.run 6 m4 := by
      rw [RubyCore.Interp.run]
      simp [h4]
    _ = RubyCore.Interp.run 5 m5 := by
      rw [RubyCore.Interp.run]
      simp [h5]
    _ = RubyCore.Interp.run 4 m6 := by
      rw [RubyCore.Interp.run]
      simp [h6]
    _ = RubyCore.Interp.run 3 m7 := by
      rw [RubyCore.Interp.run]
      simp [h7]
    _ = RubyCore.Interp.run 2 m8 := by
      rw [RubyCore.Interp.run]
      simp [h8]
    _ = RubyCore.Interp.run 1 m9 := by
      rw [RubyCore.Interp.run]
      simp [h9]
    _ = .value (.int result) m9 := by
      rw [RubyCore.Interp.run]
      have hdone : RubyCore.Interp.stepFn m9 = .done (.int result) m9 := by
        change RubyCore.Interp.applyKont m9 (.int result) =
          .done (.int result) m9
        simp [RubyCore.Interp.applyKont, m9, m8base, m8, m7, m6base,
          m6, m5base, m5, m4, m3base, m3, m2, m1, m0,
          RubyCore.Interp.withCtl, RubyCore.Interp.withKont,
          RubyCore.Machine.initOn]
      simp [hdone]

/-- Every pair of supported Integer binary methods composes through the full
CESK evaluator for all three integer operands. -/
theorem rubyCore_runs_integer_binary_pair (op1 op2 : IntBinaryOp)
    (x y z : Int) :
    RubyCore.Interp.run 10
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send
            (some (.send (some (.int x)) op1.methodName [.int y] none))
            op2.methodName [.int z] none)) =
      .value (.int (op2.apply (op1.apply x y) z))
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send
              (some (.send (some (.int x)) op1.methodName [.int y] none))
              op2.methodName [.int z] none) with
          ctl := .value (.int (op2.apply (op1.apply x y) z)) } := by
  apply rubyCore_runs_left_nested_integer_binary_send
    op1.methodName op2.methodName x y z (op1.apply x y)
      (op2.apply (op1.apply x y) z)
  · intro m hheap hself
    exact booted_integer_binary_invoke_for op1 m hheap hself x y
  · intro m hheap hself
    exact booted_integer_binary_invoke_for op2 m hheap hself (op1.apply x y) z

/-- Concrete nested addition theorem, universal over all integer operands.
The receiver and argument of the outer send are both evaluated by CESK. -/
theorem rubyCore_runs_integer_add_add (x y z : Int) :
    RubyCore.Interp.run 10
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send
            (some (.send (some (.int x)) "+" [.int y] none))
            "+" [.int z] none)) =
      .value (.int ((x + y) + z))
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send
              (some (.send (some (.int x)) "+" [.int y] none))
              "+" [.int z] none) with
          ctl := .value (.int ((x + y) + z)) } := by
  apply rubyCore_runs_left_nested_integer_binary_send "+" "+"
    x y z (x + y) ((x + y) + z)
  · intro m hheap hself
    exact booted_integer_plus_invoke_for m hheap hself x y
  · intro m hheap hself
    exact booted_integer_plus_invoke_for m hheap hself (x + y) z

/-- End-to-end nested `(-x) + y` execution for every integer pair. -/
theorem rubyCore_runs_integer_neg_add (x y : Int) :
    RubyCore.Interp.run 8
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send
            (some (.send (some (.int x)) "-@" [] none))
            "+" [.int y] none)) =
      .value (.int (-x + y))
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send
              (some (.send (some (.int x)) "-@" [] none))
              "+" [.int y] none) with
          ctl := .value (.int (-x + y)) } := by
  apply rubyCore_runs_nested_integer_send "-@" "+" x y (-x) (-x + y)
  · intro m hheap hself
    exact booted_integer_neg_invoke_for m hheap hself x
  · intro m hheap hself
    exact booted_integer_plus_invoke_for m hheap hself (-x) y

/-- A nested integer expression preserves its result through all three
execution layers for every pair of inputs. -/
theorem integer_neg_add_three_semantics (x y : Int) :
    evalCore {} 3 []
        (.prim .intAdd
          [.prim .intNeg [.lit (.int x)], .lit (.int y)]) =
      .ok (.int (-x + y)) ∧
    evalRuby {} 3 []
        (compileExpr (.prim .intAdd
          [.prim .intNeg [.lit (.int x)], .lit (.int y)])) =
      .ok (.int (-x + y)) ∧
    RubyCore.Interp.run 8
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send
            (some (.send (some (.int x)) "-@" [] none))
            "+" [.int y] none)) =
      .value (.int (-x + y))
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send
              (some (.send (some (.int x)) "-@" [] none))
              "+" [.int y] none) with
          ctl := .value (.int (-x + y)) } := by
  have hCore : evalCore {} 3 []
      (.prim .intAdd
        [.prim .intNeg [.lit (.int x)], .lit (.int y)]) =
      .ok (.int (-x + y)) := by
    simp [evalCore, coreSemantics, Semantics.eval, Semantics.evalList,
      evalPrim, evalLit, bind, Except.bind] <;> decide
  have hRuby := compileExpr_sound {} 3 []
    (.prim .intAdd [.prim .intNeg [.lit (.int x)], .lit (.int y)])
    (.int (-x + y)) hCore
  refine ⟨hCore, ?_, rubyCore_runs_integer_neg_add x y⟩
  simpa [compileProg, Program.map, compileEnv, mapEnv, compileVal] using hRuby

/-- The left-associated addition tree agrees through static Core, generated
Ruby AST evaluation, and the full RubyCore CESK run for every integer triple. -/
theorem integer_add_add_three_semantics (x y z : Int) :
    evalCore {} 3 []
        (.prim .intAdd
          [.prim .intAdd [.lit (.int x), .lit (.int y)], .lit (.int z)]) =
      .ok (.int ((x + y) + z)) ∧
    evalRuby {} 3 []
        (compileExpr (.prim .intAdd
          [.prim .intAdd [.lit (.int x), .lit (.int y)], .lit (.int z)])) =
      .ok (.int ((x + y) + z)) ∧
    RubyCore.Interp.run 10
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send
            (some (.send (some (.int x)) "+" [.int y] none))
            "+" [.int z] none)) =
      .value (.int ((x + y) + z))
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send
              (some (.send (some (.int x)) "+" [.int y] none))
              "+" [.int z] none) with
          ctl := .value (.int ((x + y) + z)) } := by
  have hCore := intExpr_evalCore_of_height
    (.add (.add (.lit x) (.lit y)) (.lit z)) 3 (by simp [IntExpr.height])
  have hRuby := intExpr_evalRuby_of_height
    (.add (.add (.lit x) (.lit y)) (.lit z)) 3 (by simp [IntExpr.height])
  refine ⟨?_, ?_, rubyCore_runs_integer_add_add x y z⟩
  · simpa [IntExpr.toStatic, IntExpr.value] using hCore
  · simpa [IntExpr.toStatic, IntExpr.value, IntExpr.toRubyCore,
      compileExpr] using hRuby

/-- All nine ordered pairs of addition, subtraction, and multiplication agree
across Core, the generated Ruby AST evaluator, and RubyCore CESK. -/
theorem integer_binary_pair_three_semantics
    (op1 op2 : IntBinaryOp) (x y z : Int) :
    evalCore {} 3 []
        ((op2.expr (op1.expr (.lit x) (.lit y)) (.lit z)).toStatic) =
      .ok (.int (op2.apply (op1.apply x y) z)) ∧
    evalRuby {} 3 []
        (compileExpr ((op2.expr (op1.expr (.lit x) (.lit y)) (.lit z)).toStatic)) =
      .ok (.int (op2.apply (op1.apply x y) z)) ∧
    RubyCore.Interp.run 10
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send
            (some (.send (some (.int x)) op1.methodName [.int y] none))
            op2.methodName [.int z] none)) =
      .value (.int (op2.apply (op1.apply x y) z))
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send
              (some (.send (some (.int x)) op1.methodName [.int y] none))
              op2.methodName [.int z] none) with
          ctl := .value (.int (op2.apply (op1.apply x y) z)) } := by
  let e := op2.expr (op1.expr (.lit x) (.lit y)) (.lit z)
  have hheight : e.height ≤ 3 := by
    cases op1 <;> cases op2 <;> simp [e, IntBinaryOp.expr, IntExpr.height]
  have hvalue : e.value = op2.apply (op1.apply x y) z := by
    cases op1 <;> cases op2 <;> rfl
  have hCore := intExpr_evalCore_of_height e 3 hheight
  have hRuby := intExpr_evalRuby_of_height e 3 hheight
  refine ⟨?_, ?_, rubyCore_runs_integer_binary_pair op1 op2 x y z⟩
  · change evalCore {} 3 [] e.toStatic =
      .ok (.int (op2.apply (op1.apply x y) z))
    rw [← hvalue]
    exact hCore
  · change evalRuby {} 3 [] (compileExpr e.toStatic) =
      .ok (.int (op2.apply (op1.apply x y) z))
    rw [← hvalue]
    exact hRuby

/-- End-to-end CESK execution for Integer#- reaches RubyCore's native method
lookup and dispatch before returning the mathematical difference. -/
theorem rubyCore_runs_integer_sub (x y : Int) :
    RubyCore.Interp.run 8
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send (some (.int x)) "-" [.int y] none)) =
      .value (.int (x - y))
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send (some (.int x)) "-" [.int y] none) with
          ctl := .value (.int (x - y)) } := by
  apply rubyCore_runs_integer_binary_send "-" x y (x - y)
  intro m hheap hself
  exact booted_integer_minus_invoke_for m hheap hself x y

/-- End-to-end CESK execution for Integer#* reaches RubyCore's native method
lookup and dispatch before returning the mathematical product. -/
theorem rubyCore_runs_integer_mul (x y : Int) :
    RubyCore.Interp.run 8
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send (some (.int x)) "*" [.int y] none)) =
      .value (.int (x * y))
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send (some (.int x)) "*" [.int y] none) with
          ctl := .value (.int (x * y)) } := by
  apply rubyCore_runs_integer_binary_send "*" x y (x * y)
  intro m hheap hself
  exact booted_integer_mul_invoke_for m hheap hself x y

/-- Integer addition execution is independent of the preloaded global,
numeric-literal, and feature-program tables. The only boot data consulted by
dispatch is the heap and the top-level caller frame. -/
theorem rubyCore_runs_integer_add_with_boot_tables
    (globals : List (String × Value))
    (numericLiterals : List (String × Value))
    (featurePrograms : List (String × RubyCore.Expr)) (x y : Int) :
    RubyCore.Interp.run 8
        ({ RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send (some (.int x)) "+" [.int y] none) with
          globals := globals, numericLiterals := numericLiterals,
          featurePrograms := featurePrograms }) =
      .value (.int (x + y))
        { { RubyCore.Machine.initOn RubyCore.Booted.heap
              (.send (some (.int x)) "+" [.int y] none) with
            globals := globals, numericLiterals := numericLiterals,
            featurePrograms := featurePrograms } with
          ctl := .value (.int (x + y)) } := by
  let m0 : DynamicMachine :=
    { RubyCore.Machine.initOn RubyCore.Booted.heap
        (.send (some (.int x)) "+" [.int y] none) with
      globals := globals, numericLiterals := numericLiterals,
      featurePrograms := featurePrograms }
  let m1 := RubyCore.Interp.withKont m0 (.eval (.int x))
    (.recvK "+" [.int y] .none .explicit)
  let m2 := RubyCore.Interp.withCtl m1 (.value (.int x))
  let m3base := { m2 with kont := [] }
  let m3 := RubyCore.Interp.withKont m3base (.eval (.int y))
    (.argsK (.int x) .explicit "+" [] [] .none)
  let m4 := RubyCore.Interp.withCtl m3 (.value (.int y))
  let m5 := { m4 with kont := [] }
  let m6 := RubyCore.Interp.withCtl m5 (.value (.int (x + y)))
  have h1 : RubyCore.Interp.stepFn m0 = .next m1 := by
    change RubyCore.Interp.evalExpr m0
      (.send (some (.int x)) "+" [.int y] none) = .next m1
    simp [RubyCore.Interp.evalExpr, m1, m0, RubyCore.Interp.withKont]
  have h2 : RubyCore.Interp.stepFn m1 = .next m2 := by
    change RubyCore.Interp.evalExpr m1 (.int x) = .next m2
    simp [RubyCore.Interp.evalExpr, m2, m1, m0, RubyCore.Interp.withCtl,
      RubyCore.Interp.withKont]
  have h3 : RubyCore.Interp.stepFn m2 = .next m3 := by
    change RubyCore.Interp.startArgs { m2 with kont := [] }
      (.int x) .explicit "+" [] [.int y] .none = .next m3
    simp [RubyCore.Interp.startArgs, m3, m3base, m2, m1, m0,
      RubyCore.Interp.withKont, RubyCore.Interp.withCtl]
  have h4 : RubyCore.Interp.stepFn m3 = .next m4 := by
    change RubyCore.Interp.evalExpr m3 (.int y) = .next m4
    simp [RubyCore.Interp.evalExpr, m4, m3, m3base, m2, m1, m0,
      RubyCore.Interp.withCtl, RubyCore.Interp.withKont]
  have h5 : RubyCore.Interp.stepFn m4 = .next m6 := by
    have hdispatch : RubyCore.Interp.invoke m5 (.int x) .explicit "+"
        [.int y] none = .next (RubyCore.Interp.withCtl m5
          (.value (.int (x + y)))) := by
      apply booted_integer_plus_invoke_for m5
      · rfl
      · rfl
    change RubyCore.Interp.startArgs m5 (.int x) .explicit "+"
      [.int y] [] .none = .next m6
    simpa [m6, RubyCore.Interp.startArgs, RubyCore.Interp.finishSend] using hdispatch
  calc
    RubyCore.Interp.run 8 m0 = RubyCore.Interp.run 7 m1 := by
      rw [RubyCore.Interp.run]
      simp [h1]
    _ = RubyCore.Interp.run 6 m2 := by
      rw [RubyCore.Interp.run]
      simp [h2]
    _ = RubyCore.Interp.run 5 m3 := by
      rw [RubyCore.Interp.run]
      simp [h3]
    _ = RubyCore.Interp.run 4 m4 := by
      rw [RubyCore.Interp.run]
      simp [h4]
    _ = RubyCore.Interp.run 3 m6 := by
      rw [RubyCore.Interp.run]
      simp [h5]
    _ = .value (.int (x + y)) m6 := by
      rw [RubyCore.Interp.run]
      have hdone : RubyCore.Interp.stepFn m6 =
          .done (.int (x + y)) m6 := by
        change RubyCore.Interp.applyKont m6 (.int (x + y)) =
          .done (.int (x + y)) m6
        simp [RubyCore.Interp.applyKont, m6, m5, m4, m3, m3base, m2, m1,
          m0, RubyCore.Interp.withCtl, RubyCore.Interp.withKont]
      simp [hdone]

/-- The actual `Prelude.initOnBooted` machine uses ruby-lean's generated
prelude tables, but addition needs only its pinned boot heap and top frame. -/
theorem rubyCore_initOnBooted_runs_integer_add (x y : Int)
    (featurePrograms : List (String × RubyCore.Expr))
    (hfeatures : RubyCore.Prelude.features = .ok featurePrograms) :
    RubyCore.Interp.run 8
        (match RubyCore.Prelude.initOnBooted
          (.send (some (.int x)) "+" [.int y] none) with
         | .error _ => RubyCore.Machine.initOn RubyCore.Booted.heap .nil
         | .ok machine => machine) =
      .value (.int (x + y))
        { { RubyCore.Machine.initOn RubyCore.Booted.heap
              (.send (some (.int x)) "+" [.int y] none) with
            globals := RubyCore.Booted.globals,
            numericLiterals := RubyCore.Booted.numericLiterals,
            featurePrograms := featurePrograms } with
          ctl := .value (.int (x + y)) } := by
  rw [RubyCore.Prelude.initOnBooted, hfeatures]
  simp only [Except.bind, hfeatures]
  exact rubyCore_runs_integer_add_with_boot_tables
    RubyCore.Booted.globals RubyCore.Booted.numericLiterals featurePrograms x y

theorem integer_add_primitive_semantics (m : DynamicMachine) (x y : Int) :
    evalPrim .intAdd [.int x, .int y] = .ok (.int (x + y)) ∧
    evalRPrim (compilePrimOp .intAdd) [.int x, .int y] = .ok (.int (x + y)) ∧
    RubyCore.Builtins.runObjects "Integer#+" (.int x) [.int y] m =
      .ok (.int (x + y)) m := by
  constructor
  · rfl
  constructor
  · simp [compilePrimOp, evalRPrim]
  · exact integer_add_builtin_semantics m x y

/-- A first end-to-end semantic bridge: evaluating the static Core primitive,
its compiled Ruby AST, and the corresponding explicit `Integer#+` expression
on ruby-lean's CESK machine all produce the same mathematical result. The
theorem is intentionally limited to one closed integer operation; it does not
claim equivalence for arbitrary Ruby expressions or method lookup changes. -/
theorem integer_add_three_semantics (x y : Int) :
    evalCore {} 3 []
        (.prim .intAdd [.lit (.int x), .lit (.int y)]) =
      .ok (.int (x + y)) ∧
    evalRuby {} 3 []
        (compileExpr (.prim .intAdd [.lit (.int x), .lit (.int y)])) =
      .ok (.int (x + y)) ∧
    RubyCore.Interp.run 8
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send (some (.int x)) "+" [.int y] none)) =
      .value (.int (x + y))
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send (some (.int x)) "+" [.int y] none) with
          ctl := .value (.int (x + y)) } := by
  have hCore : evalCore {} 3 []
      (.prim .intAdd [.lit (.int x), .lit (.int y)]) =
      .ok (.int (x + y)) := by
    simp [evalCore, coreSemantics, Semantics.eval, Semantics.evalList,
      evalPrim, evalLit, bind, Except.bind]
  have hRuby := compileExpr_sound {} 3 []
    (.prim .intAdd [.lit (.int x), .lit (.int y)]) (.int (x + y)) hCore
  refine ⟨hCore, ?_, rubyCore_runs_integer_add x y⟩
  simpa [compileProg, Program.map, compileEnv, mapEnv, compileVal] using hRuby

/-- The primitive has the same algebraic law in all three execution layers.
This universal property is derived from the end-to-end bridge theorem rather
than from a finite set of test vectors. -/
theorem integer_add_commutative_three_semantics (x y : Int) :
    evalCore {} 3 []
        (.prim .intAdd [.lit (.int x), .lit (.int y)]) =
      evalCore {} 3 []
        (.prim .intAdd [.lit (.int y), .lit (.int x)]) ∧
    evalRuby {} 3 []
        (compileExpr (.prim .intAdd [.lit (.int x), .lit (.int y)])) =
      evalRuby {} 3 []
        (compileExpr (.prim .intAdd [.lit (.int y), .lit (.int x)])) ∧
    RubyCore.Interp.run 8
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send (some (.int x)) "+" [.int y] none)) =
      RubyCore.Interp.run 8
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send (some (.int y)) "+" [.int x] none)) := by
  obtain ⟨hCoreXY, hRubyXY, hCeskXY⟩ := integer_add_three_semantics x y
  obtain ⟨hCoreYX, hRubyYX, hCeskYX⟩ := integer_add_three_semantics y x
  refine ⟨?_, ?_, ?_⟩
  · rw [hCoreXY, hCoreYX, Int.add_comm]
  · rw [hRubyXY, hRubyYX, Int.add_comm]
  · rw [hCeskXY, hCeskYX, Int.add_comm]
    simp [RubyCore.Machine.initOn]

/-- Adding zero preserves the observed result in Core evaluation, generated
Ruby evaluation, and the RubyCore CESK machine for every integer input. -/
theorem integer_add_zero_three_semantics (x : Int) :
    evalCore {} 3 []
        (.prim .intAdd [.lit (.int x), .lit (.int 0)]) = .ok (.int x) ∧
    evalRuby {} 3 []
        (compileExpr (.prim .intAdd [.lit (.int x), .lit (.int 0)])) = .ok (.int x) ∧
    ∃ finalMachine,
      RubyCore.Interp.run 8
          (RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send (some (.int x)) "+" [.int 0] none)) =
        .value (.int x) finalMachine := by
  obtain ⟨hCore, hRuby, hCesk⟩ := integer_add_three_semantics x 0
  refine ⟨?_, ?_, ?_⟩
  · simpa using hCore
  · simpa using hRuby
  · exact ⟨_, by simpa using hCesk⟩

/-- Integer subtraction agrees at the primitive layer; the end-to-end CESK
bridge is stated separately in `integer_sub_three_semantics`. -/
theorem integer_sub_primitive_semantics (m : DynamicMachine) (x y : Int) :
    evalPrim .intSub [.int x, .int y] = .ok (.int (x - y)) ∧
    evalRPrim (compilePrimOp .intSub) [.int x, .int y] = .ok (.int (x - y)) ∧
    RubyCore.Builtins.runNumerics "Integer#-" (.int x) [.int y] m =
      .ok (.int (x - y)) m := by
  constructor
  · rfl
  constructor
  · simp [compilePrimOp, evalRPrim]
  · rfl

/-- Integer multiplication agrees at the primitive layer; the end-to-end CESK
bridge is stated separately in `integer_mul_three_semantics`. -/
theorem integer_mul_primitive_semantics (m : DynamicMachine) (x y : Int) :
    evalPrim .intMul [.int x, .int y] = .ok (.int (x * y)) ∧
    evalRPrim (compilePrimOp .intMul) [.int x, .int y] = .ok (.int (x * y)) ∧
    RubyCore.Builtins.runNumerics "Integer#*" (.int x) [.int y] m =
      .ok (.int (x * y)) m := by
  constructor
  · rfl
  constructor
  · simp [compilePrimOp, evalRPrim]
  · rfl

/-- Subtraction agrees across the static Core evaluator, compiled Ruby AST,
and ruby-lean CESK dispatch for every pair of integer operands. -/
theorem integer_sub_three_semantics (x y : Int) :
    evalCore {} 3 []
        (.prim .intSub [.lit (.int x), .lit (.int y)]) =
      .ok (.int (x - y)) ∧
    evalRuby {} 3 []
        (compileExpr (.prim .intSub [.lit (.int x), .lit (.int y)])) =
      .ok (.int (x - y)) ∧
    RubyCore.Interp.run 8
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send (some (.int x)) "-" [.int y] none)) =
      .value (.int (x - y))
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send (some (.int x)) "-" [.int y] none) with
          ctl := .value (.int (x - y)) } := by
  have hCore : evalCore {} 3 []
      (.prim .intSub [.lit (.int x), .lit (.int y)]) =
      .ok (.int (x - y)) := by
    simp [evalCore, coreSemantics, Semantics.eval, Semantics.evalList,
      evalPrim, evalLit, bind, Except.bind]
  have hRuby := compileExpr_sound {} 3 []
    (.prim .intSub [.lit (.int x), .lit (.int y)]) (.int (x - y)) hCore
  refine ⟨hCore, ?_, rubyCore_runs_integer_sub x y⟩
  simpa [compileProg, Program.map, compileEnv, mapEnv, compileVal] using hRuby

/-- Multiplication agrees across the static Core evaluator, compiled Ruby AST,
and ruby-lean CESK dispatch for every pair of integer operands. -/
theorem integer_mul_three_semantics (x y : Int) :
    evalCore {} 3 []
        (.prim .intMul [.lit (.int x), .lit (.int y)]) =
      .ok (.int (x * y)) ∧
    evalRuby {} 3 []
        (compileExpr (.prim .intMul [.lit (.int x), .lit (.int y)])) =
      .ok (.int (x * y)) ∧
    RubyCore.Interp.run 8
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send (some (.int x)) "*" [.int y] none)) =
      .value (.int (x * y))
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send (some (.int x)) "*" [.int y] none) with
          ctl := .value (.int (x * y)) } := by
  have hCore : evalCore {} 3 []
      (.prim .intMul [.lit (.int x), .lit (.int y)]) =
      .ok (.int (x * y)) := by
    simp [evalCore, coreSemantics, Semantics.eval, Semantics.evalList,
      evalPrim, evalLit, bind, Except.bind]
  have hRuby := compileExpr_sound {} 3 []
    (.prim .intMul [.lit (.int x), .lit (.int y)]) (.int (x * y)) hCore
  refine ⟨hCore, ?_, rubyCore_runs_integer_mul x y⟩
  simpa [compileProg, Program.map, compileEnv, mapEnv, compileVal] using hRuby

/-- Multiplication commutativity holds for the full three-layer execution,
including RubyCore CESK method lookup on the generated boot heap. -/
theorem integer_mul_commutative_three_semantics (x y : Int) :
    evalCore {} 3 []
        (.prim .intMul [.lit (.int x), .lit (.int y)]) =
      evalCore {} 3 []
        (.prim .intMul [.lit (.int y), .lit (.int x)]) ∧
    evalRuby {} 3 []
        (compileExpr (.prim .intMul [.lit (.int x), .lit (.int y)])) =
      evalRuby {} 3 []
        (compileExpr (.prim .intMul [.lit (.int y), .lit (.int x)])) ∧
    RubyCore.Interp.run 8
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send (some (.int x)) "*" [.int y] none)) =
      RubyCore.Interp.run 8
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send (some (.int y)) "*" [.int x] none)) := by
  obtain ⟨hCoreXY, hRubyXY, hCeskXY⟩ := integer_mul_three_semantics x y
  obtain ⟨hCoreYX, hRubyYX, hCeskYX⟩ := integer_mul_three_semantics y x
  refine ⟨?_, ?_, ?_⟩
  · rw [hCoreXY, hCoreYX, Int.mul_comm]
  · rw [hRubyXY, hRubyYX, Int.mul_comm]
  · rw [hCeskXY, hCeskYX, Int.mul_comm]
    simp [RubyCore.Machine.initOn]

/-- Subtracting zero preserves the final CESK observation as well as the
Core and generated-Ruby evaluator results for all integer inputs. -/
theorem integer_sub_zero_three_semantics (x : Int) :
    evalCore {} 3 []
        (.prim .intSub [.lit (.int x), .lit (.int 0)]) = .ok (.int x) ∧
    evalRuby {} 3 []
        (compileExpr (.prim .intSub [.lit (.int x), .lit (.int 0)])) =
      .ok (.int x) ∧
    ∃ finalMachine,
      RubyCore.Interp.run 8
          (RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send (some (.int x)) "-" [.int 0] none)) =
        .value (.int x) finalMachine := by
  obtain ⟨hCore, hRuby, hCesk⟩ := integer_sub_three_semantics x 0
  refine ⟨?_, ?_, ?_⟩
  · simpa using hCore
  · simpa using hRuby
  · exact ⟨_, by simpa using hCesk⟩

/-- Multiplication commutativity is a property of all three primitive
semantics, not a finite smoke-test result. -/
theorem integer_mul_commutative_primitive (m : DynamicMachine) (x y : Int) :
    evalPrim .intMul [.int x, .int y] = evalPrim .intMul [.int y, .int x] ∧
    evalRPrim (compilePrimOp .intMul) [.int x, .int y] =
      evalRPrim (compilePrimOp .intMul) [.int y, .int x] ∧
    RubyCore.Builtins.runNumerics "Integer#*" (.int x) [.int y] m =
      RubyCore.Builtins.runNumerics "Integer#*" (.int y) [.int x] m := by
  obtain ⟨hCoreXY, hRubyXY, hBuiltinXY⟩ := integer_mul_primitive_semantics m x y
  obtain ⟨hCoreYX, hRubyYX, hBuiltinYX⟩ := integer_mul_primitive_semantics m y x
  refine ⟨?_, ?_, ?_⟩
  · rw [hCoreXY, hCoreYX, Int.mul_comm]
  · rw [hRubyXY, hRubyYX, Int.mul_comm]
  · rw [hBuiltinXY, hBuiltinYX, Int.mul_comm]

/-- Subtracting zero preserves results in the Core evaluator, generated Ruby
evaluator, and ruby-lean's Integer#- builtin for every integer input. -/
theorem integer_sub_zero_primitive (m : DynamicMachine) (x : Int) :
    evalPrim .intSub [.int x, .int 0] = .ok (.int x) ∧
    evalRPrim (compilePrimOp .intSub) [.int x, .int 0] = .ok (.int x) ∧
    RubyCore.Builtins.runNumerics "Integer#-" (.int x) [.int 0] m =
      .ok (.int x) m := by
  obtain ⟨hCore, hRuby, hBuiltin⟩ := integer_sub_primitive_semantics m x 0
  exact ⟨by simpa using hCore, by simpa using hRuby, by simpa using hBuiltin⟩

/-- Unary negation agrees across the static primitive evaluator, emitted Ruby
primitive evaluator, and ruby-lean's complete builtin safety/dispatch path. -/
theorem integer_neg_primitive_semantics (m : DynamicMachine) (x : Int) :
    evalPrim .intNeg [.int x] = .ok (.int (-x)) ∧
    evalRPrim (compilePrimOp .intNeg) [.int x] = .ok (.int (-x)) ∧
    RubyCore.Builtins.run "Integer#-@" (.int x) [] m =
      .ok (.int (-x)) m := by
  exact ⟨rfl, by simp [compilePrimOp, evalRPrim], integer_neg_builtin_run m x⟩

/-- Closed integer negation preserves its result through static Core, the
generated Ruby evaluator, and RubyCore's booted-heap CESK execution. -/
theorem integer_neg_three_semantics (x : Int) :
    evalCore {} 2 [] (.prim .intNeg [.lit (.int x)]) = .ok (.int (-x)) ∧
    evalRuby {} 2 [] (compileExpr (.prim .intNeg [.lit (.int x)])) =
      .ok (.int (-x)) ∧
    RubyCore.Interp.run 6
        (RubyCore.Machine.initOn RubyCore.Booted.heap
          (.send (some (.int x)) "-@" [] none)) =
      .value (.int (-x))
        { RubyCore.Machine.initOn RubyCore.Booted.heap
            (.send (some (.int x)) "-@" [] none) with
          ctl := .value (.int (-x)) } := by
  have hCore : evalCore {} 2 [] (.prim .intNeg [.lit (.int x)]) =
      .ok (.int (-x)) := by
    simp [evalCore, coreSemantics, Semantics.eval, Semantics.evalList,
      evalPrim, evalLit, bind, Except.bind]
  have hRuby := compileExpr_sound {} 2 []
    (.prim .intNeg [.lit (.int x)]) (.int (-x)) hCore
  refine ⟨hCore, ?_, rubyCore_runs_integer_neg x⟩
  simpa [compileProg, Program.map, compileEnv, mapEnv, compileVal] using hRuby

end RubyLeanBridge
