import Std

namespace GenMatcherCapture

abbrev CapEnv := Nat → Int
abbrev IvarEnv := Nat → Option Int
abbrev ArgEnv := Nat → Int

inductive Expr where
  | actual
  | capture (slot : Nat)
  | ivar (slot : Nat)
  | lit (n : Int)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)
  | abs (a : Expr)
  deriving Repr, DecidableEq

inductive Cmp where
  | lt
  | le
  | gt
  | ge
  | eq
  | ne
  deriving Repr, DecidableEq

inductive Pred where
  | atom (cmp : Cmp) (lhs rhs : Expr)
  | conj (a b : Pred)
  | disj (a b : Pred)
  deriving Repr, DecidableEq

def iabs (n : Int) : Int :=
  if n < 0 then -n else n

def evalExpr (caps : CapEnv) (ivars : IvarEnv) (actualVal : Int) : Expr → Option Int
  | .actual => some actualVal
  | .capture slot => some (caps slot)
  | .ivar slot => ivars slot
  | .lit n => some n
  | .add a b =>
      match evalExpr caps ivars actualVal a, evalExpr caps ivars actualVal b with
      | some x, some y => some (x + y)
      | _, _ => none
  | .sub a b =>
      match evalExpr caps ivars actualVal a, evalExpr caps ivars actualVal b with
      | some x, some y => some (x - y)
      | _, _ => none
  | .mul a b =>
      match evalExpr caps ivars actualVal a, evalExpr caps ivars actualVal b with
      | some x, some y => some (x * y)
      | _, _ => none
  | .neg a =>
      match evalExpr caps ivars actualVal a with
      | some x => some (-x)
      | none => none
  | .abs a =>
      match evalExpr caps ivars actualVal a with
      | some x => some (iabs x)
      | none => none

def evalCmp : Cmp → Int → Int → Option Bool
  | .lt, a, b => some (decide (a < b))
  | .le, a, b => some (decide (a <= b))
  | .gt, a, b => some (decide (a > b))
  | .ge, a, b => some (decide (a >= b))
  | .eq, a, b => some (decide (a = b))
  | .ne, a, b => some (decide (a ≠ b))

def evalAtom (caps : CapEnv) (ivars : IvarEnv) (actualVal : Int)
    (cmp : Cmp) (lhs rhs : Expr) : Option Bool :=
  match evalExpr caps ivars actualVal lhs, evalExpr caps ivars actualVal rhs with
  | some a, some b => evalCmp cmp a b
  | _, _ => none

def evalPred (caps : CapEnv) (ivars : IvarEnv) (actualVal : Int) : Pred → Option Bool
  | .atom cmp lhs rhs => evalAtom caps ivars actualVal cmp lhs rhs
  | .conj a b =>
      match evalPred caps ivars actualVal a with
      | some false => some false
      | some true => evalPred caps ivars actualVal b
      | none => none
  | .disj a b =>
      match evalPred caps ivars actualVal a with
      | some true => some true
      | some false => evalPred caps ivars actualVal b
      | none => none

inductive InitBranch where
  | setIvar (slot argIdx : Nat)
  | setIvarConst (slot : Nat) (v : Int)
  | condSetIvar (flagArgIdx : Nat) (slot : Nat) (yesVal noVal : Int)
  | partialSetIvar (flagArgIdx : Nat) (slot : Nat) (yesVal : Int)
  deriving Repr, DecidableEq

abbrev ChainSpec := List (Nat × Nat)

def setSlot (env : IvarEnv) (slot : Nat) (v : Int) : IvarEnv :=
  fun i => if i = slot then some v else env i

def applyInitBranch (args : ArgEnv) (env : IvarEnv) : InitBranch → IvarEnv
  | .setIvar slot argIdx => setSlot env slot (args argIdx)
  | .setIvarConst slot v => setSlot env slot v
  | .condSetIvar flagArgIdx slot yesVal noVal =>
      if args flagArgIdx = 0 then setSlot env slot noVal else setSlot env slot yesVal
  | .partialSetIvar flagArgIdx slot yesVal =>
      if args flagArgIdx = 0 then env else setSlot env slot yesVal

def applyInitBranches (args : ArgEnv) (env : IvarEnv) : List InitBranch → IvarEnv
  | [] => env
  | branch :: rest => applyInitBranches args (applyInitBranch args env branch) rest

def applyChain (args : ArgEnv) (env : IvarEnv) : ChainSpec → IvarEnv
  | [] => env
  | (slot, argIdx) :: rest => applyChain args (setSlot env slot (args argIdx)) rest

def boolArg (flag : Bool) : Int := if flag then 1 else 0

theorem capture_ivar_disjoint_sound (caps : CapEnv) (env : IvarEnv)
    (slot argIdx capSlot : Nat) (args : ArgEnv) (actualVal : Int) :
    evalExpr caps (applyInitBranch args env (.setIvar slot argIdx)) actualVal
        (.capture capSlot) =
      evalExpr caps env actualVal (.capture capSlot) := rfl

theorem multi_arg_chain_order_sound (args : ArgEnv) (env : IvarEnv)
    (s1 s2 a1 a2 : Nat) (h : s1 ≠ s2) :
    applyChain args env [(s1, a1), (s2, a2)] s1 = some (args a1) ∧
      applyChain args env [(s1, a1), (s2, a2)] s2 = some (args a2) := by
  constructor
  · simp [applyChain, setSlot, h]
  · simp [applyChain, setSlot]

theorem conditional_init_total_sound (flag : Bool) (flagArgIdx slot : Nat)
    (yesVal noVal : Int) (env : IvarEnv) :
    applyInitBranch (fun i => if i = flagArgIdx then boolArg flag else 0) env
        (.condSetIvar flagArgIdx slot yesVal noVal) slot =
      some (if flag then yesVal else noVal) := by
  cases flag <;> simp [applyInitBranch, boolArg, setSlot]

theorem partial_branch_init_unset_exists (flagArgIdx slot : Nat) (yesVal : Int) :
    applyInitBranch (fun _ : Nat => (0 : Int)) (fun _ : Nat => (none : Option Int))
        (.partialSetIvar flagArgIdx slot yesVal) slot = none := by
  simp [applyInitBranch]

inductive Op where
  | loadActual
  | loadCap (slot : Nat)
  | loadIvar (slot : Nat)
  | push (n : Int)
  | add
  | sub
  | mul
  | neg
  | abs
  | cmp (c : Cmp)
  deriving Repr, DecidableEq

def step (caps : CapEnv) (ivars : IvarEnv) (actualVal : Int) :
    Op → List Int → Option (List Int)
  | .loadActual, st => some (actualVal :: st)
  | .loadCap slot, st => some (caps slot :: st)
  | .loadIvar slot, st =>
      match ivars slot with
      | none => none
      | some v => some (v :: st)
  | .push n, st => some (n :: st)
  | .add, a :: b :: t => some ((b + a) :: t)
  | .sub, a :: b :: t => some ((b - a) :: t)
  | .mul, a :: b :: t => some ((b * a) :: t)
  | .neg, a :: t => some ((-a) :: t)
  | .abs, a :: t => some ((iabs a) :: t)
  | .cmp _, _ => none
  | _, _ => none

def execExpr (ops : List Op) (caps : CapEnv) (ivars : IvarEnv) (actualVal : Int)
    (st : List Int) : Option (List Int) :=
  match ops with
  | [] => some st
  | op :: rest =>
      match step caps ivars actualVal op st with
      | none => none
      | some st' => execExpr rest caps ivars actualVal st'

def exec (ops : List Op) (caps : CapEnv) (ivars : IvarEnv) (actualVal : Int)
    (st : List Int) : Option Bool :=
  match ops with
  | [] => none
  | op :: rest =>
      match op, rest with
      | .cmp c, [] =>
          match st with
          | r :: l :: _ => evalCmp c l r
          | _ => none
      | .cmp _, _ => none
      | _, _ =>
          match step caps ivars actualVal op st with
          | none => none
          | some st' => exec rest caps ivars actualVal st'

def lowerExpr : Expr → List Op
  | .actual => [.loadActual]
  | .capture slot => [.loadCap slot]
  | .ivar slot => [.loadIvar slot]
  | .lit n => [.push n]
  | .add a b => lowerExpr a ++ lowerExpr b ++ [.add]
  | .sub a b => lowerExpr a ++ lowerExpr b ++ [.sub]
  | .mul a b => lowerExpr a ++ lowerExpr b ++ [.mul]
  | .neg a => lowerExpr a ++ [.neg]
  | .abs a => lowerExpr a ++ [.abs]

inductive LoweredPred where
  | atom (ops : List Op)
  | conj (a b : LoweredPred)
  | disj (a b : LoweredPred)
  deriving Repr, DecidableEq

def lowerPred : Pred → LoweredPred
  | .atom cmp lhs rhs => .atom (lowerExpr lhs ++ lowerExpr rhs ++ [.cmp cmp])
  | .conj a b => .conj (lowerPred a) (lowerPred b)
  | .disj a b => .disj (lowerPred a) (lowerPred b)

def execPred (caps : CapEnv) (ivars : IvarEnv) (actualVal : Int) :
    LoweredPred → Option Bool
  | .atom ops => exec ops caps ivars actualVal []
  | .conj a b =>
      match execPred caps ivars actualVal a with
      | some true => execPred caps ivars actualVal b
      | some false => some false
      | none => none
  | .disj a b =>
      match execPred caps ivars actualVal a with
      | some false => execPred caps ivars actualVal b
      | some true => some true
      | none => none

theorem exec_lowerExpr (e : Expr) (rest : List Op) (caps : CapEnv)
    (ivars : IvarEnv) (actualVal : Int) (st : List Int) :
    exec (lowerExpr e ++ rest) caps ivars actualVal st =
      match evalExpr caps ivars actualVal e with
      | none => none
      | some v => exec rest caps ivars actualVal (v :: st) := by
  induction e generalizing st rest with
  | actual => simp [lowerExpr, exec, step, evalExpr]
  | capture slot => simp [lowerExpr, exec, step, evalExpr]
  | ivar slot =>
      simp only [lowerExpr, List.singleton_append, exec, evalExpr]
      cases h : ivars slot with
      | none => simp [step, h]
      | some v => simp [step, h]
  | lit n => simp [lowerExpr, exec, step, evalExpr]
  | add a b iha ihb =>
      have hassoc : lowerExpr (.add a b) ++ rest =
          lowerExpr a ++ (lowerExpr b ++ ([Op.add] ++ rest)) := by
        simp [lowerExpr, List.append_assoc]
      rw [hassoc, iha]
      cases ha : evalExpr caps ivars actualVal a with
      | none => simp [evalExpr, ha]
      | some va =>
          simp only
          rw [ihb]
          cases hb : evalExpr caps ivars actualVal b with
          | none => simp [evalExpr, ha, hb]
          | some vb => simp [exec, step, evalExpr, ha, hb]
  | sub a b iha ihb =>
      have hassoc : lowerExpr (.sub a b) ++ rest =
          lowerExpr a ++ (lowerExpr b ++ ([Op.sub] ++ rest)) := by
        simp [lowerExpr, List.append_assoc]
      rw [hassoc, iha]
      cases ha : evalExpr caps ivars actualVal a with
      | none => simp [evalExpr, ha]
      | some va =>
          simp only
          rw [ihb]
          cases hb : evalExpr caps ivars actualVal b with
          | none => simp [evalExpr, ha, hb]
          | some vb => simp [exec, step, evalExpr, ha, hb]
  | mul a b iha ihb =>
      have hassoc : lowerExpr (.mul a b) ++ rest =
          lowerExpr a ++ (lowerExpr b ++ ([Op.mul] ++ rest)) := by
        simp [lowerExpr, List.append_assoc]
      rw [hassoc, iha]
      cases ha : evalExpr caps ivars actualVal a with
      | none => simp [evalExpr, ha]
      | some va =>
          simp only
          rw [ihb]
          cases hb : evalExpr caps ivars actualVal b with
          | none => simp [evalExpr, ha, hb]
          | some vb => simp [exec, step, evalExpr, ha, hb]
  | neg a iha =>
      have hassoc : lowerExpr (.neg a) ++ rest =
          lowerExpr a ++ ([Op.neg] ++ rest) := by
        simp [lowerExpr, List.append_assoc]
      rw [hassoc, iha]
      cases ha : evalExpr caps ivars actualVal a with
      | none => simp [evalExpr, ha]
      | some va => simp [exec, step, evalExpr, ha]
  | abs a iha =>
      have hassoc : lowerExpr (.abs a) ++ rest =
          lowerExpr a ++ ([Op.abs] ++ rest) := by
        simp [lowerExpr, List.append_assoc]
      rw [hassoc, iha]
      cases ha : evalExpr caps ivars actualVal a with
      | none => simp [evalExpr, ha]
      | some va => simp [exec, step, evalExpr, ha]

theorem lowerPred_atom_sound (cmp : Cmp) (lhs rhs : Expr) (caps : CapEnv)
    (ivars : IvarEnv) (actualVal : Int) :
    exec (lowerExpr lhs ++ lowerExpr rhs ++ [Op.cmp cmp]) caps ivars actualVal [] =
      evalAtom caps ivars actualVal cmp lhs rhs := by
  unfold evalAtom
  have h1 : lowerExpr lhs ++ lowerExpr rhs ++ [Op.cmp cmp] =
      lowerExpr lhs ++ (lowerExpr rhs ++ [Op.cmp cmp]) := by
    simp [List.append_assoc]
  rw [h1, exec_lowerExpr]
  cases hl : evalExpr caps ivars actualVal lhs with
  | none => rfl
  | some lv =>
      simp only
      rw [exec_lowerExpr]
      cases hr : evalExpr caps ivars actualVal rhs with
      | none => rfl
      | some rv => simp [exec, evalCmp]

theorem conjunction_matcher_sound (p : Pred) (caps : CapEnv) (ivars : IvarEnv)
    (actualVal : Int) :
    execPred caps ivars actualVal (lowerPred p) = evalPred caps ivars actualVal p := by
  induction p with
  | atom cmp lhs rhs =>
      exact lowerPred_atom_sound cmp lhs rhs caps ivars actualVal
  | conj a b iha ihb =>
      simp only [lowerPred, execPred, evalPred]
      rw [iha]
      cases h : evalPred caps ivars actualVal a with
      | none => rfl
      | some bv => cases bv <;> simp [ihb]
  | disj a b iha ihb =>
      simp only [lowerPred, execPred, evalPred]
      rw [iha]
      cases h : evalPred caps ivars actualVal a with
      | none => rfl
      | some bv => cases bv <;> simp [ihb]

end GenMatcherCapture
