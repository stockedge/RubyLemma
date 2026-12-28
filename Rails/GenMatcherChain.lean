import Std

namespace GenMatcherChain

abbrev IvarEnv := Nat → Option Int
abbrev ArgEnv := Nat → Int

inductive Expr where
  | actual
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

def iabs (n : Int) : Int :=
  if n < 0 then -n else n

def evalExpr (ivars : IvarEnv) (actualVal : Int) : Expr → Option Int
  | .actual => some actualVal
  | .ivar slot => ivars slot
  | .lit n => some n
  | .add a b =>
      match evalExpr ivars actualVal a, evalExpr ivars actualVal b with
      | some x, some y => some (x + y)
      | _, _ => none
  | .sub a b =>
      match evalExpr ivars actualVal a, evalExpr ivars actualVal b with
      | some x, some y => some (x - y)
      | _, _ => none
  | .mul a b =>
      match evalExpr ivars actualVal a, evalExpr ivars actualVal b with
      | some x, some y => some (x * y)
      | _, _ => none
  | .neg a =>
      match evalExpr ivars actualVal a with
      | some x => some (-x)
      | none => none
  | .abs a =>
      match evalExpr ivars actualVal a with
      | some x => some (iabs x)
      | none => none

def evalCmp : Cmp → Int → Int → Option Bool
  | .lt, a, b => some (decide (a < b))
  | .le, a, b => some (decide (a <= b))
  | .gt, a, b => some (decide (a > b))
  | .ge, a, b => some (decide (a >= b))
  | .eq, a, b => some (decide (a = b))
  | .ne, a, b => some (decide (a ≠ b))

def evalPred (ivars : IvarEnv) (actualVal : Int) (cmp : Cmp) (lhs rhs : Expr) : Option Bool :=
  match evalExpr ivars actualVal lhs, evalExpr ivars actualVal rhs with
  | some a, some b => evalCmp cmp a b
  | _, _ => none

inductive InitStep where
  | setIvar (slot : Nat) (argIdx : Nat)
  | setIvarConst (slot : Nat) (v : Int)
  deriving Repr, DecidableEq

inductive ChainStep where
  | setIvar (slot : Nat) (argIdx : Nat)
  | setIvarConst (slot : Nat) (v : Int)
  deriving Repr, DecidableEq

def setSlot (env : IvarEnv) (slot : Nat) (v : Int) : IvarEnv :=
  fun i => if i = slot then some v else env i

def applySteps (steps : List (Nat × Int)) (env : IvarEnv) : IvarEnv :=
  match steps with
  | [] => env
  | (slot, v) :: rest => applySteps rest (setSlot env slot v)

def applyInitStep (args : ArgEnv) (env : IvarEnv) : InitStep → IvarEnv
  | .setIvar slot argIdx => setSlot env slot (args argIdx)
  | .setIvarConst slot v => setSlot env slot v

def applyInitSteps (args : ArgEnv) (steps : List InitStep) (env : IvarEnv) : IvarEnv :=
  match steps with
  | [] => env
  | step :: rest => applyInitSteps args rest (applyInitStep args env step)

def applyChainStep (args : ArgEnv) (env : IvarEnv) : ChainStep → IvarEnv
  | .setIvar slot argIdx => setSlot env slot (args argIdx)
  | .setIvarConst slot v => setSlot env slot v

def applyChainSteps (args : ArgEnv) (steps : List ChainStep) (env : IvarEnv) : IvarEnv :=
  match steps with
  | [] => env
  | step :: rest => applyChainSteps args rest (applyChainStep args env step)

def initializeEnv (init : List InitStep) (args : ArgEnv) : IvarEnv :=
  applyInitSteps args init (fun _ => none)

def chain (steps : List ChainStep) (args : ArgEnv) (env : IvarEnv) : IvarEnv :=
  applyChainSteps args steps env

theorem unset_ivar_fails_closed (slot : Nat) (actualVal : Int) :
    evalExpr (fun _ : Nat => none) actualVal (.ivar slot) = none := rfl

theorem chain_override_last_wins (slot : Nat) (v1 v2 : Int) (env : IvarEnv) :
    applySteps [(slot, v1), (slot, v2)] env = setSlot env slot v2 := by
  funext i
  by_cases h : i = slot <;> simp [applySteps, setSlot, h]

theorem chain_disjoint_preserves (s1 s2 : Nat) (h : s1 ≠ s2) (v : Int) (env : IvarEnv) :
    applySteps [(s2, v)] env s1 = env s1 := by
  simp [applySteps, setSlot, h]

inductive Op where
  | loadActual
  | loadIvar (slot : Nat)
  | push (n : Int)
  | add
  | sub
  | mul
  | neg
  | abs
  | cmp (c : Cmp)
  deriving Repr, DecidableEq

def step (ivars : IvarEnv) (actualVal : Int) : Op → List Int → Option (List Int)
  | .loadActual, st => some (actualVal :: st)
  | .loadIvar slot, st =>
      match ivars slot with
      | none => none
      | some v => some (v :: st)
  | .push n, st => some (n :: st)
  | .add, a :: b :: t => some ((b + a) :: t)
  | .sub, a :: b :: t => some ((b - a) :: t)
  | .mul, a :: b :: t => some ((b * a) :: t)
  | .neg, a :: t => some ((-a) :: t)
  | .abs, a :: t => some (iabs a :: t)
  | .cmp _, _ => none
  | _, _ => none

def execExpr (ops : List Op) (ivars : IvarEnv) (actualVal : Int) (st : List Int) : Option (List Int) :=
  match ops with
  | [] => some st
  | op :: rest =>
      match step ivars actualVal op st with
      | none => none
      | some st' => execExpr rest ivars actualVal st'

def exec (ops : List Op) (ivars : IvarEnv) (actualVal : Int) (st : List Int) : Option Bool :=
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
          match step ivars actualVal op st with
          | none => none
          | some st' => exec rest ivars actualVal st'

def lowerExpr : Expr → List Op
  | .actual => [.loadActual]
  | .ivar slot => [.loadIvar slot]
  | .lit n => [.push n]
  | .add a b => lowerExpr a ++ lowerExpr b ++ [.add]
  | .sub a b => lowerExpr a ++ lowerExpr b ++ [.sub]
  | .mul a b => lowerExpr a ++ lowerExpr b ++ [.mul]
  | .neg a => lowerExpr a ++ [.neg]
  | .abs a => lowerExpr a ++ [.abs]

def lowerPred (c : Cmp) (l r : Expr) : List Op :=
  lowerExpr l ++ lowerExpr r ++ [.cmp c]

theorem execExpr_append (xs ys : List Op) (ivars : IvarEnv) (actualVal : Int) (st : List Int) :
    execExpr (xs ++ ys) ivars actualVal st =
      match execExpr xs ivars actualVal st with
      | none => none
      | some st' => execExpr ys ivars actualVal st' := by
  induction xs generalizing st with
  | nil => rfl
  | cons op rest ih =>
      change (match step ivars actualVal op st with
        | none => none
        | some st' => execExpr (rest ++ ys) ivars actualVal st') =
        match (match step ivars actualVal op st with
          | none => none
          | some st' => execExpr rest ivars actualVal st') with
          | none => none
          | some st' => execExpr ys ivars actualVal st'
      cases h : step ivars actualVal op st with
      | none => rfl
      | some st' => exact ih st'

theorem lowerExpr_sound (e : Expr) (ivars : IvarEnv) (actualVal : Int) (st : List Int) (k : List Op) :
    execExpr (lowerExpr e ++ k) ivars actualVal st =
      match evalExpr ivars actualVal e with
      | none => none
      | some v => execExpr k ivars actualVal (v :: st) := by
  induction e generalizing st k with
  | actual => simp [lowerExpr, execExpr, step, evalExpr]
  | ivar slot =>
      simp only [lowerExpr, List.singleton_append, execExpr, evalExpr]
      cases h : ivars slot with
      | none => simp [step, h]
      | some v => simp [step, h]
  | lit n => simp [lowerExpr, execExpr, step, evalExpr]
  | add a b iha ihb =>
      have hassoc : lowerExpr (.add a b) ++ k =
          lowerExpr a ++ (lowerExpr b ++ ([Op.add] ++ k)) := by
        simp [lowerExpr, List.append_assoc]
      rw [hassoc, iha]
      cases ha : evalExpr ivars actualVal a with
      | none => simp [evalExpr, ha]
      | some va =>
          simp only
          rw [ihb]
          cases hb : evalExpr ivars actualVal b with
          | none => simp [evalExpr, ha, hb]
          | some vb => simp [execExpr, step, evalExpr, ha, hb]
  | sub a b iha ihb =>
      have hassoc : lowerExpr (.sub a b) ++ k =
          lowerExpr a ++ (lowerExpr b ++ ([Op.sub] ++ k)) := by
        simp [lowerExpr, List.append_assoc]
      rw [hassoc, iha]
      cases ha : evalExpr ivars actualVal a with
      | none => simp [evalExpr, ha]
      | some va =>
          simp only
          rw [ihb]
          cases hb : evalExpr ivars actualVal b with
          | none => simp [evalExpr, ha, hb]
          | some vb => simp [execExpr, step, evalExpr, ha, hb]
  | mul a b iha ihb =>
      have hassoc : lowerExpr (.mul a b) ++ k =
          lowerExpr a ++ (lowerExpr b ++ ([Op.mul] ++ k)) := by
        simp [lowerExpr, List.append_assoc]
      rw [hassoc, iha]
      cases ha : evalExpr ivars actualVal a with
      | none => simp [evalExpr, ha]
      | some va =>
          simp only
          rw [ihb]
          cases hb : evalExpr ivars actualVal b with
          | none => simp [evalExpr, ha, hb]
          | some vb => simp [execExpr, step, evalExpr, ha, hb]
  | neg a iha =>
      have hassoc : lowerExpr (.neg a) ++ k =
          lowerExpr a ++ ([Op.neg] ++ k) := by
        simp [lowerExpr, List.append_assoc]
      rw [hassoc, iha]
      cases ha : evalExpr ivars actualVal a with
      | none => simp [evalExpr, ha]
      | some va => simp [execExpr, step, evalExpr, ha]
  | abs a iha =>
      have hassoc : lowerExpr (.abs a) ++ k =
          lowerExpr a ++ ([Op.abs] ++ k) := by
        simp [lowerExpr, List.append_assoc]
      rw [hassoc, iha]
      cases ha : evalExpr ivars actualVal a with
      | none => simp [evalExpr, ha]
      | some va => simp [execExpr, step, evalExpr, ha]

theorem exec_lowerExpr (e : Expr) (rest : List Op) (ivars : IvarEnv) (actualVal : Int) (st : List Int) :
    exec (lowerExpr e ++ rest) ivars actualVal st =
      match evalExpr ivars actualVal e with
      | none => none
      | some v => exec rest ivars actualVal (v :: st) := by
  induction e generalizing st rest with
  | actual => simp [lowerExpr, exec, step, evalExpr]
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
      cases ha : evalExpr ivars actualVal a with
      | none => simp [evalExpr, ha]
      | some va =>
          simp only
          rw [ihb]
          cases hb : evalExpr ivars actualVal b with
          | none => simp [evalExpr, ha, hb]
          | some vb => simp [exec, step, evalExpr, ha, hb]
  | sub a b iha ihb =>
      have hassoc : lowerExpr (.sub a b) ++ rest =
          lowerExpr a ++ (lowerExpr b ++ ([Op.sub] ++ rest)) := by
        simp [lowerExpr, List.append_assoc]
      rw [hassoc, iha]
      cases ha : evalExpr ivars actualVal a with
      | none => simp [evalExpr, ha]
      | some va =>
          simp only
          rw [ihb]
          cases hb : evalExpr ivars actualVal b with
          | none => simp [evalExpr, ha, hb]
          | some vb => simp [exec, step, evalExpr, ha, hb]
  | mul a b iha ihb =>
      have hassoc : lowerExpr (.mul a b) ++ rest =
          lowerExpr a ++ (lowerExpr b ++ ([Op.mul] ++ rest)) := by
        simp [lowerExpr, List.append_assoc]
      rw [hassoc, iha]
      cases ha : evalExpr ivars actualVal a with
      | none => simp [evalExpr, ha]
      | some va =>
          simp only
          rw [ihb]
          cases hb : evalExpr ivars actualVal b with
          | none => simp [evalExpr, ha, hb]
          | some vb => simp [exec, step, evalExpr, ha, hb]
  | neg a iha =>
      have hassoc : lowerExpr (.neg a) ++ rest =
          lowerExpr a ++ ([Op.neg] ++ rest) := by
        simp [lowerExpr, List.append_assoc]
      rw [hassoc, iha]
      cases ha : evalExpr ivars actualVal a with
      | none => simp [evalExpr, ha]
      | some va => simp [exec, step, evalExpr, ha]
  | abs a iha =>
      have hassoc : lowerExpr (.abs a) ++ rest =
          lowerExpr a ++ ([Op.abs] ++ rest) := by
        simp [lowerExpr, List.append_assoc]
      rw [hassoc, iha]
      cases ha : evalExpr ivars actualVal a with
      | none => simp [evalExpr, ha]
      | some va => simp [exec, step, evalExpr, ha]

theorem lowerPred_sound (c : Cmp) (l r : Expr) (ivars : IvarEnv) (actualVal : Int) :
    exec (lowerPred c l r) ivars actualVal [] = evalPred ivars actualVal c l r := by
  unfold lowerPred evalPred
  have h1 : lowerExpr l ++ lowerExpr r ++ [Op.cmp c] =
      lowerExpr l ++ (lowerExpr r ++ [Op.cmp c]) := by
    simp [List.append_assoc]
  rw [h1, exec_lowerExpr]
  cases hl : evalExpr ivars actualVal l with
  | none => rfl
  | some lv =>
      simp only
      rw [exec_lowerExpr]
      cases hr : evalExpr ivars actualVal r with
      | none => rfl
      | some rv =>
          simp [exec, evalCmp]

theorem matcher_pipeline_sound
    (init : List InitStep) (chainSteps : List ChainStep)
    (cmp : Cmp) (lhs rhs : Expr)
    (initArgs chainArgs : ArgEnv) (actualVal : Int) :
    exec (lowerPred cmp lhs rhs)
      (chain chainSteps chainArgs (initializeEnv init initArgs)) actualVal [] =
    evalPred (chain chainSteps chainArgs (initializeEnv init initArgs))
      actualVal cmp lhs rhs := by
  exact lowerPred_sound cmp lhs rhs
    (chain chainSteps chainArgs (initializeEnv init initArgs)) actualVal

end GenMatcherChain
