import Std

/-!
W231: Higher-Order Functions, Mutual Recursion Trampoline,
Parametric Polymorphism, and Hash/Array Collection Compilation Proofs.

All syntax in this file is pure ASCII and uses only standard Lean 4 axioms.
-/

namespace CompilerHigherOrderPoly

/-! ## Verification verdicts -/

inductive VerifyStatus where
  | checked
  | refuted
  | unknown
  deriving Repr, BEq, DecidableEq

/-! ## 1. Defunctionalized pure closures and Array#map / select / reduce -/

inductive ClosureOp where
  | id
  | const (c : Int)
  | addConst (k : Int)
  | mulConst (k : Int)
  | subConst (k : Int)
  | neg
  | compose (f g : ClosureOp)
  deriving Repr, BEq, DecidableEq

def applyClosure : ClosureOp -> Int -> Int
  | ClosureOp.id, x => x
  | ClosureOp.const c, _ => c
  | ClosureOp.addConst k, x => x + k
  | ClosureOp.mulConst k, x => x * k
  | ClosureOp.subConst k, x => x - k
  | ClosureOp.neg, x => -x
  | ClosureOp.compose f g, x => applyClosure f (applyClosure g x)

inductive PredOp where
  | gt (k : Int)
  | ge (k : Int)
  | lt (k : Int)
  | eq (k : Int)
  | isEven
  | andP (p q : PredOp)
  | notP (p : PredOp)
  deriving Repr, BEq, DecidableEq

def applyPred : PredOp -> Int -> Bool
  | PredOp.gt k, x => decide (k < x)
  | PredOp.ge k, x => decide (k <= x)
  | PredOp.lt k, x => decide (x < k)
  | PredOp.eq k, x => decide (x = k)
  | PredOp.isEven, x => decide (x % 2 = 0)
  | PredOp.andP p q, x => applyPred p x && applyPred q x
  | PredOp.notP p, x => !applyPred p x

inductive FoldOp where
  | add
  | mul
  | maxOp
  | weightedStep (w : Int)
  deriving Repr, BEq, DecidableEq

def applyFold : FoldOp -> Int -> Int -> Int
  | FoldOp.add, acc, x => acc + x
  | FoldOp.mul, acc, x => acc * x
  | FoldOp.maxOp, acc, x => if acc >= x then acc else x
  | FoldOp.weightedStep w, acc, x => acc * w + x

def hofMap {A B : Type} (f : A -> B) (xs : List A) : List B :=
  xs.map f

def hofSelect {A : Type} (p : A -> Bool) (xs : List A) : List A :=
  xs.filter p

def hofReduce {A B : Type} (f : B -> A -> B) (init : B) (xs : List A) : B :=
  xs.foldl f init

def arrayMap (f : ClosureOp) (xs : List Int) : List Int :=
  hofMap (applyClosure f) xs

def arraySelect (p : PredOp) (xs : List Int) : List Int :=
  hofSelect (applyPred p) xs

def arrayReduce (op : FoldOp) (init : Int) (xs : List Int) : Int :=
  hofReduce (applyFold op) init xs

def listContains [BEq A] : A -> List A -> Bool
  | _, [] => false
  | x, y :: ys => if x == y then true else listContains x ys

private theorem hofMap_fusion {A B C : Type} (f : B -> C) (g : A -> B) (xs : List A) :
    hofMap f (hofMap g xs) = hofMap (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp [hofMap, List.map] at ih |-

private theorem hofSelect_length_le {A : Type} (p : A -> Bool) (xs : List A) :
    (hofSelect p xs).length <= xs.length := by
  induction xs with
  | nil => simp [hofSelect]
  | cons x rest ih =>
      simp only [hofSelect, List.filter] at ih |-
      cases hp : p x with
      | false =>
          simp only [List.length_cons]
          omega
      | true =>
          simp only [List.length_cons]
          omega

private theorem hofSelect_contains_iff (p : Int -> Bool) (xs : List Int) (x : Int) :
    listContains x (hofSelect p xs) = (listContains x xs && p x) := by
  induction xs with
  | nil => rfl
  | cons y rest ih =>
      simp only [hofSelect, List.filter] at ih |-
      cases hp : p y with
      | false =>
          simp only [listContains]
          cases hxy : (x == y) with
          | false =>
              simpa using ih
          | true =>
              have heq : x = y := eq_of_beq hxy
              subst heq
              simp [hp, ih]
      | true =>
          simp only [listContains]
          cases hxy : (x == y) with
          | false =>
              simpa using ih
          | true =>
              have heq : x = y := eq_of_beq hxy
              subst heq
              simp [hp]

private theorem hofSelect_all_true {A : Type} (p : A -> Bool) (xs : List A) :
    (hofSelect p xs).all p = true := by
  induction xs with
  | nil => rfl
  | cons y rest ih =>
      simp only [hofSelect, List.filter] at ih |-
      cases hp : p y with
      | false =>
          exact ih
      | true =>
          simp [List.all, hp, ih]

/-- Theorem 1: Map fusion (both polymorphic and defunctionalized) and
Array#select length, membership, and predicate soundness. -/
theorem hof_map_fusion_and_select_filter_sound :
    (forall {A B C : Type} (f : B -> C) (g : A -> B) (xs : List A),
      hofMap f (hofMap g xs) = hofMap (fun x => f (g x)) xs) /\
    (forall (f g : ClosureOp) (xs : List Int),
      arrayMap f (arrayMap g xs) = arrayMap (ClosureOp.compose f g) xs) /\
    (forall (f : ClosureOp) (xs : List Int),
      (arrayMap f xs).length = xs.length) /\
    (forall (p : PredOp) (xs : List Int),
      (arraySelect p xs).length <= xs.length) /\
    (forall (p : PredOp) (xs : List Int) (x : Int),
      listContains x (arraySelect p xs) = (listContains x xs && applyPred p x)) /\
    (forall (p : PredOp) (xs : List Int),
      (arraySelect p xs).all (applyPred p) = true) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  next =>
    intro A B C f g xs
    exact hofMap_fusion f g xs
  next =>
    intro f g xs
    unfold arrayMap
    rw [hofMap_fusion (applyClosure f) (applyClosure g) xs]
    rfl
  next =>
    intro f xs
    simp [arrayMap, hofMap]
  next =>
    intro p xs
    exact hofSelect_length_le (applyPred p) xs
  next =>
    intro p xs x
    exact hofSelect_contains_iff (applyPred p) xs x
  next =>
    intro p xs
    exact hofSelect_all_true (applyPred p) xs

private theorem hofReduce_append {A B : Type} (f : B -> A -> B) (init : B)
    (xs ys : List A) :
    hofReduce f init (xs ++ ys) = hofReduce f (hofReduce f init xs) ys := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
      simp only [hofReduce, List.cons_append, List.foldl] at ih |-
      exact ih (f init x)

private theorem hofReduce_map_fusion {A B C : Type} (step : C -> B -> C) (f : A -> B)
    (init : C) (xs : List A) :
    hofReduce step init (hofMap f xs) = hofReduce (fun acc x => step acc (f x)) init xs := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
      simp only [hofReduce, hofMap, List.map, List.foldl] at ih |-
      exact ih (step init (f x))

/-- Theorem 2: Defunctionalized Array#reduce matches direct higher-order fold,
homomorphically splits over list concatenation, and fuses with Array#map. -/
theorem hof_reduce_fold_and_defunctionalization_exact :
    (forall (op : FoldOp) (init : Int) (xs : List Int),
      arrayReduce op init xs = hofReduce (applyFold op) init xs) /\
    (forall (op : FoldOp) (init : Int) (xs ys : List Int),
      arrayReduce op init (xs ++ ys) = arrayReduce op (arrayReduce op init xs) ys) /\
    (forall (op : FoldOp) (f : ClosureOp) (init : Int) (xs : List Int),
      arrayReduce op init (arrayMap f xs) =
        hofReduce (fun acc x => applyFold op acc (applyClosure f x)) init xs) /\
    (forall (xs : List Int),
      arrayReduce FoldOp.add 0 (arrayMap (ClosureOp.mulConst 2) xs) =
        2 * arrayReduce FoldOp.add 0 xs) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  next =>
    intro op init xs
    rfl
  next =>
    intro op init xs ys
    exact hofReduce_append (applyFold op) init xs ys
  next =>
    intro op f init xs
    exact hofReduce_map_fusion (applyFold op) (applyClosure f) init xs
  next =>
    intro xs
    have hgen : forall (init : Int) (zs : List Int),
        arrayReduce FoldOp.add (2 * init) (arrayMap (ClosureOp.mulConst 2) zs) =
          2 * arrayReduce FoldOp.add init zs := by
      intro init zs
      induction zs generalizing init with
      | nil =>
          simp [arrayReduce, arrayMap, hofReduce, hofMap]
      | cons z rest ih =>
          simp only [arrayReduce, arrayMap, hofReduce, hofMap, List.map, List.foldl,
            applyFold, applyClosure] at ih |-
          have hstep : 2 * init + z * 2 = 2 * (init + z) := by omega
          rw [hstep]
          exact ih (init + z)
    simpa using hgen 0 xs

/-! ## 2. Mutual recursion lowered to bounded trampoline with measure -/

mutual
  def evenRec : Nat -> Bool
    | 0 => true
    | n + 1 => oddRec n

  def oddRec : Nat -> Bool
    | 0 => false
    | n + 1 => evenRec n
end

mutual
  def pingAcc : Nat -> Int -> Int
    | 0, acc => acc
    | n + 1, acc => pongAcc n (acc + 2)

  def pongAcc : Nat -> Int -> Int
    | 0, acc => acc
    | n + 1, acc => pingAcc n (acc + 1)
end

inductive TrampolineStep (S R : Type) where
  | done (val : R)
  | bounce (next : S)
  deriving Repr, BEq, DecidableEq

def runTrampoline {S R : Type} (step : S -> TrampolineStep S R) : Nat -> S -> Option R
  | 0, _ => none
  | fuel + 1, s =>
      match step s with
      | TrampolineStep.done v => some v
      | TrampolineStep.bounce s' => runTrampoline step fuel s'

inductive ParityState where
  | evenS (n : Nat)
  | oddS (n : Nat)
  deriving Repr, BEq, DecidableEq

def parityMeasure : ParityState -> Nat
  | ParityState.evenS n => n
  | ParityState.oddS n => n

def parityStep : ParityState -> TrampolineStep ParityState Bool
  | ParityState.evenS 0 => TrampolineStep.done true
  | ParityState.evenS (n + 1) => TrampolineStep.bounce (ParityState.oddS n)
  | ParityState.oddS 0 => TrampolineStep.done false
  | ParityState.oddS (n + 1) => TrampolineStep.bounce (ParityState.evenS n)

inductive PingPongState where
  | pingS (n : Nat) (acc : Int)
  | pongS (n : Nat) (acc : Int)
  deriving Repr, BEq, DecidableEq

def pingPongMeasure : PingPongState -> Nat
  | PingPongState.pingS n _ => n
  | PingPongState.pongS n _ => n

def pingPongStep : PingPongState -> TrampolineStep PingPongState Int
  | PingPongState.pingS 0 acc => TrampolineStep.done acc
  | PingPongState.pingS (n + 1) acc => TrampolineStep.bounce (PingPongState.pongS n (acc + 2))
  | PingPongState.pongS 0 acc => TrampolineStep.done acc
  | PingPongState.pongS (n + 1) acc => TrampolineStep.bounce (PingPongState.pingS n (acc + 1))

/-- Non-decreasing mutual recursion counterexample: measure strictly increases
on every trampoline bounce, so bounded execution exhausts fuel for every Nat. -/
def nonDecreasingMutualStep : ParityState -> TrampolineStep ParityState Bool
  | ParityState.evenS n => TrampolineStep.bounce (ParityState.oddS (n + 1))
  | ParityState.oddS n => TrampolineStep.bounce (ParityState.evenS (n + 1))

private theorem parity_trampoline_both (n : Nat) :
    runTrampoline parityStep (n + 1) (ParityState.evenS n) = some (evenRec n) /\
    runTrampoline parityStep (n + 1) (ParityState.oddS n) = some (oddRec n) := by
  induction n with
  | zero =>
      simp [runTrampoline, parityStep, evenRec, oddRec]
  | succ k ih =>
      constructor
      case left =>
        simp only [runTrampoline, parityStep, evenRec]
        exact ih.2
      case right =>
        simp only [runTrampoline, parityStep, oddRec]
        exact ih.1

private theorem pingPong_trampoline_both (n : Nat) :
    (forall acc : Int,
      runTrampoline pingPongStep (n + 1) (PingPongState.pingS n acc) = some (pingAcc n acc)) /\
    (forall acc : Int,
      runTrampoline pingPongStep (n + 1) (PingPongState.pongS n acc) = some (pongAcc n acc)) := by
  induction n with
  | zero =>
      constructor <;> intro acc <;> simp [runTrampoline, pingPongStep, pingAcc, pongAcc]
  | succ k ih =>
      constructor
      case left =>
        intro acc
        simp only [runTrampoline, pingPongStep, pingAcc]
        exact ih.2 (acc + 2)
      case right =>
        intro acc
        simp only [runTrampoline, pingPongStep, pongAcc]
        exact ih.1 (acc + 1)

private theorem nonDecreasing_never_terminates (fuel : Nat) (s : ParityState) :
    runTrampoline nonDecreasingMutualStep fuel s = none := by
  induction fuel generalizing s with
  | zero => rfl
  | succ k ih =>
      cases s with
      | evenS n =>
          simp only [runTrampoline, nonDecreasingMutualStep]
          exact ih (ParityState.oddS (n + 1))
      | oddS n =>
          simp only [runTrampoline, nonDecreasingMutualStep]
          exact ih (ParityState.evenS (n + 1))

/-- Theorem 3: Lowered mutual recursion trampolines have strictly decreasing
termination measures, terminate in `n + 1` steps, and match the mutual recursion
specifications (`evenRec`/`oddRec` and `pingAcc`/`pongAcc`) for all `Nat`, while
non-decreasing mutual recursion violates the measure and exhausts all fuel. -/
theorem mutual_rec_trampoline_terminates_and_matches_spec :
    (forall (s s' : ParityState),
      parityStep s = TrampolineStep.bounce s' ->
      parityMeasure s' < parityMeasure s) /\
    (forall n : Nat,
      runTrampoline parityStep (n + 1) (ParityState.evenS n) = some (evenRec n) /\
      runTrampoline parityStep (n + 1) (ParityState.oddS n) = some (oddRec n)) /\
    (forall (s s' : PingPongState),
      pingPongStep s = TrampolineStep.bounce s' ->
      pingPongMeasure s' < pingPongMeasure s) /\
    (forall (n : Nat) (acc : Int),
      runTrampoline pingPongStep (n + 1) (PingPongState.pingS n acc) = some (pingAcc n acc) /\
      runTrampoline pingPongStep (n + 1) (PingPongState.pongS n acc) = some (pongAcc n acc)) /\
    (forall (fuel : Nat) (s : ParityState),
      runTrampoline nonDecreasingMutualStep fuel s = none) /\
    (forall (s s' : ParityState),
      nonDecreasingMutualStep s = TrampolineStep.bounce s' ->
      parityMeasure s < parityMeasure s') := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  next =>
    intro s s' hstep
    cases s with
    | evenS n =>
        cases n with
        | zero => simp [parityStep] at hstep
        | succ k =>
            simp [parityStep] at hstep
            cases hstep
            simp [parityMeasure]
    | oddS n =>
        cases n with
        | zero => simp [parityStep] at hstep
        | succ k =>
            simp [parityStep] at hstep
            cases hstep
            simp [parityMeasure]
  next =>
    intro n
    exact parity_trampoline_both n
  next =>
    intro s s' hstep
    cases s with
    | pingS n acc =>
        cases n with
        | zero => simp [pingPongStep] at hstep
        | succ k =>
            simp [pingPongStep] at hstep
            cases hstep
            simp [pingPongMeasure]
    | pongS n acc =>
        cases n with
        | zero => simp [pingPongStep] at hstep
        | succ k =>
            simp [pingPongStep] at hstep
            cases hstep
            simp [pingPongMeasure]
  next =>
    intro n acc
    exact And.intro ((pingPong_trampoline_both n).1 acc) ((pingPong_trampoline_both n).2 acc)
  next =>
    intro fuel s
    exact nonDecreasing_never_terminates fuel s
  next =>
    intro s s' hstep
    cases s with
    | evenS n =>
        simp [nonDecreasingMutualStep] at hstep
        cases hstep
        simp [parityMeasure]
    | oddS n =>
        simp [nonDecreasingMutualStep] at hstep
        cases hstep
        simp [parityMeasure]

/-! ## 3. Parametric polymorphism via explicit dictionaries and monomorphization -/

structure MonoidDict (A : Type) where
  empty : A
  combine : A -> A -> A

def ValidMonoidDict {A : Type} (d : MonoidDict A) : Prop :=
  (forall x : A, d.combine d.empty x = x) /\
  (forall x : A, d.combine x d.empty = x) /\
  (forall x y z : A, d.combine (d.combine x y) z = d.combine x (d.combine y z))

def foldMonoid {A : Type} (d : MonoidDict A) (xs : List A) : A :=
  xs.foldl d.combine d.empty

def intAddMonoid : MonoidDict Int := {
  empty := 0
  combine := fun a b => a + b
}

def intMulMonoid : MonoidDict Int := {
  empty := 1
  combine := fun a b => a * b
}

def stringConcatMonoid : MonoidDict String := {
  empty := ""
  combine := fun a b => a ++ b
}

def foldIntAdd (xs : List Int) : Int :=
  xs.foldl (fun a b => a + b) 0

def foldIntMul (xs : List Int) : Int :=
  xs.foldl (fun a b => a * b) 1

def foldStringConcat (xs : List String) : String :=
  xs.foldl (fun a b => a ++ b) ""

structure OrdDict (A : Type) where
  le : A -> A -> Bool

def clampOrd {A : Type} (ord : OrdDict A) (lo hi x : A) : A :=
  if ord.le x lo then lo else if ord.le hi x then hi else x

def intOrdDict : OrdDict Int := {
  le := fun a b => decide (a <= b)
}

def stringOrdDict : OrdDict String := {
  le := fun a b => decide (a <= b)
}

def clampInt (lo hi x : Int) : Int :=
  if decide (x <= lo) then lo else if decide (hi <= x) then hi else x

def clampString (lo hi x : String) : String :=
  if decide (x <= lo) then lo else if decide (hi <= x) then hi else x

private theorem foldl_monoid_shift {A : Type} (d : MonoidDict A) (hv : ValidMonoidDict d)
    (acc : A) (xs : List A) :
    xs.foldl d.combine acc = d.combine acc (xs.foldl d.combine d.empty) := by
  induction xs generalizing acc with
  | nil =>
      simp [List.foldl, hv.2.1]
  | cons x rest ih =>
      simp only [List.foldl]
      rw [ih (d.combine acc x)]
      rw [ih (d.combine d.empty x)]
      rw [hv.1 x]
      rw [hv.2.2 acc x (rest.foldl d.combine d.empty)]

private theorem foldMonoid_append {A : Type} (d : MonoidDict A) (hv : ValidMonoidDict d)
    (xs ys : List A) :
    foldMonoid d (xs ++ ys) = d.combine (foldMonoid d xs) (foldMonoid d ys) := by
  unfold foldMonoid
  rw [List.foldl_append]
  exact foldl_monoid_shift d hv (xs.foldl d.combine d.empty) ys

private theorem valid_intAddMonoid : ValidMonoidDict intAddMonoid := by
  refine And.intro ?_ (And.intro ?_ ?_)
  next => intro x; simp [intAddMonoid]
  next => intro x; simp [intAddMonoid]
  next => intro x y z; simp [intAddMonoid]; omega

private theorem valid_intMulMonoid : ValidMonoidDict intMulMonoid := by
  refine And.intro ?_ (And.intro ?_ ?_)
  next => intro x; simp [intMulMonoid]
  next => intro x; simp [intMulMonoid]
  next => intro x y z; simp [intMulMonoid, Int.mul_assoc]

private theorem valid_stringConcatMonoid : ValidMonoidDict stringConcatMonoid := by
  refine And.intro ?_ (And.intro ?_ ?_)
  next => intro x; simp [stringConcatMonoid]
  next => intro x; simp [stringConcatMonoid]
  next => intro x y z; simp [stringConcatMonoid, String.append_assoc]

private theorem clampInt_in_bounds (lo hi x : Int) (h : lo <= hi) :
    lo <= clampOrd intOrdDict lo hi x /\ clampOrd intOrdDict lo hi x <= hi := by
  unfold clampOrd intOrdDict
  dsimp only
  by_cases h1 : x <= lo
  case pos =>
    simp [h1]
    exact h
  case neg =>
    by_cases h2 : hi <= x
    case pos =>
      simp [h1, h2]
      exact h
    case neg =>
      simp [h1, h2]
      omega

/-- Theorem 4: Explicit dictionary-passing polymorphism (`MonoidDict`, `OrdDict`)
satisfies identity/associativity/homomorphism laws, matches monomorphized
specializations for `Int` (add, mul) and `String` (concat), and `clampOrd`
guarantees interval bounds for `Int`. -/
theorem polymorphic_monoid_and_ord_dict_passing_sound :
    ValidMonoidDict intAddMonoid /\
    ValidMonoidDict intMulMonoid /\
    ValidMonoidDict stringConcatMonoid /\
    (forall {A : Type} (d : MonoidDict A), ValidMonoidDict d ->
      forall (xs ys : List A),
        foldMonoid d (xs ++ ys) = d.combine (foldMonoid d xs) (foldMonoid d ys)) /\
    (forall xs : List Int, foldIntAdd xs = foldMonoid intAddMonoid xs) /\
    (forall xs : List Int, foldIntMul xs = foldMonoid intMulMonoid xs) /\
    (forall xs : List String, foldStringConcat xs = foldMonoid stringConcatMonoid xs) /\
    (forall lo hi x : Int, clampInt lo hi x = clampOrd intOrdDict lo hi x) /\
    (forall lo hi x : String, clampString lo hi x = clampOrd stringOrdDict lo hi x) /\
    (forall lo hi x : Int, lo <= hi ->
      lo <= clampOrd intOrdDict lo hi x /\ clampOrd intOrdDict lo hi x <= hi) := by
  refine And.intro valid_intAddMonoid
    (And.intro valid_intMulMonoid
      (And.intro valid_stringConcatMonoid
        (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))
  next =>
    intro A d hv xs ys
    exact foldMonoid_append d hv xs ys
  next => intro xs; rfl
  next => intro xs; rfl
  next => intro xs; rfl
  next => intro lo hi x; rfl
  next => intro lo hi x; rfl
  next =>
    intro lo hi x h
    exact clampInt_in_bounds lo hi x h

/-! ## 4. Pure Hash#transform_values and Hash#select over association lists -/

abbrev AssocHash (K V : Type) := List (Prod K V)

def hashKeys {K V : Type} (h : AssocHash K V) : List K :=
  h.map Prod.fst

def hashLookup {K V : Type} [BEq K] : AssocHash K V -> K -> Option V
  | [], _ => none
  | (k', v) :: rest, k => if k' == k then some v else hashLookup rest k

def hashTransformValues {K V W : Type} (f : V -> W) (h : AssocHash K V) : AssocHash K W :=
  h.map (fun kv => (kv.1, f kv.2))

def hashSelect {K V : Type} (p : K -> V -> Bool) (h : AssocHash K V) : AssocHash K V :=
  h.filter (fun kv => p kv.1 kv.2)

private theorem hashKeys_transform {K V W : Type} (f : V -> W) (h : AssocHash K V) :
    hashKeys (hashTransformValues f h) = hashKeys h := by
  induction h with
  | nil => rfl
  | cons kv rest ih =>
      simp only [hashKeys, hashTransformValues, List.map] at ih |-
      rw [ih]

private theorem hashLookup_transform {K V W : Type} [BEq K] (f : V -> W)
    (h : AssocHash K V) (k : K) :
    hashLookup (hashTransformValues f h) k = Option.map f (hashLookup h k) := by
  induction h with
  | nil => rfl
  | cons kv rest ih =>
      cases kv with
      | mk k' v =>
          simp only [hashTransformValues, List.map, hashLookup] at ih |-
          cases hcmp : (k' == k) with
          | true => rfl
          | false => exact ih

private theorem hashTransform_fusion {K V W U : Type} (f : W -> U) (g : V -> W)
    (h : AssocHash K V) :
    hashTransformValues f (hashTransformValues g h) =
      hashTransformValues (fun v => f (g v)) h := by
  induction h with
  | nil => rfl
  | cons kv rest ih =>
      simp only [hashTransformValues, List.map] at ih |-
      rw [ih]

private theorem hashSelect_length_le {K V : Type} (p : K -> V -> Bool) (h : AssocHash K V) :
    (hashSelect p h).length <= h.length := by
  induction h with
  | nil => simp [hashSelect]
  | cons kv rest ih =>
      simp only [hashSelect, List.filter] at ih |-
      cases p kv.1 kv.2 with
      | false =>
          simp only [List.length_cons]
          omega
      | true =>
          simp only [List.length_cons]
          omega

private theorem hashSelect_all_true {K V : Type} (p : K -> V -> Bool) (h : AssocHash K V) :
    (hashSelect p h).all (fun kv => p kv.1 kv.2) = true := by
  induction h with
  | nil => rfl
  | cons kv rest ih =>
      simp only [hashSelect, List.filter] at ih |-
      cases hp : p kv.1 kv.2 with
      | false => exact ih
      | true => simp [List.all, hp, ih]

private theorem hashTransform_select_key_comm {K V W : Type} (f : V -> W)
    (pk : K -> Bool) (h : AssocHash K V) :
    hashTransformValues f (hashSelect (fun k _ => pk k) h) =
      hashSelect (fun k _ => pk k) (hashTransformValues f h) := by
  induction h with
  | nil => rfl
  | cons kv rest ih =>
      simp only [hashTransformValues, hashSelect, List.map, List.filter] at ih |-
      cases hp : pk kv.1 with
      | false =>
          simpa [hp] using ih
      | true =>
          simp only [List.map, ih]

/-- Theorem 5: Pure `Hash#transform_values` preserves exact key order, length,
lookup semantics, fuses under composition, commutes with key-based `Hash#select`,
and `Hash#select` preserves length and predicate invariants. -/
theorem hash_transform_values_preserves_keys_and_semantics :
    (forall {K V W : Type} (f : V -> W) (h : AssocHash K V),
      hashKeys (hashTransformValues f h) = hashKeys h) /\
    (forall {K V W : Type} (f : V -> W) (h : AssocHash K V),
      (hashTransformValues f h).length = h.length) /\
    (forall {K V W : Type} [BEq K] (f : V -> W) (h : AssocHash K V) (k : K),
      hashLookup (hashTransformValues f h) k = Option.map f (hashLookup h k)) /\
    (forall {K V W U : Type} (f : W -> U) (g : V -> W) (h : AssocHash K V),
      hashTransformValues f (hashTransformValues g h) =
        hashTransformValues (fun v => f (g v)) h) /\
    (forall {K V : Type} (p : K -> V -> Bool) (h : AssocHash K V),
      (hashSelect p h).length <= h.length /\
      (hashSelect p h).all (fun kv => p kv.1 kv.2) = true) /\
    (forall {K V W : Type} (f : V -> W) (pk : K -> Bool) (h : AssocHash K V),
      hashTransformValues f (hashSelect (fun k _ => pk k) h) =
        hashSelect (fun k _ => pk k) (hashTransformValues f h)) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  next =>
    intro K V W f h
    exact hashKeys_transform f h
  next =>
    intro K V W f h
    simp [hashTransformValues]
  next =>
    intro K V W _ f h k
    exact hashLookup_transform f h k
  next =>
    intro K V W U f g h
    exact hashTransform_fusion f g h
  next =>
    intro K V p h
    exact And.intro (hashSelect_length_le p h) (hashSelect_all_true p h)
  next =>
    intro K V W f pk h
    exact hashTransform_select_key_comm f pk h

/-! ## 5. Impure closure mutation counterexample and fail-closed boundary -/

/-- State-passing model of an impure closure that mutates a captured outer
counter `acc := acc + 1` and returns `x + acc`. -/
def impureMapInc : Int -> List Int -> Prod (List Int) Int
  | acc, [] => ([], acc)
  | acc, x :: xs =>
      let acc1 := acc + 1
      let y := x + acc1
      let res := impureMapInc acc1 xs
      (y :: res.1, res.2)

/-- Sequential execution of `xs.map(impure).map(impure)` sharing one captured counter. -/
def impureMapSequential (init : Int) (xs : List Int) : Prod (List Int) Int :=
  let pass1 := impureMapInc init xs
  impureMapInc pass1.2 pass1.1

/-- Fused single-pass execution of `xs.map { |x| impure(impure(x)) }` sharing the same counter. -/
def impureMapFused : Int -> List Int -> Prod (List Int) Int
  | acc, [] => ([], acc)
  | acc, x :: xs =>
      let acc1 := acc + 1
      let y1 := x + acc1
      let acc2 := acc1 + 1
      let y2 := y1 + acc2
      let res := impureMapFused acc2 xs
      (y2 :: res.1, res.2)

structure BoundaryProfile where
  hasImpureClosureMutation : Bool
  hasCapturedIvarAliasing : Bool
  hasImpredicativeHigherRank : Bool
  hasUnmeasuredMutualRecursion : Bool
  hasDynamicProcEval : Bool
  deriving Repr, BEq, DecidableEq

structure BoundaryDecision where
  status : VerifyStatus
  normativeApproved : Bool
  wholeProgramDecision : VerifyStatus
  deriving Repr, BEq, DecidableEq

def isUnsupportedBoundary (b : BoundaryProfile) : Bool :=
  b.hasImpureClosureMutation ||
  b.hasCapturedIvarAliasing ||
  b.hasImpredicativeHigherRank ||
  b.hasUnmeasuredMutualRecursion ||
  b.hasDynamicProcEval

def evaluateBoundary (b : BoundaryProfile) : BoundaryDecision :=
  if isUnsupportedBoundary b then
    {
      status := VerifyStatus.unknown
      normativeApproved := false
      wholeProgramDecision := VerifyStatus.unknown
    }
  else
    {
      status := VerifyStatus.checked
      normativeApproved := false
      wholeProgramDecision := VerifyStatus.unknown
    }

/-- Theorem 6: Impure closure mutation breaks map fusion (concrete counterexample
on `[10, 20]` with initial counter `0`: sequential `[14, 26]` vs fused `[13, 27]`),
and any impure closure mutation, captured-ivar aliasing, unbounded impredicative
higher-rank polymorphism, unmeasured mutual recursion, or dynamic proc/eval
fails closed to `VerifyStatus.unknown` with `normativeApproved = false`. -/
theorem impure_closure_mutation_or_unbounded_recursion_fails_closed :
    (impureMapSequential 0 [10, 20]).1 = [14, 26] /\
    (impureMapFused 0 [10, 20]).1 = [13, 27] /\
    (impureMapSequential 0 [10, 20]).1 != (impureMapFused 0 [10, 20]).1 /\
    (forall b : BoundaryProfile,
      (b.hasImpureClosureMutation = true \/
       b.hasCapturedIvarAliasing = true \/
       b.hasImpredicativeHigherRank = true \/
       b.hasUnmeasuredMutualRecursion = true \/
       b.hasDynamicProcEval = true) ->
      (evaluateBoundary b).status = VerifyStatus.unknown /\
      (evaluateBoundary b).normativeApproved = false /\
      (evaluateBoundary b).wholeProgramDecision = VerifyStatus.unknown) /\
    (forall b : BoundaryProfile,
      (evaluateBoundary b).normativeApproved = false /\
      (evaluateBoundary b).wholeProgramDecision = VerifyStatus.unknown) := by
  refine And.intro rfl (And.intro rfl (And.intro (by decide) (And.intro ?_ ?_)))
  next =>
    intro b hdisj
    have hunsup : isUnsupportedBoundary b = true := by
      unfold isUnsupportedBoundary
      rcases hdisj with h1 | h2 | h3 | h4 | h5
      case inl => simp [h1]
      case inr.inl => simp [h2]
      case inr.inr.inl => simp [h3]
      case inr.inr.inr.inl => simp [h4]
      case inr.inr.inr.inr => simp [h5]
    simp [evaluateBoundary, hunsup]
  next =>
    intro b
    unfold evaluateBoundary
    cases isUnsupportedBoundary b <;> simp

end CompilerHigherOrderPoly
