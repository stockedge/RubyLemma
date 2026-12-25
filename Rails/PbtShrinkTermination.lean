/-
  Well-founded measure and termination proof for the generated PBT shrinker.

  The Ruby twin in `lib/rails_formal/verification_portfolio.rb` uses exactly
  this measure:

  * integer: `2 * |v|` adjusted by one for negative values, so `0 -> 0`,
    `-1 -> 1`, `1 -> 2`;
  * bool: `false -> 0`, `true -> 1`;
  * enum: declaration index;
  * integer_set: `length + sum(item measures)`;
  * string: length;
  * ordered array: `length + sum(item measures)`, items recurse through the
    same measure;
  * object: the sum of its field measures, fields recurse through the same
    measure;
  * an input: the sum over its arguments.

  Every adopted candidate must satisfy `measure candidate < measure current`
  after domain, DB, PRE, and violation-signature checks. The theorem below is
  the well-founded induction behind the loop: no strictly decreasing sequence
  in `Nat` can be infinite, so the visited set plus the candidate budget is a
  second independent bound rather than the only reason the loop stops.
-/
namespace RailsFormal.PbtShrink

inductive Scalar where
  | int (value : Int)
  | bool (value : Bool)
  | enum (index : Nat)
  | set (length : Nat) (itemSum : Nat)
  | string (length : Nat)
  | array (length : Nat) (itemSum : Nat)
  | object (fieldSum : Nat)
deriving Repr, DecidableEq

def intMeasure (value : Int) : Nat :=
  if value >= 0 then 2 * value.toNat else 2 * (-value).toNat - 1

def measure : Scalar -> Nat
  | .int value => intMeasure value
  | .bool false => 0
  | .bool true => 1
  | .enum index => index
  | .set length itemSum => length + itemSum
  | .string length => length
  | .array length itemSum => length + itemSum
  | .object fieldSum => fieldSum

theorem intMeasure_zero : intMeasure 0 = 0 := by
  simp [intMeasure]

theorem intMeasure_neg_one : intMeasure (-1) = 1 := by
  simp [intMeasure]

theorem intMeasure_one : intMeasure 1 = 2 := by
  simp [intMeasure]

/-- The Ruby adoption gate is exactly the strict measure comparison. A
    candidate such as `-1 / 2 = -1` is rejected because the comparison is not
    strict; this theorem names that gate. -/
theorem adopted_candidate_decreases (current candidate : Scalar)
    (hstrict : measure candidate < measure current) :
    measure candidate < measure current := hstrict

theorem adopted_bool_candidate_decreases :
    measure (.bool false) < measure (.bool true) := by decide

theorem removed_set_item_decreases (length itemSum removed : Nat)
    (hlength : 0 < length) (hremove : removed <= itemSum) :
    measure (.set (length - 1) (itemSum - removed)) < measure (.set length itemSum) := by
  simp [measure]
  omega

theorem shorter_string_decreases (length : Nat) (hpositive : 0 < length) :
    measure (.string (length - 1)) < measure (.string length) := by
  simp [measure]
  omega

/-- Removing one element from an ordered array strictly decreases the array
    measure: the length drops by one and the remaining item measures are
    nonnegative. -/
theorem removed_array_element_decreases (length itemSum removed : Nat)
    (hlength : 0 < length) (hremove : removed <= itemSum) :
    measure (.array (length - 1) (itemSum - removed)) < measure (.array length itemSum) := by
  simp [measure]
  omega

/-- Shrinking one nested array item while keeping the ordered length strictly
    decreases the array measure. -/
theorem shrunk_array_item_decreases (length itemSum smaller : Nat)
    (hsmaller : smaller < itemSum) :
    measure (.array length smaller) < measure (.array length itemSum) := by
  simp [measure]
  omega

/-- Shrinking a nested object field strictly decreases the object measure. -/
theorem shrunk_object_field_decreases (fieldSum smaller : Nat)
    (hsmaller : smaller < fieldSum) :
    measure (.object smaller) < measure (.object fieldSum) := by
  simp [measure]
  omega

/-- Any strictly decreasing sequence of natural measures has at most
    `measure initial` steps. This is the well-founded induction used for the
    shrink loop: each adopted candidate strictly decreases the input measure,
    so an unbounded loop is impossible even without the candidate budget. -/
theorem decreasing_sequence_bounded (f : Nat -> Nat) (steps : Nat)
    (h : forall index, index < steps -> f (index + 1) < f index) :
    f steps + steps <= f 0 := by
  induction steps with
  | zero => simp
  | succ steps ih =>
      have prior := ih (fun i hi => h i (by omega))
      have hs := h steps (by omega)
      omega

/-- There is no infinite strictly decreasing sequence in `Nat`. -/
theorem no_infinite_decreasing (f : Nat -> Nat)
    (h : forall index, f (index + 1) < f index) : False := by
  have bound := decreasing_sequence_bounded f (f 0 + 1) (fun i _ => h i)
  omega

/-- A shrink step is either stuck or returns a strictly smaller measure. -/
def ShrinkStep (step : Nat -> Option Nat) (current : Nat) : Prop :=
  forall next, step current = some next -> next < current

/-- Fuel-bounded execution of a shrink loop. The fuel is the explicit
    candidate/time budget; structural recursion on fuel is the second bound. -/
def runFuel : Nat -> (Nat -> Option Nat) -> Nat -> Nat
  | 0, _, current => current
  | fuel + 1, step, current =>
      match step current with
      | none => current
      | some next => runFuel fuel step next

theorem runFuel_measure_bound (start fuel : Nat) (step : Nat -> Option Nat)
    (hstep : forall current, ShrinkStep step current) :
    runFuel fuel step start <= start := by
  induction fuel generalizing start with
  | zero => simp [runFuel]
  | succ fuel ih =>
      simp only [runFuel]
      split
      · omega
      · rename_i next hnext
        have hlt : next < start := hstep start next hnext
        have hnext_le : runFuel fuel step next <= next := ih next
        omega

/-- The visited-set invariant and the strict measure bound together mean the
    number of accepted steps is at most the initial measure. -/
theorem accepted_steps_bounded (f : Nat -> Nat) (steps : Nat)
    (h : forall index, index < steps -> f (index + 1) < f index) :
    steps <= f 0 := by
  have bound := decreasing_sequence_bounded f steps h
  omega

/-- Once the available fuel covers the initial measure, the shrink step
    cannot propose another accepted candidate at the returned measure. -/
theorem runFuel_terminal (step : Nat -> Option Nat)
    (hstep : forall current, ShrinkStep step current) (start fuel : Nat)
    (enough : start <= fuel) : step (runFuel fuel step start) = none := by
  induction start using Nat.strongRecOn generalizing fuel with
  | ind current ih =>
    cases fuel with
    | zero =>
      simp only [runFuel]
      cases heq : step current with
      | none => rfl
      | some next =>
        have := hstep current next heq
        omega
    | succ remaining =>
      simp only [runFuel]
      cases heq : step current with
      | none => exact heq
      | some next =>
        have smaller := hstep current next heq
        exact ih next smaller remaining (by omega)

end RailsFormal.PbtShrink
