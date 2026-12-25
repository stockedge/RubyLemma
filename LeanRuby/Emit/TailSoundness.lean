/-! # Tail-loop and trampoline soundness

This file models the two stack-flat tail-call strategies used by `LeanRuby.Emit.Tail`:

* `selfLoop`: a method whose self calls are all in tail position is compiled to a
  `while true ... next` loop (`selfLoopStrategy`). `evalTailLoop` models that iterative
  transition sharing one `step` function. It is a model of the iterative loop transition,
  not a full compilation semantics for arbitrary `RExpr` trees.
* `trampoline`: a cycle of mutually tail-calling methods returns `LeanRuntime::TailCall`
  values that `LeanRuntime.run_tail_calls` bounces in a flat loop (`trampolineStrategy`).
  `runTrampoline` models that flat bounce loop over `Bounce` values.

The direct-recursion fuel evaluators `evalDirectRec` and `evalMutualRec` are used as the
reference semantics; the corresponding loop/trampoline evaluators agree with them, preserve
`done` results, and are monotone in the available fuel. -/

namespace LeanRuby.Emit.TailSoundness

/-- One transition of a self-tail-loop evaluation: either return a final value or continue
with a new state. -/
inductive Step (α β : Type) where
  | done (val : β)
  | next (state : α)

/-- Direct recursive evaluation of a step function, consuming one unit of fuel per call. -/
def evalDirectRec {α β : Type} (step : α → Step α β) : Nat → α → Option β
  | 0, _ => none
  | fuel + 1, s =>
    match step s with
    | .done v => some v
    | .next s' => evalDirectRec step fuel s'

/-- Iterative `while true ... next` model of a `selfLoop` method. Each iteration applies
`step` to the current state; `.next s'` updates the state and continues the loop.

Note: this models the iterative tail-loop transition sharing `step`, not full Ruby AST
compilation (or the emitted Ruby text) of an arbitrary `RExpr`. -/
def evalTailLoop {α β : Type} (step : α → Step α β) : Nat → α → Option β
  | 0, _ => none
  | fuel + 1, s =>
    match step s with
    | .done v => some v
    | .next s' => evalTailLoop step fuel s'

/-- One bounce in a trampoline: either return the final result or request a tail call to
`target` with `arg`. -/
inductive Bounce (fnId arg result : Type) where
  | done (val : result)
  | call (target : fnId) (arg : arg)

/-- Direct mutual-recursion evaluation, consuming one unit of fuel per dispatch. -/
def evalMutualRec {fnId arg result : Type}
    (dispatch : fnId → arg → Bounce fnId arg result) :
    Nat → fnId → arg → Option result
  | 0, _, _ => none
  | fuel + 1, f, a =>
    match dispatch f a with
    | .done v => some v
    | .call target arg' => evalMutualRec dispatch fuel target arg'

/-- Flat trampoline model of `LeanRuntime.run_tail_calls`: repeatedly bounce `Bounce.call`
values by invoking `dispatch` until a `Bounce.done` value is produced. -/
def runTrampoline {fnId arg result : Type}
    (dispatch : fnId → arg → Bounce fnId arg result) :
    Nat → fnId → arg → Option result
  | 0, _, _ => none
  | fuel + 1, f, a =>
    match dispatch f a with
    | .done v => some v
    | .call target arg' => runTrampoline dispatch fuel target arg'

/-- The iterative self-tail-loop evaluator agrees with direct recursive evaluation. -/
theorem tailLoop_eq_directRec {α β : Type} (step : α → Step α β) (fuel : Nat) (s : α) :
    evalTailLoop step fuel s = evalDirectRec step fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [evalTailLoop, evalDirectRec]
    cases step s with
    | done v => rfl
    | next s' => exact ih s'

/-- A `done` transition terminates immediately once at least one unit of fuel is available. -/
theorem tailLoop_terminates_in_zero_of_done {α β : Type} (step : α → Step α β)
    (fuel : Nat) (s : α) (v : β) (h : step s = .done v) :
    evalTailLoop step (fuel + 1) s = some v := by
  simp [evalTailLoop, h]

/-- A `next` transition continues the self-loop with the updated state. -/
theorem tailLoop_step_continue {α β : Type} (step : α → Step α β)
    (fuel : Nat) (s s' : α) (h : step s = .next s') :
    evalTailLoop step (fuel + 1) s = evalTailLoop step fuel s' := by
  simp [evalTailLoop, h]

/-- The flat trampoline evaluator agrees with direct mutual-recursion evaluation. -/
theorem trampoline_eq_mutualRec {fnId arg result : Type}
    (dispatch : fnId → arg → Bounce fnId arg result) (fuel : Nat) (f : fnId) (a : arg) :
    runTrampoline dispatch fuel f a = evalMutualRec dispatch fuel f a := by
  induction fuel generalizing f a with
  | zero => rfl
  | succ n ih =>
    simp only [runTrampoline, evalMutualRec]
    cases dispatch f a with
    | done v => rfl
    | call target arg' => exact ih target arg'

/-- A `done` bounce is returned unchanged by the trampoline once one unit of fuel is
available. -/
theorem trampoline_preserves_done {fnId arg result : Type}
    (dispatch : fnId → arg → Bounce fnId arg result)
    (fuel : Nat) (f : fnId) (a : arg) (v : result)
    (h : dispatch f a = .done v) :
    runTrampoline dispatch (fuel + 1) f a = some v := by
  simp [runTrampoline, h]

/-- Extra fuel cannot change a terminating self-loop result. -/
theorem tailLoop_add_fuel_monotone {α β : Type} (step : α → Step α β)
    (fuel extra : Nat) (s : α) (v : β)
    (h : evalTailLoop step fuel s = some v) :
    evalTailLoop step (fuel + extra) s = some v := by
  induction fuel generalizing s with
  | zero => simp [evalTailLoop] at h
  | succ n ih =>
    rw [Nat.add_right_comm n 1 extra]
    simp only [evalTailLoop] at h ⊢
    cases hs : step s with
    | done val =>
      simp only [hs] at h ⊢
      exact h
    | next s' =>
      simp only [hs] at h ⊢
      exact ih s' h

/-- Extra fuel cannot change a terminating trampoline result. -/
theorem trampoline_add_fuel_monotone {fnId arg result : Type}
    (dispatch : fnId → arg → Bounce fnId arg result)
    (fuel extra : Nat) (f : fnId) (a : arg) (v : result)
    (h : runTrampoline dispatch fuel f a = some v) :
    runTrampoline dispatch (fuel + extra) f a = some v := by
  induction fuel generalizing f a with
  | zero => simp [runTrampoline] at h
  | succ n ih =>
    rw [Nat.add_right_comm n 1 extra]
    simp only [runTrampoline] at h ⊢
    cases hs : dispatch f a with
    | done val =>
      simp only [hs] at h ⊢
      exact h
    | call target arg' =>
      simp only [hs] at h ⊢
      exact ih target arg' h

/-! #### Concrete sanity examples -/

/-- Countdown from `n` while accumulating `acc + n + ... + 0`. -/
def countdownStep : Nat × Nat → Step (Nat × Nat) Nat
  | (0, acc) => .done acc
  | (n + 1, acc) => .next (n, acc + (n + 1))

#guard evalTailLoop countdownStep 6 (5, 0) = some 15
#guard evalDirectRec countdownStep 6 (5, 0) = some 15
#guard evalTailLoop countdownStep 4 (3, 0) = some 6

/-- Mutual even/odd dispatch. -/
inductive ParityFn where
  | even
  | odd

def parityDispatch : ParityFn → Nat → Bounce ParityFn Nat Bool
  | .even, 0 => .done true
  | .even, n + 1 => .call .odd n
  | .odd, 0 => .done false
  | .odd, n + 1 => .call .even n

#guard runTrampoline parityDispatch 10 .even 6 = some true
#guard runTrampoline parityDispatch 10 .even 5 = some false
#guard runTrampoline parityDispatch 10 .odd 5 = some true
#guard evalMutualRec parityDispatch 10 .even 6 = some true
#guard evalTailLoop (fun n : Nat => if n = 0 then Step.done 0 else Step.next (n - 1)) 7 5 = some 0

/-! #### Axiom audit -/

#print axioms tailLoop_eq_directRec
#print axioms tailLoop_terminates_in_zero_of_done
#print axioms tailLoop_step_continue
#print axioms trampoline_eq_mutualRec
#print axioms trampoline_preserves_done
#print axioms tailLoop_add_fuel_monotone
#print axioms trampoline_add_fuel_monotone

end LeanRuby.Emit.TailSoundness
