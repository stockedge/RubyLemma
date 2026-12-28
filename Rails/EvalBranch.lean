namespace EvalBranch

inductive Op where
  | subject (id : Nat)
  | caseTest (id offset : Nat) (answer : Bool)
  | test (offset : Nat) (answer : Bool)
  | neg | dup | pop
  | branch (polarity : Bool) (target : Nat)
  | jump (target : Nat)
  | literal (bytes : List Nat)
  | concat | sendEval | halt

abbrev Result := Option (List Nat × List Nat)

inductive Value where
  | subject (id : Nat)
  | bool (v : Bool)
  | bytes (bs : List Nat)

inductive Step where
  | next (pc : Nat) (stack : List Value) (seen : List Nat)
  | stop (result : Result)

def step (code : List Op) (pc : Nat) (stack : List Value) (seen : List Nat) : Step :=
    match code[pc]?, stack with
    | some .halt, _ => .stop none
    | some (.subject id), s => .next (pc+1) (.subject id::s) seen
    | some (.caseTest id i v), .subject key::s =>
      if id == key then .next (pc+1) (.bool v::.subject key::s) (i::seen) else .stop none
    | some (.test i v), s => .next (pc+1) (.bool v::s) (i::seen)
    | some .neg, .bool v::s => .next (pc+1) (.bool (!v)::s) seen
    | some .dup, v::s => .next (pc+1) (v::v::s) seen
    | some .pop, _::s => .next (pc+1) s seen
    | some (.branch b target), .bool v::s =>
      .next (if v == b then target else pc+1) s seen
    | some (.jump target), s => .next target s seen
    | some (.literal bs), s => .next (pc+1) (.bytes bs::s) seen
    | some .concat, .bytes right::.bytes left::s =>
      .next (pc+1) (.bytes (left ++ right)::s) seen
    | some .sendEval, [.bytes bs] => .stop (some (bs,seen.reverse))
    | _, _ => .stop none


def run (code : List Op) : Nat → Nat → List Value → List Nat → Result
  | 0, _, _, _ => none
  | fuel+1, pc, stack, seen =>
    match step code pc stack seen with
    | .next dest tail trace => run code fuel dest tail trace
    | .stop result => result

structure Checkpoint where
  remaining : Nat
  stack : List Value
  seen : List Nat

def seek (code : List Op) (target : Nat) : Nat → Nat → List Value → List Nat → Option Checkpoint
  | 0, _, _, _ => none
  | fuel+1, pc, stack, seen =>
    if pc = target then some ⟨fuel+1,stack,seen⟩ else
    match step code pc stack seen with
    | .next dest tail trace => seek code target fuel dest tail trace
    | .stop _ => none

theorem resume (code : List Op) (target fuel pc : Nat) (s : List Value) (seen : List Nat)
    (c : Checkpoint) (h : seek code target fuel pc s seen = some c) :
    run code fuel pc s seen = run code c.remaining target c.stack c.seen := by
  induction fuel generalizing pc s seen with
  | zero => contradiction
  | succ fuel ih =>
    rw [seek] at h
    split at h
    · rename_i he
      subst pc
      cases h
      rfl
    · rw [run]
      split at h
      · rename_i dest tail trace e
        exact ih dest tail trace h
      · contradiction

def entry (code : List Op) (target : Nat) := seek code target code.length 0 [] []

def execute (code : List Op) : Result := run code code.length 0 [] []

end EvalBranch
