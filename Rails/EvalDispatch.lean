namespace EvalDispatch

abbrev Entries := List (Int × Nat)

structure Dispatch where
  table : Entries
  miss : Nat
  tests : Entries
  fallthrough : Nat

def lookup (x : Int) : Entries → Option Nat
  | [] => none
  | (key,target)::rest => if x = key then some target else lookup x rest

def linear (x : Int) (fallback : Nat) : Entries → Nat
  | [] => fallback
  | (key,target)::rest => if key = x then target else linear x fallback rest

def fast (d : Dispatch) (x : Int) := (lookup x d.table).getD d.miss

def slow (d : Dispatch) (x : Int) := linear x d.fallthrough d.tests

def check (d : Dispatch) : Bool :=
  d.miss == d.fallthrough &&
    (d.table ++ d.tests).all fun p => fast d p.1 == slow d p.1

theorem missLookup (xs : Entries) (x : Int) (h : x ∉ xs.map Prod.fst) :
    lookup x xs = none := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map,List.mem_cons,not_or] at h
    simp [lookup,h.1,ih h.2]

theorem missLinear (xs : Entries) (x : Int) (n : Nat) (h : x ∉ xs.map Prod.fst) :
    linear x n xs = n := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map,List.mem_cons,not_or] at h
    simp [linear,Ne.symm h.1,ih h.2]

theorem sound (d : Dispatch) (h : check d = true) (x : Int) : fast d x = slow d x := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  by_cases hit : x ∈ (d.table ++ d.tests).map Prod.fst
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hit
    exact h.2 p hp
  · simp only [List.map_append,List.mem_append,not_or] at hit
    simp [fast,slow,missLookup _ _ hit.1,missLinear _ _ _ hit.2,h.1]

theorem resume {α : Type} (d : Dispatch) (h : check d = true) (x : Int) (next : Nat → α) :
    next (fast d x) = next (slow d x) := congrArg next (sound d h x)

inductive Flow where
  | test | branch (dest : Nat) | pop | other
  deriving DecidableEq, BEq

def lands (starts : List Nat) (code : List Flow) (raw pc : Nat) : Bool :=
  starts[pc]? == some raw && starts[pc+1]? == some (raw+1) && code[pc]? == some .pop

def aligned (starts : List Nat) (code : List Flow) (fallback : Nat) :
    Nat → Nat → Entries → Bool
  | pc, raw, [] => raw == fallback && lands starts code fallback pc
  | pc, raw, (_,dest)::rest =>
    match code[pc+1]? with
    | some (.branch target) =>
      starts[pc]? == some raw && starts[pc+1]? == some (raw+3) &&
      code[pc]? == some .test && lands starts code dest target &&
      aligned starts code fallback (pc+2) (raw+4) rest
    | _ => false

def route (code : List Flow) (x : Int) : Nat → Entries → Nat
  | pc, [] => pc
  | pc, (key,_)::rest =>
    match code[pc+1]? with
    | some (.branch target) => if key = x then target else route code x (pc+2) rest
    | _ => pc

theorem linearRoute (starts : List Nat) (code : List Flow) (fallback pc raw : Nat)
    (tests : Entries) (x : Int) (ok : aligned starts code fallback pc raw tests = true) :
    lands starts code (linear x fallback tests) (route code x pc tests) = true := by
  induction tests generalizing pc raw with
  | nil =>
    simp only [aligned,Bool.and_eq_true] at ok
    exact ok.2
  | cons p rest ih =>
    rw [aligned] at ok
    split at ok
    · rename_i target h
      simp only [Bool.and_eq_true] at ok
      rw [linear,route,h]
      by_cases eq : p.1 = x
      · simpa [eq] using ok.1.2
      · simpa [eq] using ih (pc+2) (raw+4) ok.2
    · contradiction

theorem relocated (d : Dispatch) (starts : List Nat) (code : List Flow) (pc raw : Nat)
    (h : check d = true) (ok : aligned starts code d.fallthrough pc raw d.tests = true)
    (x : Int) : lands starts code (fast d x) (route code x pc d.tests) = true := by
  rw [sound d h x]
  exact linearRoute starts code d.fallthrough pc raw d.tests x ok

-- The suffix may include a receiver, intermediate strings or outer case subjects.
inductive Cell (α : Type) where
  | key (n : Int)
  | flag (b : Bool)
  | saved (v : α)

abbrev Stack (α : Type) := List (Cell α)

variable {α : Type}

def dup : Stack α → Option (Stack α)
  | v::s => some (v::v::s)
  | [] => none

def dispatchStep (d : Dispatch) : Stack α → Option (Nat × Stack α)
  | .key x::s => some (fast d x,s)
  | _ => none

def popAt : Nat × Stack α → Option (Nat × Stack α)
  | (pc,_::s) => some (pc+1,s)
  | _ => none

def topOne : Stack α → Option (Stack α)
  | a::b::s => some (b::a::b::s)
  | _ => none

def caseEq : Stack α → Option (Stack α)
  | .key x::.key k::s => some (.flag (decide (k = x))::s)
  | _ => none

def fallbackRun (miss : Nat) : Entries → Stack α → Option (Nat × Stack α)
  | [], s => popAt (miss,s)
  | (k,target)::rest, s => do
    let values ← topOne (.key k::s)
    let .flag hit::tail ← caseEq values | none
    if hit then popAt (target,tail) else fallbackRun miss rest tail

def fastRun (d : Dispatch) (s : Stack α) :=
  ((dup s).bind (dispatchStep d)).bind popAt

theorem fallbackStack (miss : Nat) (tests : Entries) (x : Int) (s : Stack α) :
    fallbackRun miss tests (.key x::s) = some (linear x miss tests + 1,s) := by
  induction tests with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k,target⟩
    by_cases h : k = x
    · simp [fallbackRun,topOne,caseEq,h,popAt,linear]
    · simp [fallbackRun,topOne,caseEq,h,linear,ih]

theorem stackAgreement (d : Dispatch) (ok : check d = true) (x : Int) (s : Stack α) :
    fastRun d (.key x::s) = some (fast d x + 1,s) ∧
    fallbackRun d.fallthrough d.tests (.key x::s) = some (fast d x + 1,s) := by
  constructor
  · rfl
  · rw [sound d ok x]
    exact fallbackStack _ _ _ _

end EvalDispatch
