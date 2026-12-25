import Std

namespace GenHash

abbrev Key := List Nat
abbrev Entries := List (Prod Key (Option Int))

inductive Test where
  | present | nilValue | equal (v : Option Int) | different (v : Option Int)

inductive Access where
  | bracket
  | strict
  | fallback (v : Option Int)

-- Outer none denotes a missing strict fetch (KeyError).
def resolve (a : Access) (found : Option (Option Int)) : Option (Option Int) :=
  match found with
  | some v => some v
  | none => match a with
    | .bracket => some none
    | .strict => none
    | .fallback v => some v

structure Source where
  access : Access

  key : Key
  test : Test

inductive Op where
  | has (k : Key) | read (a : Access) (k : Key) | nilCheck
  | eq (v : Option Int) | ne (v : Option Int)

def lookup (k : Key) : Entries -> Option (Option Int)
  | [] => none
  | (j,v) :: rest => if k == j then some v else lookup k rest

theorem presence (k : Key) (xs : Entries) :
    (lookup k xs).isSome = xs.any (fun p => k == p.1) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨j,v⟩
    cases h : k == j <;> simp [lookup, h, ih]

def denote (xs : Entries) (s : Source) : Option Bool :=
  let result := resolve s.access (lookup s.key xs)
  match s.test with
  | .present => some (xs.any (fun p => s.key == p.1))
  | .nilValue => result.map Option.isNone
  | .equal n => result.map (fun v => decide (v = n))
  | .different n => result.map (fun v => !decide (v = n))

theorem strict_missing (xs : Entries) (k : Key) (h : lookup k xs = none) :
    denote xs (Source.mk .strict k .nilValue) = none := by
  simp [denote, h, resolve]

theorem existing_nil (v : Option Int) :
    resolve (.fallback v) (some none) = some none := by rfl

def project (xs : Entries) (k : Key) : Entries :=
  match lookup k xs with
  | none => []
  | some v => [(k,v)]

theorem lookup_project (xs : Entries) (k : Key) :
    lookup k (project xs k) = lookup k xs := by
  unfold project
  cases lookup k xs <;> simp [lookup]

theorem projection_preserves (xs : Entries) (s : Source) :
    denote (project xs s.key) s = denote xs s := by
  simp only [denote, <- presence, lookup_project]

def lower (s : Source) : List Op :=
  match s.test with
  | .present => [.has s.key]
  | .nilValue => [.read s.access s.key, .nilCheck]
  | .equal n => [.read s.access s.key, .eq n]
  | .different n => [.read s.access s.key, .ne n]

def run (xs : Entries) : List Op -> Option (Option Bool)
  | [.has k] => some (some (lookup k xs).isSome)
  | [.read a k, .nilCheck] => some ((resolve a (lookup k xs)).map Option.isNone)
  | [.read a k, .eq n] => some ((resolve a (lookup k xs)).map (fun v => decide (v = n)))
  | [.read a k, .ne n] => some ((resolve a (lookup k xs)).map (fun v => !decide (v = n)))
  | _ => none

theorem preserves (xs : Entries) (s : Source) :
    run xs (lower s) = some (denote xs s) := by
  rcases s with ⟨a,k,t⟩
  cases t <;> simp [lower, run, denote, presence]

-- Keys use a tag byte (0 for String, 1 for Symbol) followed by UTF-8.
def canonical : Key -> Key
  | 1 :: bytes => 0 :: bytes
  | k => k

def indifferent (s : Source) : Source := { s with key := canonical s.key }

def convertOp : Op -> Op
  | .has k => .has (canonical k)
  | .read a k => .read a (canonical k)
  | op => op

theorem key_agreement (xs : Entries) (bytes : Key) (t : Test) (a : Access) :
    denote xs (indifferent (Source.mk a (1 :: bytes) t)) =
    denote xs (indifferent (Source.mk a (0 :: bytes) t)) := by rfl

theorem indifferent_preserves (xs : Entries) (s : Source) :
    run xs ((lower s).map convertOp) = some (denote xs (indifferent s)) := by
  have h : (lower s).map convertOp = lower (indifferent s) := by
    cases s with
    | mk a k t => cases t <;> rfl
  rw [h, preserves]

end GenHash
