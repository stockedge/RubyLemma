import Std

namespace GenArray

abbrev Values := List (Option Int)

/-- Read from the end for negative indices. A missing element and nil both
    return none, but a failed index conversion is handled separately. -/
def lookup (xs : Values) (i : Int) : Option Int :=
  if i < 0 then xs.reverse[(-i-1).toNat]?.join else xs[i.toNat]?.join

def aref (xs : Values) (i : Int) : Option Int :=
  let offset := if i < 0 then (xs.length : Int) + i else i
  if offset < 0 then none else xs[offset.toNat]?.join

theorem negative_index (xs : Values) (i : Int) : aref xs i = lookup xs i := by
  unfold aref lookup
  by_cases h : i < 0
  · simp only [h, ite_true]
    by_cases hi : (-i-1).toNat < xs.length
    · rw [List.getElem?_reverse hi, ite_eq_right (by omega)]
      rw [show ((xs.length : Int) + i).toNat = xs.length - 1 - (-i-1).toNat by omega]
    · rw [ite_eq_left (by omega), List.getElem?_eq_none (by rw [List.length_reverse]; omega)]
      rfl
  · simp [h]

inductive Test where
  | missing
  | equal (expected : Option Int)
  | different (expected : Option Int)

inductive Part where
  | input
  | item (value : Option Int)

def expand (xs : Values) : List Part -> Values
  | [] => []
  | .input :: ps => xs ++ expand xs ps
  | .item v :: ps => v :: expand xs ps

def assemble (xs : Values) : List Part -> Values -> Values
  | [], acc => acc
  | .input :: ps, acc => assemble xs ps (acc ++ xs)
  | .item v :: ps, acc => assemble xs ps (acc ++ [v])

theorem assemble_correct (xs : Values) (ps : List Part) (acc : Values) :
    assemble xs ps acc = acc ++ expand xs ps := by
  induction ps generalizing acc with
  | nil => simp [assemble, expand]
  | cons p ps ih => cases p <;> simp [assemble, expand, ih]

structure Source where
  parts : List Part

  index : Int
  test : Test

inductive Op where
  | build (parts : List Part) | push (n : Int) | aref | nilCheck | putNil | eq | ne

def valid (i : Int) := decide (-2147483648 ≤ i ∧ i ≤ 2147483647)

def denote (xs : Values) (p : Source) : Option Bool :=
  let xs := expand xs p.parts
  if valid p.index then
    some (match p.test with
      | .missing => (lookup xs p.index).isNone
      | .different v => !decide (lookup xs p.index = v)
      | .equal v => decide (lookup xs p.index = v))
  else none

def lower (p : Source) : List Op :=
  [.build p.parts, .push p.index, .aref] ++
    match p.test with
    | .missing => [.nilCheck]
    | .different none => [.putNil, .ne]
    | .different (some n) => [.push n, .ne]
    | .equal none => [.putNil, .eq]
    | .equal (some n) => [.push n, .eq]

def run (xs : Values) : List Op → Option Bool
  | .build parts :: .push i :: .aref :: rest =>
    let xs := assemble xs parts []
    if valid i then
      match rest with
      | [.nilCheck] => some (aref xs i).isNone
      | [.putNil, .ne] => some (!decide (aref xs i = none))
      | [.push n, .ne] => some (!decide (aref xs i = some n))
      | [.putNil, .eq] => some (decide (aref xs i = none))
      | [.push n, .eq] => some (decide (aref xs i = some n))
      | _ => none
    else none
  | _ => none

theorem preserves (xs : Values) (p : Source) : run xs (lower p) = denote xs p := by
  rcases p with ⟨parts, i, _ | (_ | n) | (_ | n)⟩ <;> simp [lower, run, denote, assemble_correct, negative_index]

end GenArray
