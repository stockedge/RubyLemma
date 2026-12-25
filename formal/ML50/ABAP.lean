import ML50.ExtendedIR

namespace ML50.ExtendedIR.ABAP

/-- Three packed bytes, five decimal digits, two fractional places. -/
def fits (cents : Int) : Prop := -99999 ≤ cents ∧ cents ≤ 99999
instance (cents : Int) : Decidable (fits cents) := by unfold fits; infer_instance

abbrev Table := Nat → Option Int

def insert (t : Table) (id : Nat) (amount : Int) : Table × Nat :=
  match t id with
  | some _ => (t, 4)
  | none => (fun k => if k = id then some amount else t k, 0)

def readRow (t : Table) (id : Nat) : Int × Nat :=
  match t id with
  | none => (0, 4)
  | some a => (a, 0)

theorem duplicate (t : Table) (id : Nat) (a b : Int) (h : t id = some a) :
    insert t id b = (t,4) := by simp [insert,h]

theorem readAfter (t : Table) (id : Nat) (a : Int) (h : t id = none) :
    readRow (insert t id a).1 id = (a,0) := by simp [insert,readRow,h]

theorem unrelated (t : Table) (id k : Nat) (a : Int) (h : k ≠ id) :
    (insert t id a).1 k = t k := by
  unfold insert
  split <;> simp [h]

inductive Decision where
  | missing | initial | credit | waived | charged (cents : Int) | overflow
  deriving DecidableEq, Repr

def fee (amount : Int) (rc : Nat) : Decision :=
  if rc ≠ 0 then .missing
  else if amount = 0 then .initial
  else if amount < 0 then .credit
  else if amount < 10000 then .waived
  else if fits (amount + 125) then .charged (amount + 125)
  else .overflow

theorem charged_iff (amount n : Int) (rc : Nat) :
    fee amount rc = .charged n ↔
    rc = 0 ∧ 10000 ≤ amount ∧ amount ≤ 99874 ∧ n = amount + 125 := by
  unfold fee
  unfold fits
  repeat' split
  all_goals simp <;> omega

structure Result where
  inserted : Nat
  found : Nat
  decision : Decision
  deriving DecidableEq, Repr

def run (key query : Nat) (a b : Int) : Option Result :=
  if fits a ∧ fits b then
    let original : Table := fun i => if i = 1 then some a else none
    let (t, rc) := insert original key b
    let (amount, found) := readRow t query
    some ⟨rc, found, fee amount found⟩
  else none

theorem initialNotMissing :
    run 1 1 0 10000 = some ⟨4,0,.initial⟩ ∧
    run 1 2 0 10000 = some ⟨4,4,.missing⟩ := by decide

theorem rejectOversize (k q : Nat) (a b : Int) (h : ¬ fits b) :
    run k q a b = none := by simp [run,h]

end ML50.ExtendedIR.ABAP
