import ML50.ExtendedIR

namespace ML50.ExtendedIR.XPlusPlus

structure Invoice where
  cents : Int
  posted : Bool
  deriving DecidableEq, Repr

abbrev Store := Option Invoice

inductive Action where
  | missing | already | rejected | committed | aborted
  deriving DecidableEq, Repr

structure Trace where
  action : Action
  staged : Store
  persisted : Store
  deriving DecidableEq, Repr

def update (old : Store) (fee : Int) (abort : Bool) : Trace :=
  match old with
  | none => ⟨.missing,none,none⟩
  | some row =>
    if row.posted then ⟨.already,old,old⟩
    else if row.cents + fee < 0 then ⟨.rejected,old,old⟩
    else
      let pending := some (Invoice.mk (row.cents + fee) true)
      if abort then ⟨.aborted,pending,old⟩ else ⟨.committed,pending,pending⟩

theorem rollback (old : Store) (fee : Int) :
    (update old fee true).persisted = old := by
  cases old <;> simp [update]
  repeat' split
  all_goals rfl

theorem atomic (old : Store) (fee : Int) (abort : Bool)
    (h : (update old fee abort).action ≠ .committed) :
    (update old fee abort).persisted = old := by
  cases old <;> simp [update] at *
  repeat' split
  all_goals simp_all

theorem postedOnce (old : Store) (fee fee' : Int)
    (h : (update old fee false).action = .committed) :
    let saved := (update old fee false).persisted
    (update saved fee' false).action = .already ∧
      (update saved fee' false).persisted = saved := by
  cases old with
  | none => contradiction
  | some row =>
    by_cases a : row.posted = true
    · simp [update,a] at h
    by_cases b : row.cents + fee < 0
    · simp [update,a,b] at h
    simp [update,a,b]

theorem missingIsNotZero :
    (update none 0 false).action ≠ (update (some ⟨0,false⟩) 0 false).action := by decide

theorem visibleBeforeAbort (n f : Int) (h : 0 ≤ n + f) :
    update (some ⟨n,false⟩) f true =
      ⟨.aborted,some ⟨n+f,true⟩,some ⟨n,false⟩⟩ := by
  simp [update,show ¬ n+f < 0 by omega]

end ML50.ExtendedIR.XPlusPlus
