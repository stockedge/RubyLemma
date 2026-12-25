import Rails.TestSubsumption

open Rails.TestSubsumption
open Rails.TestSubsumption.CrossFile

def feeA : List (Row Int Int) := [(1, fun v => v = 1)]
def feeB : List (Row Int Int) := [(1, fun v => v = 8)]

example : Satisfiable (joint [feeA]) ∧ Satisfiable (joint [feeB]) := by
  constructor
  · exact ⟨fun _ => 1, by simp [joint, feeA]⟩
  · exact ⟨fun _ => 8, by simp [joint, feeB]⟩

example : ¬ Satisfiable (joint [feeA, feeB]) := by
  rw [satisfiable_iff_pointwise]
  intro possible
  obtain ⟨v, hv⟩ := possible 1
  simp [feeA, feeB] at hv
  omega

example : Satisfiable (joint [feeA, [(2, fun v => v = 8)]]) := by
  refine ⟨fun x => if x = 1 then 1 else 8, ?_⟩
  intro x p h
  simp [feeA] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

example : ¬ Satisfiable (joint [[(5, fun v : Int => v < 4)], [(5, fun v => v ≥ 4)]]) := by
  rw [satisfiable_iff_pointwise]
  intro possible
  obtain ⟨v, hv⟩ := possible 5
  simp at hv
  omega
