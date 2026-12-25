namespace Rails.CollectionRules

def sameCounts (expected observed : List Int) : Bool :=
  expected.length == observed.length &&
    expected.all (fun x => expected.count x == observed.count x) &&
    observed.all (fun y => expected.count y == observed.count y)

theorem ordered_eq_implies_same_counts (xs : List Int) :
    sameCounts xs xs = true := by
  simp [sameCounts]

theorem permutation_keeps_counts_without_order :
    sameCounts [1, 2] [2, 1] = true ∧ ([1, 2] == [2, 1]) = false := by
  decide

theorem extra_member_breaks_counts :
    sameCounts [1, 2] [1, 2, 3] = false := by
  decide

end Rails.CollectionRules
