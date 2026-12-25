import Rails.StringAmbiguity

namespace Rails.CollectionAmbiguity

open Rails.StringAmbiguity

/-- Pointwise membership equivalence is the conjunction of both subset directions. -/
theorem mem_equiv_iff_subset {α : Type} [DecidableEq α] (xs ys : List α) :
    (∀ x, x ∈ xs ↔ x ∈ ys) ↔ (∀ x ∈ xs, x ∈ ys) ∧ (∀ x ∈ ys, x ∈ xs) := by
  constructor
  · intro h
    exact ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩
  · intro h x
    exact ⟨fun hx => h.1 x hx, fun hx => h.2 x hx⟩

#print axioms mem_equiv_iff_subset

/-- A single membership asymmetry refutes universal membership equivalence. -/
theorem mem_not_equiv_of_witness {α : Type} [DecidableEq α] (xs ys : List α) (w : α)
    (h : (w ∈ xs) ≠ (w ∈ ys)) : ¬ (∀ x, x ∈ xs ↔ x ∈ ys) := by
  intro heq
  exact h (propext (heq w))

#print axioms mem_not_equiv_of_witness

/-- Subset membership understood as pointwise implication. -/
theorem mem_subsumes_of_subset {α : Type} [DecidableEq α] (xs ys : List α)
    (h : ∀ x ∈ xs, x ∈ ys) : ∀ x, x ∈ xs → x ∈ ys := by
  intro x hx
  exact h x hx

#print axioms mem_subsumes_of_subset

/-- Conjunction of memberships is membership in the filtered list. -/
theorem mem_and_equiv_filter {α : Type} [DecidableEq α] (xs ys : List α) (x : α) :
    (x ∈ xs ∧ x ∈ ys) ↔ x ∈ xs.filter (fun y => ys.contains y) := by
  rw [List.mem_filter]
  constructor
  · intro h
    exact ⟨h.1, (List.contains_iff_mem).mpr h.2⟩
  · intro h
    exact ⟨h.1, (List.contains_iff_mem).mp h.2⟩

#print axioms mem_and_equiv_filter

/-- Disjunction of memberships is membership in the appended list. -/
theorem mem_or_equiv_append {α : Type} [DecidableEq α] (xs ys : List α) (x : α) :
    (x ∈ xs ∨ x ∈ ys) ↔ x ∈ xs ++ ys := by
  exact List.mem_append.symm

#print axioms mem_or_equiv_append

/-- Membership in the empty list is always false. -/
theorem mem_nil_false {α : Type} [DecidableEq α] (x : α) : ¬ (x ∈ ([] : List α)) := by
  intro h
  exact List.not_mem_nil h

#print axioms mem_nil_false

/-- A confirmed prefix is no longer than the string itself. -/
theorem startsWith_implies_length_ge (s p : String) (h : s.startsWith p = true) :
    p.length ≤ s.length := by
  have hp : p.toList <+: s.toList := (startsWith_toList_iff p s).mp h
  have hlen : p.toList.length ≤ s.toList.length := hp.length_le
  simpa [String.length_toList] using hlen

#print axioms startsWith_implies_length_ge

/-- A confirmed suffix is no longer than the string itself. -/
theorem endsWith_implies_length_ge (s suf : String) (h : s.endsWith suf = true) :
    suf.length ≤ s.length := by
  have hs : suf.toList <:+ s.toList := (endsWith_toList_iff suf s).mp h
  have hlen : suf.toList.length ≤ s.toList.length := hs.length_le
  simpa [String.length_toList] using hlen

#print axioms endsWith_implies_length_ge

/-- A confirmed substring is no longer than the string itself. -/
theorem contains_implies_length_ge (s sub : String) (h : s.contains sub = true) :
    sub.length ≤ s.length := by
  have hsub : sub.toList <:+: s.toList := (contains_toList_iff sub s).mp h
  have hlen : sub.toList.length ≤ s.toList.length := hsub.length_le
  simpa [String.length_toList] using hlen

#print axioms contains_implies_length_ge

/-- A prefix check and a shorter maximum length are mutually contradictory. -/
theorem startsWith_and_len_le_false (p : String) (k : Nat) (hk : k < p.length) :
    ∀ s : String, ¬ (s.startsWith p = true ∧ s.length ≤ k) := by
  intro s h
  have hge : p.length ≤ s.length := startsWith_implies_length_ge s p h.1
  omega

#print axioms startsWith_and_len_le_false

/-- A suffix check and a shorter maximum length are mutually contradictory. -/
theorem endsWith_and_len_le_false (suf : String) (k : Nat) (hk : k < suf.length) :
    ∀ s : String, ¬ (s.endsWith suf = true ∧ s.length ≤ k) := by
  intro s h
  have hge : suf.length ≤ s.length := endsWith_implies_length_ge s suf h.1
  omega

#print axioms endsWith_and_len_le_false

/-- A substring check and a shorter maximum length are mutually contradictory. -/
theorem contains_and_len_le_false (sub : String) (k : Nat) (hk : k < sub.length) :
    ∀ s : String, ¬ (s.contains sub = true ∧ s.length ≤ k) := by
  intro s h
  have hge : sub.length ≤ s.length := contains_implies_length_ge s sub h.1
  omega

#print axioms contains_and_len_le_false

/-- A lower length bound below another lower bound subsumes it. -/
theorem len_ge_subsumes (a b : Nat) (h : a ≤ b) :
    ∀ s : String, b ≤ s.length → a ≤ s.length := by
  intro s hs
  exact Nat.le_trans h hs

#print axioms len_ge_subsumes

/-- An upper length bound below another upper bound subsumes it. -/
theorem len_le_subsumes (a b : Nat) (h : a ≤ b) :
    ∀ s : String, s.length ≤ a → s.length ≤ b := by
  intro s hs
  exact Nat.le_trans hs h

#print axioms len_le_subsumes

/-- A minimum length implied by a prefix check is redundant. -/
theorem and_minLength_equiv_of_startsWith (p : String) (k : Nat) (h : k ≤ p.length) :
    ∀ s : String, (s.startsWith p = true ∧ k ≤ s.length) ↔ s.startsWith p = true := by
  intro s
  constructor
  · intro hs
    exact hs.1
  · intro hs
    exact ⟨hs, Nat.le_trans h (startsWith_implies_length_ge s p hs)⟩

#print axioms and_minLength_equiv_of_startsWith

/-- A minimum length implied by a suffix check is redundant. -/
theorem and_minLength_equiv_of_endsWith (suf : String) (k : Nat) (h : k ≤ suf.length) :
    ∀ s : String, (s.endsWith suf = true ∧ k ≤ s.length) ↔ s.endsWith suf = true := by
  intro s
  constructor
  · intro hs
    exact hs.1
  · intro hs
    exact ⟨hs, Nat.le_trans h (endsWith_implies_length_ge s suf hs)⟩

#print axioms and_minLength_equiv_of_endsWith

/-- A minimum length implied by a substring check is redundant. -/
theorem and_minLength_equiv_of_contains (sub : String) (k : Nat) (h : k ≤ sub.length) :
    ∀ s : String, (s.contains sub = true ∧ k ≤ s.length) ↔ s.contains sub = true := by
  intro s
  constructor
  · intro hs
    exact hs.1
  · intro hs
    exact ⟨hs, Nat.le_trans h (contains_implies_length_ge s sub hs)⟩

#print axioms and_minLength_equiv_of_contains

/-- `2 ≤ s.length` is not equivalent to `1 ≤ s.length` (witness `"a"`). -/
theorem len_ge_2_not_equiv_len_ge_1 :
    ¬ (∀ s : String, 2 ≤ s.length ↔ 1 ≤ s.length) := by
  intro h
  have h1 : 1 ≤ ("a").length := by decide
  have h2 : 2 ≤ ("a").length := (h "a").mpr h1
  exact absurd h2 (by decide)

#print axioms len_ge_2_not_equiv_len_ge_1

/-- `startsWith "ab"` is not equivalent to `2 ≤ s.length` (witness `"cd"`). -/
theorem startsWith_ab_not_equiv_len_ge_2 :
    ¬ (∀ s : String, s.startsWith "ab" = true ↔ 2 ≤ s.length) := by
  intro h
  have hlen : 2 ≤ ("cd").length := by decide
  have hstart : ("cd").startsWith "ab" = true := (h "cd").mpr hlen
  have hfalse : ("cd").startsWith "ab" = false := by
    rw [String.startsWith_string_eq_false_iff]
    decide
  rw [hfalse] at hstart
  exact Bool.false_ne_true hstart

#print axioms startsWith_ab_not_equiv_len_ge_2

/-- An inverted length interval admits no string length. -/
theorem lengthBetween_empty_false (lo hi : Nat) (h : hi < lo) (s : String) :
    ¬ (lo ≤ s.length ∧ s.length ≤ hi) := by
  intro hs
  omega

#print axioms lengthBetween_empty_false

/-- An exact constant binding preserves string length. -/
theorem eqConst_implies_length_eq (c s : String) (h : s = c) : s.length = c.length := by
  rw [h]

#print axioms eqConst_implies_length_eq

/-- A minimum length satisfied by the constant makes the check redundant to the binding. -/
theorem eqConst_and_minLength_equiv (c : String) (k : Nat) (h : k ≤ c.length) (s : String) :
    (s = c ∧ k ≤ s.length) ↔ s = c := by
  constructor
  · intro hs
    exact hs.1
  · intro hs
    rw [hs]
    exact ⟨rfl, h⟩

#print axioms eqConst_and_minLength_equiv

/-- A maximum length below the constant's length refutes the binding together with the bound. -/
theorem eqConst_and_maxLength_false (c : String) (k : Nat) (h : k < c.length) (s : String) :
    ¬ (s = c ∧ s.length ≤ k) := by
  intro hs
  have hlen : s.length = c.length := eqConst_implies_length_eq c s hs.1
  omega

#print axioms eqConst_and_maxLength_false

end Rails.CollectionAmbiguity
