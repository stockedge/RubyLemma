namespace Rails.StringAmbiguity

inductive StringPred where
  | startsWith («prefix» : String)
  | endsWith (suffix : String)
  | contains (substr : String)
  | notStartsWith («prefix» : String)
  | notEndsWith (suffix : String)
  | excludes (substr : String)
  | and (left right : StringPred)
  | eqConst (value : String)
  deriving DecidableEq, BEq, Repr

def evalStringPred : StringPred → String → Bool
  | .startsWith p, s => s.startsWith p
  | .endsWith suf, s => s.endsWith suf
  | .contains sub, s => s.contains sub
  | .notStartsWith p, s => !(s.startsWith p)
  | .notEndsWith suf, s => !(s.endsWith suf)
  | .excludes sub, s => !(s.contains sub)
  | .and a b, s => evalStringPred a s && evalStringPred b s
  | .eqConst c, s => s == c

/-- Conversion of `String.endsWith` to the corresponding `List.IsSuffix` condition. -/
theorem endsWith_toList_iff (pat s : String) :
    s.endsWith pat = true ↔ pat.toList <:+ s.toList := by
  rw [String.endsWith_eq_endsWith_toSlice]
  rw [String.Slice.endsWith_string_iff]
  rw [String.copy_toSlice]

/-- Conversion of a false `String.endsWith` to the negation of the suffix condition. -/
theorem endsWith_eq_false_iff (pat s : String) :
    s.endsWith pat = false ↔ ¬ pat.toList <:+ s.toList := by
  rw [String.endsWith_eq_endsWith_toSlice]
  rw [String.Slice.endsWith_string_eq_false_iff]
  rw [String.copy_toSlice]

/-- Conversion of `String.startsWith` to the corresponding `List.IsPrefix` condition. -/
theorem startsWith_toList_iff (pat s : String) :
    s.startsWith pat = true ↔ pat.toList <+: s.toList := by
  exact String.startsWith_string_iff

/-- Conversion of `String.contains` to the corresponding `List.IsInfix` condition. -/
theorem contains_toList_iff (sub s : String) :
    s.contains sub = true ↔ sub.toList <:+: s.toList := by
  exact String.contains_string_iff

/-- A prefix of a confirmed prefix is itself a prefix. -/
theorem startsWith_subsumes_prefix (p1 p2 : String) (hpref : p1.startsWith p2 = true)
    (s : String) (h : s.startsWith p1 = true) : s.startsWith p2 = true := by
  have hp1 : p1.toList <+: s.toList := (startsWith_toList_iff p1 s).mp h
  have hp2 : p2.toList <+: p1.toList := (startsWith_toList_iff p2 p1).mp hpref
  exact (startsWith_toList_iff p2 s).mpr (hp2.trans hp1)

/-- Conjoining a weaker prefix check to a stronger one does not change the result. -/
theorem and_startsWith_equiv_of_prefix (p1 p2 : String) (hpref : p1.startsWith p2 = true)
    (s : String) :
    evalStringPred (.and (.startsWith p1) (.startsWith p2)) s =
      evalStringPred (.startsWith p1) s := by
  by_cases h1 : s.startsWith p1 = true
  · have h2 : s.startsWith p2 = true := startsWith_subsumes_prefix p1 p2 hpref s h1
    simp [evalStringPred, h1, h2]
  · have h0 : s.startsWith p1 = false := by
      cases hp : s.startsWith p1 <;> simp_all
    simp [evalStringPred, h0]

/-- A suffix of a confirmed suffix is itself a suffix. -/
theorem endsWith_subsumes_suffix (suf1 suf2 : String) (hsuf : suf1.endsWith suf2 = true)
    (s : String) (h : s.endsWith suf1 = true) : s.endsWith suf2 = true := by
  have hs1 : suf1.toList <:+ s.toList := (endsWith_toList_iff suf1 s).mp h
  have hs2 : suf2.toList <:+ suf1.toList := (endsWith_toList_iff suf2 suf1).mp hsuf
  exact (endsWith_toList_iff suf2 s).mpr (hs2.trans hs1)

/-- Conjoining a weaker suffix check to a stronger one does not change the result. -/
theorem and_endsWith_equiv_of_suffix (suf1 suf2 : String) (hsuf : suf1.endsWith suf2 = true)
    (s : String) :
    evalStringPred (.and (.endsWith suf1) (.endsWith suf2)) s =
      evalStringPred (.endsWith suf1) s := by
  by_cases h1 : s.endsWith suf1 = true
  · have h2 : s.endsWith suf2 = true := endsWith_subsumes_suffix suf1 suf2 hsuf s h1
    simp [evalStringPred, h1, h2]
  · have h0 : s.endsWith suf1 = false := by
      cases hs : s.endsWith suf1 <;> simp_all
    simp [evalStringPred, h0]

/-- Every string starts with the prefix it contains at position 0. -/
theorem startsWith_implies_contains (p s : String) (h : s.startsWith p = true) :
    s.contains p = true := by
  have hp : p.toList <+: s.toList := (startsWith_toList_iff p s).mp h
  exact (contains_toList_iff p s).mpr hp.isInfix

/-- Every string ends with the suffix it contains at the final position. -/
theorem endsWith_implies_contains (suf s : String) (h : s.endsWith suf = true) :
    s.contains suf = true := by
  have hs : suf.toList <:+ s.toList := (endsWith_toList_iff suf s).mp h
  exact (contains_toList_iff suf s).mpr hs.isInfix

/-- A single distinguishing witness refutes universal equivalence of two predicates. -/
theorem distinguishing_witness_refutes_equiv (p1 p2 : StringPred) (w : String)
    (hne : evalStringPred p1 w ≠ evalStringPred p2 w) :
    ¬ (∀ s : String, evalStringPred p1 s = evalStringPred p2 s) := by
  intro heq
  exact hne (heq w)

/-- Conjunction of string predicates is commutative pointwise. -/
theorem and_comm_equiv (a b : StringPred) (s : String) :
    evalStringPred (.and a b) s = evalStringPred (.and b a) s := by
  simp only [evalStringPred]
  cases evalStringPred a s <;> cases evalStringPred b s <;> rfl

/-- Conjunction of a string predicate with itself is idempotent pointwise. -/
theorem and_self_equiv (a : StringPred) (s : String) :
    evalStringPred (.and a a) s = evalStringPred a s := by
  simp only [evalStringPred]
  cases evalStringPred a s <;> rfl

/-- A predicate and its negation cannot both hold at the same string. -/
theorem startsWith_and_notStartsWith_false (p s : String) :
    evalStringPred (.and (.startsWith p) (.notStartsWith p)) s = false := by
  simp only [evalStringPred]
  cases s.startsWith p <;> rfl

/-- `startsWith "a"` is not equivalent to `contains "a"` (witness `"ba"`). -/
theorem startsWith_a_not_equiv_contains_a :
    ¬ (∀ s : String,
      evalStringPred (.startsWith "a") s = evalStringPred (.contains "a") s) := by
  apply distinguishing_witness_refutes_equiv (.startsWith "a") (.contains "a") "ba"
  have hstart : "ba".startsWith "a" = false := by
    rw [String.startsWith_string_eq_false_iff]
    decide
  have hcont : "ba".contains "a" = true := by
    rw [String.contains_string_iff]
    decide
  simp [evalStringPred, hstart, hcont]

/-- `startsWith "ab"` is not equivalent to `startsWith "a"` (witness `"a"`). -/
theorem startsWith_ab_not_equiv_startsWith_a :
    ¬ (∀ s : String,
      evalStringPred (.startsWith "ab") s = evalStringPred (.startsWith "a") s) := by
  apply distinguishing_witness_refutes_equiv (.startsWith "ab") (.startsWith "a") "a"
  have hstart1 : "a".startsWith "ab" = false := by
    rw [String.startsWith_string_eq_false_iff]
    decide
  have hstart2 : "a".startsWith "a" = true := by
    rw [String.startsWith_string_iff]
    decide
  simp [evalStringPred, hstart1, hstart2]

/-- `endsWith "a"` is not equivalent to `contains "a"` (witness `"ab"`). -/
theorem endsWith_a_not_equiv_contains_a :
    ¬ (∀ s : String,
      evalStringPred (.endsWith "a") s = evalStringPred (.contains "a") s) := by
  apply distinguishing_witness_refutes_equiv (.endsWith "a") (.contains "a") "ab"
  have hend : "ab".endsWith "a" = false := by
    rw [endsWith_eq_false_iff]
    decide
  have hcont : "ab".contains "a" = true := by
    rw [String.contains_string_iff]
    decide
  simp [evalStringPred, hend, hcont]

/-- Disjunction of propositions is commutative. -/
theorem or_comm_equiv (P Q : Prop) : (P ∨ Q) ↔ (Q ∨ P) := by
  constructor
  · intro h
    cases h with
    | inl hp => exact Or.inr hp
    | inr hq => exact Or.inl hq
  · intro h
    cases h with
    | inl hq => exact Or.inr hq
    | inr hp => exact Or.inl hp

#print axioms or_comm_equiv

/-- Disjunction of a proposition with itself is idempotent. -/
theorem or_self_equiv (P : Prop) : (P ∨ P) ↔ P := by
  constructor
  · intro h
    cases h with
    | inl hp => exact hp
    | inr hp => exact hp
  · intro h
    exact Or.inl h

#print axioms or_self_equiv

/-- A prefix subsumes its extension in a disjunction of prefix checks. -/
theorem or_startsWith_equiv_of_prefix (p1 p2 : String)
    (hpref : p2.startsWith p1 = true) (s : String) :
    (s.startsWith p1 = true ∨ s.startsWith p2 = true) ↔ s.startsWith p1 = true := by
  constructor
  · intro h
    cases h with
    | inl h1 => exact h1
    | inr h2 => exact startsWith_subsumes_prefix p2 p1 hpref s h2
  · intro h1
    exact Or.inl h1

#print axioms or_startsWith_equiv_of_prefix

/-- A suffix subsumes its extension in a disjunction of suffix checks. -/
theorem or_endsWith_equiv_of_suffix (suf1 suf2 : String)
    (hsuf : suf2.endsWith suf1 = true) (s : String) :
    (s.endsWith suf1 = true ∨ s.endsWith suf2 = true) ↔ s.endsWith suf1 = true := by
  constructor
  · intro h
    cases h with
    | inl h1 => exact h1
    | inr h2 => exact endsWith_subsumes_suffix suf2 suf1 hsuf s h2
  · intro h1
    exact Or.inl h1

#print axioms or_endsWith_equiv_of_suffix

/-- Prefix containment subsumes the leading prefix check in a disjunction. -/
theorem or_startsWith_contains_equiv (p s : String) :
    (s.startsWith p = true ∨ s.contains p = true) ↔ s.contains p = true := by
  constructor
  · intro h
    cases h with
    | inl h1 => exact startsWith_implies_contains p s h1
    | inr h2 => exact h2
  · intro h
    exact Or.inr h

#print axioms or_startsWith_contains_equiv

/-- Suffix containment subsumes the trailing suffix check in a disjunction. -/
theorem or_endsWith_contains_equiv (suf s : String) :
    (s.endsWith suf = true ∨ s.contains suf = true) ↔ s.contains suf = true := by
  constructor
  · intro h
    cases h with
    | inl h1 => exact endsWith_implies_contains suf s h1
    | inr h2 => exact h2
  · intro h
    exact Or.inr h

#print axioms or_endsWith_contains_equiv

/-- Double negation is equivalent to the original proposition. -/
theorem not_not_equiv (P : Prop) : ¬ ¬ P ↔ P := by
  constructor
  · intro h
    exact Classical.byContradiction (fun hn => h hn)
  · intro h hn
    exact hn h

#print axioms not_not_equiv

/-- De Morgan equivalence for conjunction. -/
theorem de_morgan_and_equiv (P Q : Prop) : ¬ (P ∧ Q) ↔ ¬ P ∨ ¬ Q := by
  constructor
  · intro h
    by_cases hp : P
    · right
      intro hq
      exact h ⟨hp, hq⟩
    · exact Or.inl hp
  · intro h hpq
    cases h with
    | inl hp => exact hp hpq.1
    | inr hq => exact hq hpq.2

#print axioms de_morgan_and_equiv

/-- De Morgan equivalence for disjunction. -/
theorem de_morgan_or_equiv (P Q : Prop) : ¬ (P ∨ Q) ↔ ¬ P ∧ ¬ Q := by
  constructor
  · intro h
    constructor
    · intro hp
      exact h (Or.inl hp)
    · intro hq
      exact h (Or.inr hq)
  · intro h hor
    cases hor with
    | inl hp => exact h.1 hp
    | inr hq => exact h.2 hq

#print axioms de_morgan_or_equiv

/-- Absorption: `P ∧ (P ∨ Q)` is equivalent to `P`. -/
theorem and_absorption_or (P Q : Prop) : (P ∧ (P ∨ Q)) ↔ P := by
  constructor
  · intro h
    exact h.1
  · intro hp
    exact ⟨hp, Or.inl hp⟩

#print axioms and_absorption_or

/-- Absorption: `P ∨ (P ∧ Q)` is equivalent to `P`. -/
theorem or_absorption_and (P Q : Prop) : (P ∨ (P ∧ Q)) ↔ P := by
  constructor
  · intro h
    cases h with
    | inl hp => exact hp
    | inr hpand => exact hpand.1
  · intro hp
    exact Or.inl hp

#print axioms or_absorption_and

/-- An exact constant binding implies the self-prefix check. -/
theorem eqConst_implies_startsWith_self (c s : String) (h : s = c) : s.startsWith c = true := by
  rw [h]
  exact (startsWith_toList_iff c c).mpr (List.prefix_refl c.toList)

#print axioms eqConst_implies_startsWith_self

/-- An exact constant binding implies the self-suffix check. -/
theorem eqConst_implies_endsWith_self (c s : String) (h : s = c) : s.endsWith c = true := by
  rw [h]
  exact (endsWith_toList_iff c c).mpr (List.suffix_refl c.toList)

#print axioms eqConst_implies_endsWith_self

/-- A confirmed prefix of the constant makes a redundant prefix check equivalent to the binding. -/
theorem eqConst_and_startsWith_equiv_of_prefix (c p : String)
    (hpref : c.startsWith p = true) (s : String) :
    (s = c ∧ s.startsWith p = true) ↔ s = c := by
  constructor
  · intro h
    exact h.1
  · intro h
    rw [h]
    exact ⟨rfl, hpref⟩

#print axioms eqConst_and_startsWith_equiv_of_prefix

/-- A mismatched prefix refutes binding to the constant together with that prefix. -/
theorem eqConst_and_startsWith_false_of_mismatch (c p : String)
    (hmiss : c.startsWith p = false) (s : String) :
    ¬ (s = c ∧ s.startsWith p = true) := by
  intro h
  have hs : c.startsWith p = true := h.1 ▸ h.2
  rw [hmiss] at hs
  exact Bool.false_ne_true hs

#print axioms eqConst_and_startsWith_false_of_mismatch

/-- A confirmed suffix of the constant makes a redundant suffix check equivalent to the binding. -/
theorem eqConst_and_endsWith_equiv_of_suffix (c suf : String)
    (hsuf : c.endsWith suf = true) (s : String) :
    (s = c ∧ s.endsWith suf = true) ↔ s = c := by
  constructor
  · intro h
    exact h.1
  · intro h
    rw [h]
    exact ⟨rfl, hsuf⟩

#print axioms eqConst_and_endsWith_equiv_of_suffix

/-- A mismatched suffix refutes binding to the constant together with that suffix. -/
theorem eqConst_and_endsWith_false_of_mismatch (c suf : String)
    (hmiss : c.endsWith suf = false) (s : String) :
    ¬ (s = c ∧ s.endsWith suf = true) := by
  intro h
  have hs : c.endsWith suf = true := h.1 ▸ h.2
  rw [hmiss] at hs
  exact Bool.false_ne_true hs

#print axioms eqConst_and_endsWith_false_of_mismatch

end Rails.StringAmbiguity
