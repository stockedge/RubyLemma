/-
  Work 3 (#198 W-RF01.3 / #200 W-RF03.3):
  Lean 4 Formal Verification of Test Expectation Subsumption.

  Explicit Assurance Label:
    "formalized_expectation_subsumption_only"
  This module proves satisfiability (`∃ f, S f`), precondition applicability
  (`Pre x`), and universal subsumption (`∀ f, S f → T_i f`) over formalized
  expectation predicates `T_i`. It does NOT by itself prove RSpec-to-IR
  extraction faithfulness, full implementation conformance, or business-norm approval.

  Zero `sorry`, zero unapproved axioms.
-/

namespace Rails.TestSubsumption

/-! ## Generic Subsumption Framework -/

structure FormalSpec (In Out : Type) where
  pre : In → Prop
  rel : (In → Out) → Prop

def Satisfiable {In Out : Type} (S : FormalSpec In Out) : Prop :=
  ∃ f : In → Out, S.rel f

def Applicable {In Out : Type} (S : FormalSpec In Out) (x : In) : Prop :=
  S.pre x

def Subsumes {In Out : Type} (S : FormalSpec In Out) (T : (In → Out) → Prop) : Prop :=
  ∀ f : In → Out, S.rel f → T f

def ValidSubsumptionCertificate {In Out : Type}
    (S : FormalSpec In Out) (inputs : List In) (T : (In → Out) → Prop) : Prop :=
  Satisfiable S ∧ (∀ x ∈ inputs, Applicable S x) ∧ Subsumes S T

/-! ## Work 1 Neutral Integer Amount Approval Expectations -/

def T_exp1 (f : Int → Bool) : Prop := f 0 = true
def T_exp2 (f : Int → Bool) : Prop := f 50000 = true
def T_exp3 (f : Int → Bool) : Prop := f 100000 = true
def T_exp4 (f : Int → Bool) : Prop := f 100001 = false
def T_exp5 (f : Int → Bool) : Prop := f (-1) ≠ true

def T_all (f : Int → Bool) : Prop :=
  T_exp1 f ∧ T_exp2 f ∧ T_exp3 f ∧ T_exp4 f ∧ T_exp5 f

def trainingInputs : List Int := [0, 50000, 100000, 100001, -1]

/-! ## Candidate A: Closed Integer Interval [0, 100_000] -/

def closedIntervalImpl (x : Int) : Bool :=
  decide (0 ≤ x ∧ x ≤ 100000)

def specClosedInterval : FormalSpec Int Bool :=
  { pre := fun _ => True
    rel := fun f => ∀ x : Int, f x = closedIntervalImpl x }

theorem closedInterval_satisfiable : Satisfiable specClosedInterval :=
  ⟨closedIntervalImpl, fun _ => rfl⟩

theorem closedInterval_applicable :
    ∀ x ∈ trainingInputs, Applicable specClosedInterval x := by
  intro _ _
  trivial

theorem closedInterval_subsumes_exp1 : Subsumes specClosedInterval T_exp1 := by
  intro f hf; unfold T_exp1; rw [hf 0]; decide

theorem closedInterval_subsumes_exp2 : Subsumes specClosedInterval T_exp2 := by
  intro f hf; unfold T_exp2; rw [hf 50000]; decide

theorem closedInterval_subsumes_exp3 : Subsumes specClosedInterval T_exp3 := by
  intro f hf; unfold T_exp3; rw [hf 100000]; decide

theorem closedInterval_subsumes_exp4 : Subsumes specClosedInterval T_exp4 := by
  intro f hf; unfold T_exp4; rw [hf 100001]; decide

theorem closedInterval_subsumes_exp5 : Subsumes specClosedInterval T_exp5 := by
  intro f hf; unfold T_exp5; rw [hf (-1)]; decide

theorem closedInterval_subsumes_all : Subsumes specClosedInterval T_all := by
  intro f hf
  exact ⟨closedInterval_subsumes_exp1 f hf,
         closedInterval_subsumes_exp2 f hf,
         closedInterval_subsumes_exp3 f hf,
         closedInterval_subsumes_exp4 f hf,
         closedInterval_subsumes_exp5 f hf⟩

theorem closedInterval_certificate :
    ValidSubsumptionCertificate specClosedInterval trainingInputs T_all :=
  ⟨closedInterval_satisfiable, closedInterval_applicable, closedInterval_subsumes_all⟩

/-! ## Candidate B: Step-1000 Granularity Interval [0, 100_000] ∧ x % 1000 = 0 -/

def step1000Impl (x : Int) : Bool :=
  decide (0 ≤ x ∧ x ≤ 100000 ∧ x % 1000 = 0)

def specStep1000 : FormalSpec Int Bool :=
  { pre := fun _ => True
    rel := fun f => ∀ x : Int, f x = step1000Impl x }

theorem step1000_certificate :
    ValidSubsumptionCertificate specStep1000 trainingInputs T_all := by
  refine ⟨⟨step1000Impl, fun _ => rfl⟩, fun _ _ => trivial, ?_⟩
  intro f hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold T_exp1; rw [hf 0]; decide
  · unfold T_exp2; rw [hf 50000]; decide
  · unfold T_exp3; rw [hf 100000]; decide
  · unfold T_exp4; rw [hf 100001]; decide
  · unfold T_exp5; rw [hf (-1)]; decide

/-- Both Candidate A and Candidate B subsume all training expectations, yet are non-equivalent at x = 1. -/
theorem candidate_A_and_B_distinct_at_1 :
    closedIntervalImpl 1 ≠ step1000Impl 1 := by
  decide

/-! ## Negative Examples: Guarantees MUST Fail on Invalid Specs / Mutated Expectations -/

-- Negative 1: Contradictory spec is NOT satisfiable (rejects ex falso quodlibet)
def specContradictory : FormalSpec Int Bool :=
  { pre := fun _ => True
    rel := fun f => f 0 = true ∧ f 0 = false }

theorem neg_contradictory_not_satisfiable : ¬ Satisfiable specContradictory := by
  rintro ⟨f, h1, h2⟩
  rw [h1] at h2
  cases h2

-- Negative 2: Empty precondition fails applicability (cannot hide tests outside precondition)
def specEmptyPre : FormalSpec Int Bool :=
  { pre := fun _ => False
    rel := fun f => ∀ x : Int, f x = closedIntervalImpl x }

theorem neg_empty_pre_not_applicable :
    ¬ (∀ x ∈ trainingInputs, Applicable specEmptyPre x) := by
  intro h
  exact h 0 (by simp [trainingInputs])

-- Negative 3: Always-True spec (`S f := True`) fails subsumption (counterexample f := const false)
def specAlwaysTrue : FormalSpec Int Bool :=
  { pre := fun _ => True
    rel := fun _ => True }

theorem neg_always_true_does_not_subsume : ¬ Subsumes specAlwaysTrue T_all := by
  intro h
  have hfalse := h (fun _ => false) trivial
  have h1 : (false : Bool) = true := hfalse.1
  cases h1

-- Negative 4: Off-by-one boundary (≤ 99999 instead of ≤ 100000) fails subsumption at x = 100000
def offByOneImpl (x : Int) : Bool :=
  decide (0 ≤ x ∧ x ≤ 99999)

def specOffByOne : FormalSpec Int Bool :=
  { pre := fun _ => True
    rel := fun f => ∀ x : Int, f x = offByOneImpl x }

theorem neg_off_by_one_does_not_subsume : ¬ Subsumes specOffByOne T_all := by
  intro h
  have hce := h offByOneImpl (fun _ => rfl)
  have h3 : offByOneImpl 100000 = true := hce.2.2.1
  have hne : offByOneImpl 100000 = false := by decide
  rw [hne] at h3
  cases h3

-- Negative 5: Mutated expectation (50000 -> false) is NOT subsumed by specClosedInterval
def T_mutated (f : Int → Bool) : Prop := f 50000 = false

theorem neg_mutated_expectation_not_subsumed : ¬ Subsumes specClosedInterval T_mutated := by
  intro h
  have hce : closedIntervalImpl 50000 = false := h closedIntervalImpl (fun _ => rfl)
  have ht : closedIntervalImpl 50000 = true := by decide
  rw [ht] at hce
  cases hce

def amountInterval (lo hi step x : Int) : Bool :=
  decide (lo ≤ x ∧ x ≤ hi ∧ x % step = 0)

theorem amountInterval_disagreement_iff (lo hi step x : Int) :
    amountInterval lo hi 1 x ≠ amountInterval lo hi step x ↔
      lo ≤ x ∧ x ≤ hi ∧ x % step ≠ 0 := by
  by_cases h : lo ≤ x ∧ x ≤ hi
  · simp [amountInterval, h.1, h.2]
  · by_cases l : lo ≤ x
    · have r : ¬ x ≤ hi := fun r => h ⟨l, r⟩
      simp [amountInterval, r]
    · simp [amountInterval, l]

namespace DecisionTree

inductive Tree (X : Type) where
  | leaf (value : Bool)
  | branch (test : X → Bool) (yes no : Tree X)

variable {X : Type}

def eval : Tree X → X → Bool
  | .leaf value, _ => value
  | .branch test yes no, x => if test x then eval yes x else eval no x

def preserves (repr : X → X) : Tree X → Prop
  | .leaf _ => True
  | .branch test yes no =>
      (∀ x, test (repr x) = test x) ∧ preserves repr yes ∧ preserves repr no

theorem eval_repr (repr : X → X) (tree : Tree X) (h : preserves repr tree) (x : X) :
    eval tree (repr x) = eval tree x := by
  induction tree with
  | leaf => rfl
  | branch test yes no ihYes ihNo =>
    obtain ⟨ht, hy, hn⟩ := h
    simp only [eval, ht x, ihYes hy, ihNo hn]

theorem disagreement_iff (a b : Tree X) (points : List X) (repr : X → X)
    (cover : ∀ x, repr x ∈ points) (ha : preserves repr a) (hb : preserves repr b) :
    (∃ x, eval a x ≠ eval b x) ↔ ∃ x ∈ points, eval a x ≠ eval b x := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨repr x, cover x, by rwa [eval_repr repr a ha, eval_repr repr b hb]⟩
  · rintro ⟨x, _, hx⟩
    exact ⟨x, hx⟩

theorem label_test_repr (labels : List String) (other x label : String)
    (fresh : other ∉ labels) (used : label ∈ labels) :
    ((if x ∈ labels then x else other) == label) = (x == label) := by
  by_cases h : x ∈ labels
  · simp [h]
  · have ho : other ≠ label := fun e => fresh (e ▸ used)
    have hx : x ≠ label := fun e => h (e ▸ used)
    simp [h, beq_eq_false_iff_ne.mpr ho, beq_eq_false_iff_ne.mpr hx]

namespace DifferenceConstraints

theorem false_branch (left right offset : Int) :
    ¬ left ≤ right + offset ↔ right ≤ left + (-offset - 1) := by omega

theorem normalize_origin (left right offset origin : Int) :
    left - origin ≤ (right - origin) + offset ↔ left ≤ right + offset := by omega

variable {Key : Type}

inductive Path (edge : Key → Key → Int → Prop) : Key → Key → Int → Prop where
  | empty (u : Key) : Path edge u u 0
  | step {u v w : Key} {d cost : Int} :
      Path edge u v d → edge v w cost → Path edge u w (d + cost)

theorem path_bound {edge : Key → Key → Int → Prop} {u v : Key} {d : Int}
    (path : Path edge u v d) (x : Key → Int)
    (feasible : ∀ i j k, edge i j k → x j ≤ x i + k) :
    x v ≤ x u + d := by
  induction path with
  | empty => simp
  | step _ arc ih =>
    have bound := feasible _ _ _ arc
    omega

theorem negative_cycle_infeasible {edge : Key → Key → Int → Prop} {u : Key} {d : Int}
    (path : Path edge u u d) (negative : d < 0) :
    ¬ ∃ x : Key → Int, ∀ i j k, edge i j k → x j ≤ x i + k := by
  rintro ⟨x, feasible⟩
  have bound := path_bound path x feasible
  omega

end DifferenceConstraints
end DecisionTree

namespace IntegerBounds

def fits (lo hi : Option Int) (x : Int) : Prop :=
  (∀ l, lo = some l → l ≤ x) ∧ (∀ h, hi = some h → x ≤ h)

def witnesses (lo hi : Option Int) : Int × Int :=
  match lo, hi with
  | some l, some h => (l, h)
  | none, some h => (h - 1, h)
  | some l, none => (l, l + 1)
  | none, none => (0, 1)

theorem strict_integer_bounds (x k : Int) :
    (x < k ↔ x ≤ k - 1) ∧ (x > k ↔ k + 1 ≤ x) := by omega

theorem witnesses_fit (lo hi : Option Int) (exists_value : ∃ x, fits lo hi x) :
    fits lo hi (witnesses lo hi).1 ∧ fits lo hi (witnesses lo hi).2 := by
  obtain ⟨x, hx⟩ := exists_value
  cases lo <;> cases hi <;> simp [fits, witnesses] at * <;> omega

theorem unique_iff_witnesses_agree (lo hi : Option Int) :
    (∃ x, fits lo hi x ∧ ∀ y, fits lo hi y → y = x) ↔
      (witnesses lo hi).1 = (witnesses lo hi).2 := by
  constructor
  · rintro ⟨x, hx, only⟩
    obtain ⟨a, b⟩ := witnesses_fit lo hi ⟨x, hx⟩
    exact (only _ a).trans (only _ b).symm
  · intro equal
    refine ⟨(witnesses lo hi).1, ?_, ?_⟩
    · cases lo <;> cases hi <;> simp [fits, witnesses] at * <;> omega
    · intro y hy
      cases lo <;> cases hi <;> simp [fits, witnesses] at * <;> omega

def permitted (lo hi : Option Int) (excluded : List Int) (x : Int) : Prop :=
  fits lo hi x ∧ x ∉ excluded

theorem skip_excluded_lower (lo : Int) (hi : Option Int) (excluded : List Int)
    (blocked : lo ∈ excluded) (x : Int) :
    permitted (some lo) hi excluded x ↔ permitted (some (lo + 1)) hi excluded x := by
  have ne : x ∉ excluded → x ≠ lo := fun h e => h (e ▸ blocked)
  simp only [permitted, fits, Option.some.injEq, forall_eq']
  exact ⟨fun ⟨⟨hl, hh⟩, hx⟩ => ⟨⟨by have := ne hx; omega, hh⟩, hx⟩,
         fun ⟨⟨hl, hh⟩, hx⟩ => ⟨⟨by omega, hh⟩, hx⟩⟩

theorem skip_excluded_upper (lo : Option Int) (hi : Int) (excluded : List Int)
    (blocked : hi ∈ excluded) (x : Int) :
    permitted lo (some hi) excluded x ↔ permitted lo (some (hi - 1)) excluded x := by
  have ne : x ∉ excluded → x ≠ hi := fun h e => h (e ▸ blocked)
  simp only [permitted, fits, Option.some.injEq, forall_eq']
  exact ⟨fun ⟨⟨hl, hh⟩, hx⟩ => ⟨⟨hl, by have := ne hx; omega⟩, hx⟩,
         fun ⟨⟨hl, hh⟩, hx⟩ => ⟨⟨hl, by omega⟩, hx⟩⟩

theorem bounded_unique_after_exclusions (lo hi : Int) (excluded : List Int)
    (lower : permitted (some lo) (some hi) excluded lo)
    (upper : permitted (some lo) (some hi) excluded hi) :
    (∃ x, permitted (some lo) (some hi) excluded x ∧
      ∀ y, permitted (some lo) (some hi) excluded y → y = x) ↔ lo = hi := by
  constructor
  · rintro ⟨x, _, h⟩
    exact (h lo lower).trans (h hi upper).symm
  · intro eq
    refine ⟨lo, lower, ?_⟩
    intro y hy
    have bound := hy.1
    simp [fits] at bound
    omega

end IntegerBounds

namespace AffineBounds

structure Line where
  slope : Int
  intercept : Int

def Line.atInput (f : Line) (x : Int) := f.slope * x + f.intercept

theorem determined_by_zero_one (f g : Line)
    (zero : f.atInput 0 = g.atInput 0) (one : f.atInput 1 = g.atInput 1) : f = g := by
  cases f
  cases g
  simp [Line.atInput] at *
  omega

theorem unique_crossing (f g : Line) (different : f ≠ g) (x y : Int)
    (hx : f.atInput x = g.atInput x) (hy : f.atInput y = g.atInput y) : x = y := by
  have product : (f.slope - g.slope) * (x - y) = 0 := by
    unfold Line.atInput at hx hy
    simp only [Int.mul_sub, Int.sub_mul]
    omega
  rcases Int.mul_eq_zero.mp product with h | h
  · have same : f.slope = g.slope := by omega
    unfold Line.atInput at hx
    rw [same] at hx
    exact False.elim (different (determined_by_zero_one f g
      (by simp [Line.atInput]; omega) (by simp [Line.atInput]; omega)))
  · omega

theorem third_line_separates_every_input (f g h : Line) (different : f ≠ g)
    (crossing : Int) (meet : f.atInput crossing = g.atInput crossing)
    (separate : f.atInput crossing ≠ h.atInput crossing) (x : Int) :
    f.atInput x ≠ g.atInput x ∨ f.atInput x ≠ h.atInput x := by
  by_cases eq : f.atInput x = g.atInput x
  · rw [unique_crossing f g different x crossing eq meet]
    exact Or.inr separate
  · exact Or.inl eq

end AffineBounds
namespace CrossFile

/-- Each test constrains the output at a single input. Stateful tests must
include the relevant state in that input for the deterministic model to apply. -/
abbrev Row (In Out : Type) := In × (Out → Prop)

variable {In Out : Type}

def joint (files : List (List (Row In Out))) : FormalSpec In Out where
  pre x := ∃ p, (x, p) ∈ files.flatten
  rel f := ∀ x p, (x, p) ∈ files.flatten → p (f x)

theorem satisfiable_iff_pointwise (files : List (List (Row In Out))) :
    Satisfiable (joint files) ↔
    ∀ x, ∃ y, ∀ p, (x, p) ∈ files.flatten → p y := by
  constructor
  · rintro ⟨f, hf⟩ x
    exact ⟨f x, hf x⟩
  · intro h
    exact ⟨fun x => Classical.choose (h x), fun x => Classical.choose_spec (h x)⟩

theorem joint_subsumes_file (files : List (List (Row In Out))) (file : List (Row In Out))
    (member : file ∈ files) :
    Subsumes (joint files) (joint [file]).rel := by
  intro f hf x p h
  exact hf x p (List.mem_flatten.mpr ⟨file, member, by simpa using h⟩)

theorem incompatible_at_input (files : List (List (Row In Out))) (x : In)
    (impossible : ∀ y, (∀ p, (x, p) ∈ files.flatten → p y) → False) :
    ¬ Satisfiable (joint files) := by
  intro sat
  obtain ⟨y, valid⟩ := (satisfiable_iff_pointwise files).mp sat x
  exact impossible y valid

end CrossFile
end Rails.TestSubsumption
