import Std

namespace CapAmbiguityDetect

/-- Specification A: round down the final discounted price. -/
def discountA (p r : Int) : Int := p * (100 - r) / 100

/-- Specification B: round down the discount amount, then subtract it. -/
def discountB (p r : Int) : Int := p - (p * r) / 100

theorem discountA_multiple (k r : Int) :
    discountA (100 * k) r = k * (100 - r) := by
  unfold discountA
  have hnum : 100 * k * (100 - r) = 100 * (k * (100 - r)) := by
    rw [Int.mul_assoc]
  rw [hnum]
  exact Int.mul_ediv_cancel_left (a := (100 : Int)) (k * (100 - r))
    (show Not ((100 : Int) = 0) by decide)

theorem discountB_multiple (k r : Int) :
    discountB (100 * k) r = k * (100 - r) := by
  unfold discountB
  have hmul : (100 * k * r) / 100 = k * r := by
    have hnum : 100 * k * r = 100 * (k * r) := by
      rw [Int.mul_assoc]
    rw [hnum]
    exact Int.mul_ediv_cancel_left (a := (100 : Int)) (k * r)
      (show Not ((100 : Int) = 0) by decide)
  rw [hmul]
  rw [Int.mul_sub]
  rw [Int.mul_comm k 100]

/-- On non-negative multiples of 100, both discount specifications agree for
    every integer discount rate in [0, 100]. -/
theorem discount_rounding_agree_on_multiples_of_100 (k r : Int)
    (_hk : k >= 0) (_hr0 : 0 <= r) (_hr1 : r <= 100) :
    discountA (100 * k) r = discountB (100 * k) r := by
  rw [discountA_multiple, discountB_multiple]

/-- The README counterexample: at price 101 and rate 10, A returns 90 and
    B returns 91. -/
theorem discount_rounding_disagree_at_101_10 :
    discountA 101 10 = 90 /\ discountB 101 10 = 91 /\
      Not (discountA 101 10 = discountB 101 10) := by
  constructor
  · decide
  · constructor
    · decide
    · decide

/-- Two-branch piecewise threshold specification over all integers. -/
def piecewise (t a b x : Int) : Int := if x <= t then a else b

theorem piecewise_le (t a b x : Int) (h : x <= t) :
    piecewise t a b x = a := by
  simp [piecewise, h]

theorem piecewise_gt (t a b x : Int) (h : Not (x <= t)) :
    piecewise t a b x = b := by
  simp [piecewise, h]

theorem piecewise_succ_not_le (t : Int) :
    Not (t + 1 <= t) := by
  apply Int.not_le.mpr
  exact Int.lt_add_one_iff.mpr (Int.le_refl t)

theorem piecewise_forward_of_le (t1 a1 b1 t2 a2 b2 : Int)
    (hle : t1 <= t2)
    (h : forall x : Int,
      piecewise t1 a1 b1 x = piecewise t2 a2 b2 x) :
    (t1 = t2 /\ a1 = a2 /\ b1 = b2) \/
      (a1 = b1 /\ a1 = a2 /\ a1 = b2) := by
  have h_at_t1 : a1 = a2 := by
    have hh := h t1
    rw [piecewise_le t1 a1 b1 t1 (Int.le_refl t1)] at hh
    rw [piecewise_le t2 a2 b2 t1 hle] at hh
    exact hh
  by_cases heq : t1 = t2
  · left
    subst t2
    have h_succ : b1 = b2 := by
      have hh := h (t1 + 1)
      rw [piecewise_gt t1 a1 b1 (t1 + 1)
        (piecewise_succ_not_le t1)] at hh
      rw [piecewise_gt t1 a2 b2 (t1 + 1)
        (piecewise_succ_not_le t1)] at hh
      exact hh
    exact And.intro rfl (And.intro h_at_t1 h_succ)
  · right
    have hlt : t1 < t2 := by
      cases Int.lt_or_eq_of_le hle with
      | inl hlt => exact hlt
      | inr h_eq => exact False.elim (heq h_eq)
    have hmid_le : t1 + 1 <= t2 := Int.add_one_le_iff.mpr hlt
    have hb1a2 : b1 = a2 := by
      have hh := h (t1 + 1)
      rw [piecewise_gt t1 a1 b1 (t1 + 1)
        (piecewise_succ_not_le t1)] at hh
      rw [piecewise_le t2 a2 b2 (t1 + 1) hmid_le] at hh
      exact hh
    have hb1b2 : b1 = b2 := by
      have hh := h (t2 + 1)
      have hgt1 : Not (t2 + 1 <= t1) := by
        apply Int.not_le.mpr
        have hs : t2 < t2 + 1 :=
          Int.lt_add_one_iff.mpr (Int.le_refl t2)
        exact Int.lt_of_le_of_lt hle hs
      rw [piecewise_gt t1 a1 b1 (t2 + 1) hgt1] at hh
      rw [piecewise_gt t2 a2 b2 (t2 + 1)
        (piecewise_succ_not_le t2)] at hh
      exact hh
    refine And.intro ?_ (And.intro h_at_t1 ?_)
    · exact h_at_t1.trans hb1a2.symm
    · exact h_at_t1.trans (hb1a2.symm.trans hb1b2)

/-- Exact universal equivalence condition for two integer piecewise threshold
    specifications. -/
theorem piecewise_equiv_iff_pointwise_all_int
    (t1 a1 b1 t2 a2 b2 : Int) :
    (forall x : Int,
      piecewise t1 a1 b1 x = piecewise t2 a2 b2 x)
      <-> ((t1 = t2 /\ a1 = a2 /\ b1 = b2) \/
        (a1 = b1 /\ a1 = a2 /\ a1 = b2)) := by
  constructor
  · intro h
    by_cases hle : t1 <= t2
    · exact piecewise_forward_of_le t1 a1 b1 t2 a2 b2 hle h
    · have hlt : t2 < t1 := Int.not_le.mp hle
      have hle2 : t2 <= t1 := Int.le_of_lt hlt
      have hswap : forall x : Int,
          piecewise t2 a2 b2 x = piecewise t1 a1 b1 x := by
        intro x
        exact (h x).symm
      have hs := piecewise_forward_of_le t2 a2 b2 t1 a1 b1 hle2 hswap
      cases hs with
      | inl h1 =>
        cases h1 with
        | intro ht hrest =>
          cases hrest with
          | intro ha hb =>
            left
            exact And.intro ht.symm (And.intro ha.symm hb.symm)
      | inr h2 =>
        cases h2 with
        | intro ha2 hrest =>
          cases hrest with
          | intro ha12 hb2 =>
            right
            exact And.intro (ha12.symm.trans hb2)
              (And.intro ha12.symm (ha12.symm.trans ha2))
  · intro hc x
    cases hc with
    | inl h1 =>
      cases h1 with
      | intro ht hrest =>
        cases hrest with
        | intro ha hb =>
          subst t2
          subst a2
          subst b2
          rfl
    | inr h2 =>
      cases h2 with
      | intro hab hrest =>
        cases hrest with
        | intro ha2 hb2 =>
          have hb1 : b1 = a1 := hab.symm
          have ha21 : a2 = a1 := ha2.symm
          have hb22 : b2 = a1 := hb2.symm
          subst b1
          subst a2
          subst b2
          by_cases hx1 : x <= t1 <;> by_cases hx2 : x <= t2 <;>
            simp [piecewise, hx1, hx2]

/-- 2-variable affine integer linear specification. -/
def linear2 (a b c x y : Int) : Int := a * x + b * y + c

theorem linear2_at_00 (a b c : Int) : linear2 a b c 0 0 = c := by
  simp [linear2]

theorem linear2_at_10 (a b c : Int) : linear2 a b c 1 0 = a + c := by
  simp [linear2]

theorem linear2_at_01 (a b c : Int) : linear2 a b c 0 1 = b + c := by
  simp [linear2]

/-- Exact universal equivalence of 2-variable linear specifications; the
    forward direction extracts differences at (0,0), (1,0), and (0,1). -/
theorem multivar_linear_witness_sound (a1 b1 c1 a2 b2 c2 : Int) :
    (forall p : Prod Int Int,
      linear2 a1 b1 c1 p.1 p.2 = linear2 a2 b2 c2 p.1 p.2)
      <-> (a1 = a2 /\ b1 = b2 /\ c1 = c2) := by
  constructor
  · intro h
    have h00 : c1 = c2 := by
      have hh := h (Prod.mk 0 0)
      rw [linear2_at_00, linear2_at_00] at hh
      exact hh
    have h10 : a1 = a2 := by
      have hh := h (Prod.mk 1 0)
      rw [linear2_at_10, linear2_at_10] at hh
      rw [h00] at hh
      have hc : c2 + a1 = c2 + a2 := by
        rw [Int.add_comm c2 a1, Int.add_comm c2 a2]
        exact hh
      exact Int.add_left_cancel hc
    have h01 : b1 = b2 := by
      have hh := h (Prod.mk 0 1)
      rw [linear2_at_01, linear2_at_01] at hh
      rw [h00] at hh
      have hc : c2 + b1 = c2 + b2 := by
        rw [Int.add_comm c2 b1, Int.add_comm c2 b2]
        exact hh
      exact Int.add_left_cancel hc
    exact And.intro h10 (And.intro h01 h00)
  · intro h
    cases h with
    | intro ha hrest =>
      cases hrest with
      | intro hb hc =>
        subst a2
        subst b2
        subst c2
        intro p
        rfl

/-- If two 2-variable linear specifications differ, one of the three concrete
    probes (0,0), (1,0), (0,1) separates them. -/
theorem multivar_linear_probe_complete (a1 b1 c1 a2 b2 c2 : Int)
    (h : Not (a1 = a2 /\ b1 = b2 /\ c1 = c2)) :
    Not (linear2 a1 b1 c1 0 0 = linear2 a2 b2 c2 0 0) \/
      Not (linear2 a1 b1 c1 1 0 = linear2 a2 b2 c2 1 0) \/
      Not (linear2 a1 b1 c1 0 1 = linear2 a2 b2 c2 0 1) := by
  by_cases hc : c1 = c2
  · by_cases ha : a1 = a2
    · have hb : Not (b1 = b2) := by
        intro hb
        exact h (And.intro ha (And.intro hb hc))
      right
      right
      intro heq
      rw [linear2_at_01, linear2_at_01] at heq
      rw [hc] at heq
      have hc' : c2 + b1 = c2 + b2 := by
        rw [Int.add_comm c2 b1, Int.add_comm c2 b2]
        exact heq
      exact hb (Int.add_left_cancel hc')
    · right
      left
      intro heq
      rw [linear2_at_10, linear2_at_10] at heq
      rw [hc] at heq
      have hc' : c2 + a1 = c2 + a2 := by
        rw [Int.add_comm c2 a1, Int.add_comm c2 a2]
        exact heq
      exact ha (Int.add_left_cancel hc')
  · left
    intro heq
    rw [linear2_at_00, linear2_at_00] at heq
    exact hc heq

/-- Three-variable Boolean literals and CNF formulas. -/
inductive Var where
  | vx
  | vy
  | vz
deriving DecidableEq, Repr

inductive Literal where
  | pos (v : Var)
  | neg (v : Var)
deriving DecidableEq, Repr

inductive Clause where
  | mk (lits : List Literal)
deriving DecidableEq, Repr

inductive CNF where
  | mk (clauses : List Clause)
deriving DecidableEq, Repr

structure Assignment where
  x : Bool
  y : Bool
  z : Bool
deriving DecidableEq, Repr

def Var.eval (a : Assignment) : Var -> Bool
  | .vx => a.x
  | .vy => a.y
  | .vz => a.z

def Literal.eval (a : Assignment) : Literal -> Bool
  | .pos v => Var.eval a v
  | .neg v => !(Var.eval a v)

def Clause.eval (a : Assignment) : Clause -> Bool
  | .mk lits => lits.any (fun lit => Literal.eval a lit)

def CNF.eval (a : Assignment) : CNF -> Bool
  | .mk clauses => clauses.all (fun c => Clause.eval a c)

def evalCNF (f : CNF) (a : Assignment) : Bool := CNF.eval a f

def allAssignments : List Assignment :=
  [ Assignment.mk false false false,
    Assignment.mk false false true,
    Assignment.mk false true false,
    Assignment.mk false true true,
    Assignment.mk true false false,
    Assignment.mk true false true,
    Assignment.mk true true false,
    Assignment.mk true true true ]

def findMismatch (f g : CNF) : List Assignment -> Option Assignment
  | [] => none
  | a :: rest =>
      if evalCNF f a = evalCNF g a then findMismatch f g rest else some a

theorem findMismatch_some_neq (f g : CNF) (xs : List Assignment)
    (a : Assignment) (h : findMismatch f g xs = some a) :
    Not (evalCNF f a = evalCNF g a) := by
  induction xs with
  | nil =>
    simp [findMismatch] at h
  | cons b rest ih =>
    simp only [findMismatch] at h
    by_cases heq : evalCNF f b = evalCNF g b
    · rw [ite_eq_left heq] at h
      exact ih h
    · rw [ite_eq_right heq] at h
      cases h
      exact heq

theorem findMismatch_none_iff (f g : CNF) (xs : List Assignment) :
    findMismatch f g xs = none <->
      forall a : Assignment,
        List.Mem a xs -> evalCNF f a = evalCNF g a := by
  induction xs with
  | nil =>
    constructor
    · intro _ a ha
      cases ha
    · intro _h
      rfl
  | cons b rest ih =>
    simp only [findMismatch]
    by_cases heq : evalCNF f b = evalCNF g b
    · rw [ite_eq_left heq]
      constructor
      · intro h a ha
        cases ha with
        | head => exact heq
        | tail _ hmem => exact ih.mp h a hmem
      · intro h
        apply ih.mpr
        intro a hmem
        exact h a (List.Mem.tail b hmem)
    · rw [ite_eq_right heq]
      constructor
      · intro h
        cases h
      · intro h
        exact False.elim (heq (h b (List.Mem.head rest)))

theorem allAssignments_complete (a : Assignment) :
    List.Mem a allAssignments := by
  cases a with
  | mk x y z =>
    cases x <;> cases y <;> cases z <;>
      simp only [allAssignments] <;>
      repeat (first | exact List.Mem.head _ | apply List.Mem.tail)

/-- Boolean CNF equivalence over all 3-variable assignments is decidable by the
    explicit 8-row truth table; a `none` result proves universal equivalence. -/
theorem boolean_cnf_ambiguity_decidable (f g : CNF) :
    (forall a : Assignment, evalCNF f a = evalCNF g a) <->
      findMismatch f g allAssignments = none := by
  rw [findMismatch_none_iff]
  constructor
  · intro h a _hmem
    exact h a
  · intro h a
    exact h a (allAssignments_complete a)

/-- When `findMismatch` returns an assignment, it is a concrete distinguishing
    witness for the two CNF formulas. -/
theorem boolean_cnf_witness_sound (f g : CNF) (a : Assignment)
    (h : findMismatch f g allAssignments = some a) :
    Not (evalCNF f a = evalCNF g a) :=
  findMismatch_some_neq f g allAssignments a h

/-- Maximum of a finite integer list, with default 0 on the empty list. -/
def listMax : List Int -> Int
  | [] => 0
  | x :: rest =>
      let m := listMax rest
      if x >= m then x else m

theorem listMax_upper (xs : List Int) (x : Int)
    (h : List.Mem x xs) : x <= listMax xs := by
  induction xs with
  | nil =>
    cases h
  | cons a rest ih =>
    simp only [listMax]
    by_cases hge : a >= (listMax rest)
    · rw [ite_eq_left hge]
      cases h with
      | head => exact Int.le_refl x
      | tail _ hrest =>
        exact Int.le_trans (ih hrest) hge
    · rw [ite_eq_right hge]
      have hlt : a < listMax rest := Int.not_le.mp hge
      cases h with
      | head => exact Int.le_of_lt hlt
      | tail _ hrest => exact ih hrest

def zeroFn : Int -> Int := fun _ => 0

def spikeFn (target n : Int) : Int := if n = target then 1 else 0

/-- No finite observation list uniquely determines a total function from `Int`
    to `Int`: two distinct functions agree on every observed input and differ
    at `max(xs) + 1`. -/
theorem unbounded_candidate_completeness_impossible (xs : List Int) :
    exists f g : Int -> Int,
      (forall x : Int, List.Mem x xs -> f x = g x) /\
      Not (f (listMax xs + 1) = g (listMax xs + 1)) /\
      Not (f = g) := by
  refine Exists.intro zeroFn
    (Exists.intro (spikeFn (listMax xs + 1)) ?_)
  have hfresh : forall x : Int, List.Mem x xs -> x < listMax xs + 1 := by
    intro x hx
    have hle : x <= listMax xs := listMax_upper xs x hx
    have hlt : listMax xs < listMax xs + 1 :=
      Int.lt_add_one_iff.mpr (Int.le_refl (listMax xs))
    exact Int.lt_of_le_of_lt hle hlt
  have hagree : forall x : Int, List.Mem x xs ->
      zeroFn x = spikeFn (listMax xs + 1) x := by
    intro x hx
    have hne : Not (x = listMax xs + 1) := Int.ne_of_lt (hfresh x hx)
    simp [zeroFn, spikeFn, hne]
  have hdisagree : Not (zeroFn (listMax xs + 1) =
      spikeFn (listMax xs + 1) (listMax xs + 1)) := by
    simp [zeroFn, spikeFn]
  constructor
  · exact hagree
  · constructor
    · exact hdisagree
    · intro hfg
      exact hdisagree (congrFun hfg (listMax xs + 1))

end CapAmbiguityDetect
