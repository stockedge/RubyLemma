import Std

namespace CapCandidateGen

/-- ASCII alias for list membership. -/
abbrev InList {A : Type} (x : A) (xs : List A) : Prop := List.Mem x xs

/-- A finite observation stream: input/output pairs drawn from a runtime oracle. -/
abbrev Obs (Input Output : Type) := List (Prod Input Output)

/-- A hypothesis satisfies an observation set when it agrees on every pair. -/
def fits {Input Output : Type} [DecidableEq Output]
    (obs : Obs Input Output) (h : Input -> Output) : Bool :=
  obs.all (fun p => decide (h p.1 = p.2))

/-- The version space of a finite hypothesis family against observations. -/
def consistent {Input Output : Type} [DecidableEq Output]
    (H : List (Input -> Output)) (obs : Obs Input Output) : List (Input -> Output) :=
  H.filter (fits obs)

theorem mem_consistent_iff {Input Output : Type} [DecidableEq Output]
    (H : List (Input -> Output)) (obs : Obs Input Output) (h : Input -> Output) :
    InList h (consistent H obs) <-> InList h H /\ fits obs h = true := by
  unfold consistent InList
  exact List.mem_filter

/-- Soundness: every retained candidate satisfies every observation. -/
theorem version_space_sound_all_consistent
    {Input Output : Type} [DecidableEq Output]
    (H : List (Input -> Output)) (obs : Obs Input Output)
    (h : Input -> Output) (hmem : InList h (consistent H obs))
    (p : Prod Input Output) (hp : InList p obs) :
    h p.1 = p.2 := by
  have hfits : fits obs h = true := (mem_consistent_iff H obs h).mp hmem |>.2
  have hall := (List.all_eq_true.mp hfits) p hp
  exact of_decide_eq_true hall

/-- Completeness inside the declared family: every fitting family member is retained. -/
theorem version_space_complete_in_family
    {Input Output : Type} [DecidableEq Output]
    (H : List (Input -> Output)) (obs : Obs Input Output)
    (h : Input -> Output) (hmem : InList h H)
    (hsat : forall p : Prod Input Output, InList p obs -> h p.1 = p.2) :
    InList h (consistent H obs) := by
  rw [mem_consistent_iff]
  refine And.intro hmem ?_
  apply List.all_eq_true.mpr
  intro p hp
  exact decide_eq_true (hsat p hp)

/-- Filtering a list by a predicate that rejects some member strictly shortens it. -/
theorem filter_length_lt_of_exists_false {A : Type} (p : A -> Bool) (l : List A)
    (h : exists x, InList x l /\ p x = false) :
    (l.filter p).length < l.length := by
  induction l with
  | nil =>
      cases h with
      | intro x hx_and =>
          cases hx_and with
          | intro hx _ =>
              cases hx
  | cons a t ih =>
      cases h with
      | intro x hx_and =>
          cases hx_and with
          | intro hx hpx =>
              cases hp : p a with
              | true =>
                  have hx_t : InList x t := by
                    have hxa : x = a \/ InList x t := List.mem_cons.mp hx
                    cases hxa with
                    | inl hxa_eq =>
                        rw [hxa_eq] at hpx
                        rw [hp] at hpx
                        simp at hpx
                    | inr hxt => exact hxt
                  have ht_exists : exists y, InList y t /\ p y = false :=
                    Exists.intro x (And.intro hx_t hpx)
                  have ih' := ih ht_exists
                  simp [List.filter, hp, List.length_cons]
                  omega
              | false =>
                  have hle := List.length_filter_le p t
                  simp [List.filter, hp, List.length_cons]
                  omega

/-- Adding a witness observation filters the surviving version space. -/
theorem consistent_cons {Input Output : Type} [DecidableEq Output]
    (H : List (Input -> Output)) (obs : Obs Input Output)
    (w : Input) (o : Output) :
    consistent H ((w, o) :: obs) =
      (consistent H obs).filter (fun h => decide (h w = o)) := by
  unfold consistent fits
  rw [List.filter_filter]
  simp [List.all_cons]

/-- CEGIS step: a witness distinguishing two survivors strictly shrinks the space. -/
theorem cegis_witness_strictly_shrinks_space
    {Input Output : Type} [DecidableEq Output]
    (H : List (Input -> Output)) (obs : Obs Input Output)
    (oracle : Input -> Output) (w : Input)
    (h1 h2 : Input -> Output)
    (hmem1 : InList h1 (consistent H obs)) (hmem2 : InList h2 (consistent H obs))
    (hdis : h1 w != h2 w) :
    (consistent H ((w, oracle w) :: obs)).length < (consistent H obs).length := by
  rw [consistent_cons]
  apply filter_length_lt_of_exists_false
  have hne : Not (h1 w = h2 w) := by
    intro heq
    rw [heq] at hdis
    simp at hdis
  cases h1o : decide (h1 w = oracle w) with
  | true =>
      have h1eq : h1 w = oracle w := of_decide_eq_true h1o
      have h2o : Not (h2 w = oracle w) := by
        intro he
        apply hne
        rw [h1eq, he]
      exact Exists.intro h2 (And.intro hmem2 (by simp [h2o]))
  | false =>
      exact Exists.intro h1 (And.intro hmem1 h1o)

/-- n-fold iteration of a CEGIS step. -/
def iterate {A : Type} (step : A -> A) : Nat -> A -> A
  | 0, x => x
  | n + 1, x => iterate step n (step x)

/-- A step function where every active round is a distinguishing-witness shrink. -/
def CegisStep {Input Output : Type} [DecidableEq Output]
    (H : List (Input -> Output)) (oracle : Input -> Output)
    (step : Obs Input Output -> Obs Input Output) : Prop :=
  (forall obs, (consistent H (step obs)).length <= (consistent H obs).length) /\
  (forall obs, (consistent H obs).length <= 1 \/
    (exists w : Input, step obs = (w, oracle w) :: obs /\
      (exists h1 h2 : Input -> Output,
        InList h1 (consistent H obs) /\ InList h2 (consistent H obs) /\ (h1 w != h2 w))))

/-- Strictly decreasing natural measure reaches size at most one in a bounded number of steps. -/
theorem iterate_reaches_one {A : Type} (step : A -> A) (size : A -> Nat)
    (hmono : forall x, size (step x) <= size x)
    (hshrink : forall x, size x <= 1 \/ size (step x) < size x) :
    forall (r : Nat) (x : A), size x <= r + 1 -> size (iterate step r x) <= 1 := by
  intro r
  induction r with
  | zero =>
      intro x hx
      exact hx
  | succ r ih =>
      intro x hx
      change size (iterate step r (step x)) <= 1
      apply ih
      by_cases h : size x <= 1
      case pos =>
        have hm := hmono x
        omega
      case neg =>
        have hs := hshrink x
        cases hs with
        | inl hle => exact False.elim (h hle)
        | inr hlt =>
            omega

/-- Convergence: any finite family reaches a version space of size at most one
within at most `H.length` distinguishing-witness rounds. -/
theorem cegis_terminates_bounded_family
    {Input Output : Type} [DecidableEq Output]
    (H : List (Input -> Output)) (oracle : Input -> Output)
    (step : Obs Input Output -> Obs Input Output)
    (hstep : CegisStep H oracle step)
    (obs : Obs Input Output) :
    (consistent H (iterate step H.length obs)).length <= 1 := by
  have hmono : forall o, (consistent H (step o)).length <= (consistent H o).length := hstep.1
  have hshrink : forall o, (consistent H o).length <= 1 \/
      (consistent H (step o)).length < (consistent H o).length := by
    intro o
    cases hstep.2 o with
    | inl hle => exact Or.inl hle
    | inr hrest =>
        cases hrest with
        | intro w hw_and =>
            cases hw_and with
            | intro hw hw2 =>
                cases hw2 with
                | intro h1 h12 =>
                    cases h12 with
                    | intro h2 h12b =>
                        cases h12b with
                        | intro hm1 h12c =>
                            cases h12c with
                            | intro hm2 hdis =>
                                exact Or.inr (by
                                  rw [hw]
                                  exact cegis_witness_strictly_shrinks_space
                                    H o oracle w h1 h2 hm1 hm2 hdis)
  have hinit : (consistent H obs).length <= H.length + 1 := by
    have hle := List.length_filter_le (fits obs) H
    have hc : (consistent H obs).length = (H.filter (fits obs)).length := rfl
    omega
  exact iterate_reaches_one step (fun o => (consistent H o).length) hmono hshrink
    H.length obs hinit

/-- Family inadequacy: an empty version space means no family member explains observations. -/
theorem empty_version_space_witnesses_family_inadequacy
    {Input Output : Type} [DecidableEq Output]
    (H : List (Input -> Output)) (obs : Obs Input Output)
    (hempty : consistent H obs = []) :
    forall (h : Input -> Output), InList h H ->
      Not (forall p : Prod Input Output, InList p obs -> h p.1 = p.2) := by
  intro h hH hsat
  have hmem : InList h (consistent H obs) := version_space_complete_in_family H obs h hH hsat
  rw [hempty] at hmem
  cases hmem

/-- Normative approval requires explicit human sign-off; it is never inferred. -/
def normativeApproved (humanSigned : Bool) : Bool := humanSigned

/-- A unique survivor is still an unapproved hypothesis without explicit human sign-off. -/
theorem unique_survivor_still_unapproved_hypothesis
    {Input Output : Type} [DecidableEq Output]
    (H : List (Input -> Output)) (obs : Obs Input Output)
    (hunique : (consistent H obs).length = 1) :
    (exists h : Input -> Output, consistent H obs = [h]) /\
      normativeApproved false = false := by
  apply And.intro
  case left =>
    cases hc : consistent H obs with
    | nil =>
        rw [hc] at hunique
        simp at hunique
    | cons h t =>
        have ht : t.length = 0 := by
          have h1 : (h :: t).length = 1 := by
            rw [<- hc]
            exact hunique
          simpa using h1
        have ht_nil : t = [] := by
          cases t with
          | nil => rfl
          | cons _ _ => simp at ht
        exact Exists.intro h (by simp [ht_nil])
  case right =>
    rfl

end CapCandidateGen
