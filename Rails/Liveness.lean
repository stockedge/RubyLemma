namespace Rails.Liveness

inductive FairnessMode where
  | none
  | weak
  | strong
deriving DecidableEq, Repr

inductive DeadlockSemantics where
  | stutter
  | finiteMaximal
deriving DecidableEq, Repr

structure Edge (State Action EdgeId : Type) where
  id : EdgeId
  fromState : State
  toState : State
  action : Action
  fair : Bool := false
deriving DecidableEq, Repr

structure FTS (State Action EdgeId : Type) where
  states : List State
  initial : State
  edges : List (Edge State Action EdgeId)

def isDeadlock {S A E : Type} (sys : FTS S A E) (s : S) : Prop :=
  ∀ e ∈ sys.edges, e.fromState ≠ s

def actionEnabled {S A E : Type} (sys : FTS S A E) (a : A) (s : S) : Prop :=
  ∃ e ∈ sys.edges, e.fromState = s ∧ e.action = a

/-- An infinite execution of a finite transition system with stutter completion at deadlock states. -/
structure LabeledRun {S A E : Type} (sys : FTS S A E) where
  state : Nat → S
  edge : Nat → Option (Edge S A E)
  validStep : ∀ i,
    match edge i with
    | some e => e ∈ sys.edges ∧ e.fromState = state i ∧ e.toState = state (i + 1)
    | none => isDeadlock sys (state i) ∧ state (i + 1) = state i

def WeakFair {S A E : Type} (sys : FTS S A E) (fairActions : List A) (r : LabeledRun sys) : Prop :=
  ∀ a ∈ fairActions,
    (∃ k, ∀ i, k ≤ i → actionEnabled sys a (r.state i)) →
    ∀ k, ∃ i, k ≤ i ∧ ∃ e, r.edge i = some e ∧ e.action = a

def StrongFair {S A E : Type} (sys : FTS S A E) (fairActions : List A) (r : LabeledRun sys) : Prop :=
  ∀ a ∈ fairActions,
    (∀ k, ∃ i, k ≤ i ∧ actionEnabled sys a (r.state i)) →
    ∀ k, ∃ i, k ≤ i ∧ ∃ e, r.edge i = some e ∧ e.action = a

def Admissible {S A E : Type} (sys : FTS S A E) (mode : FairnessMode)
    (fairActions : List A) (r : LabeledRun sys) : Prop :=
  match mode with
  | .none => True
  | .weak => WeakFair sys fairActions r
  | .strong => StrongFair sys fairActions r

/-- Existential reachability (EF target): there exists an execution from initial reaching target. -/
def EF {S A E : Type} (sys : FTS S A E) (target : S → Prop) : Prop :=
  ∃ r : LabeledRun sys, r.state 0 = sys.initial ∧ ∃ i, target (r.state i)

/-- Universal eventuality (AF target): every admissible execution from initial reaches target. -/
def AF {S A E : Type} (sys : FTS S A E) (mode : FairnessMode)
    (fairActions : List A) (target : S → Prop) : Prop :=
  ∀ r : LabeledRun sys, r.state 0 = sys.initial → Admissible sys mode fairActions r →
    ∃ i, target (r.state i)

/-- Universal leads-to (G(p -> F q)): on every admissible execution from initial,
every p-state is eventually followed by a q-state. -/
def LeadsTo {S A E : Type} (sys : FTS S A E) (mode : FairnessMode)
    (fairActions : List A) (p q : S → Prop) : Prop :=
  ∀ r : LabeledRun sys, r.state 0 = sys.initial → Admissible sys mode fairActions r →
    ∀ i, p (r.state i) → ∃ j, i ≤ j ∧ q (r.state j)

/-- Strong fairness implies weak fairness. -/
theorem strongFair_implies_weakFair {S A E : Type} (sys : FTS S A E)
    (fairActions : List A) (r : LabeledRun sys) :
    StrongFair sys fairActions r → WeakFair sys fairActions r := by
  intro hSF a ha ⟨k0, hCont⟩ k
  apply hSF a ha _ k
  intro m
  refine ⟨max k0 m, Nat.le_max_right k0 m, hCont (max k0 m) (Nat.le_max_left k0 m)⟩

/-- When at least one admissible run exists from initial, AF implies EF. -/
theorem af_implies_ef_of_admissible {S A E : Type} (sys : FTS S A E)
    (mode : FairnessMode) (fairActions : List A) (target : S → Prop)
    (hNonVacuous : ∃ r : LabeledRun sys, r.state 0 = sys.initial ∧ Admissible sys mode fairActions r)
    (hAF : AF sys mode fairActions target) :
    EF sys target := by
  rcases hNonVacuous with ⟨r, hInit, hAdm⟩
  exact ⟨r, hInit, hAF r hInit hAdm⟩

/-- A finite path of edges in `sys`. -/
inductive FinitePath {S A E : Type} (sys : FTS S A E) : S → S → List (Edge S A E) → Prop where
  | nil (s : S) : FinitePath sys s s []
  | cons {s mid t : S} {e : Edge S A E} {es : List (Edge S A E)} :
      e ∈ sys.edges → e.fromState = s → e.toState = mid →
      FinitePath sys mid t es → FinitePath sys s t (e :: es)

def pathAvoids {S A E : Type} (target : S → Prop) (s : S) : List (Edge S A E) → Prop
  | [] => ¬ target s
  | e :: es => ¬ target s ∧ pathAvoids target e.toState es

/-- At a deadlock state, no action is enabled. -/
theorem not_actionEnabled_of_isDeadlock {S A E : Type} (sys : FTS S A E) (s : S) (a : A)
    (hDead : isDeadlock sys s) : ¬ actionEnabled sys a s := by
  rintro ⟨e, hMem, hFrom, _⟩
  exact hDead e hMem hFrom

/-- Helper: index into a finite path of edges. -/
def pathStateAt {S A E : Type} (s : S) : List (Edge S A E) → Nat → S
  | _, 0 => s
  | [], _ + 1 => s
  | e :: es, n + 1 => pathStateAt e.toState es n

def pathEdgeAt {S A E : Type} : List (Edge S A E) → Nat → Option (Edge S A E)
  | [], _ => none
  | e :: _, 0 => some e
  | _ :: es, n + 1 => pathEdgeAt es n

theorem pathStateAt_zero {S A E : Type} (s : S) (es : List (Edge S A E)) :
    pathStateAt s es 0 = s := by
  cases es <;> rfl

theorem pathStateAt_ge_len {S A E : Type} {sys : FTS S A E} {s t : S} {es : List (Edge S A E)}
    (hp : FinitePath sys s t es) :
    ∀ n, es.length ≤ n → pathStateAt s es n = t := by
  induction hp with
  | nil s =>
    intro n _
    cases n <;> rfl
  | cons _ _ hTo hp ih =>
    intro n hn
    cases n with
    | zero => simp at hn
    | succ m =>
      simp only [pathStateAt, hTo]
      exact ih m (Nat.le_of_succ_le_succ hn)

theorem pathEdgeAt_ge_len {S A E : Type} (es : List (Edge S A E)) :
    ∀ n, es.length ≤ n → pathEdgeAt es n = none := by
  induction es with
  | nil =>
    intro n _
    rfl
  | cons _ tl ih =>
    intro n hn
    cases n with
    | zero => simp at hn
    | succ m =>
      simp only [pathEdgeAt]
      exact ih m (Nat.le_of_succ_le_succ hn)

theorem pathStep_valid {S A E : Type} {sys : FTS S A E} {s t : S} {es : List (Edge S A E)}
    (hp : FinitePath sys s t es) (hDead : isDeadlock sys t) :
    ∀ i, match pathEdgeAt es i with
      | some e => e ∈ sys.edges ∧ e.fromState = pathStateAt s es i ∧ e.toState = pathStateAt s es (i + 1)
      | none => isDeadlock sys (pathStateAt s es i) ∧ pathStateAt s es (i + 1) = pathStateAt s es i := by
  induction hp with
  | nil s =>
    intro i
    simp only [pathEdgeAt]
    have h1 : pathStateAt s ([] : List (Edge S A E)) i = s := by cases i <;> rfl
    have h2 : pathStateAt s ([] : List (Edge S A E)) (i + 1) = s := rfl
    rw [h1, h2]
    exact ⟨hDead, rfl⟩
  | cons hMem hFrom hTo hp ih =>
    intro i
    cases i with
    | zero =>
      simp only [pathEdgeAt, pathStateAt, pathStateAt_zero]
      exact ⟨hMem, hFrom, trivial⟩
    | succ m =>
      simp only [pathEdgeAt, pathStateAt, hTo]
      exact ih hDead m

theorem pathStateAt_avoids {S A E : Type} {s : S} {target : S → Prop} :
    ∀ (es : List (Edge S A E)), pathAvoids target s es → ∀ i, ¬ target (pathStateAt s es i)
  | [], hAv, i => by
    cases i <;> exact hAv
  | e :: es, ⟨hNotS, hRest⟩, 0 => hNotS
  | e :: es, ⟨_, hRest⟩, n + 1 => pathStateAt_avoids es hRest n

/-- Counterexample E soundness: a reachable deadlock state avoiding target violates AF
under any fairness mode (none, weak, or strong). -/
theorem deadlock_violates_af {S A E : Type} (sys : FTS S A E)
    (mode : FairnessMode) (fairActions : List A) (target : S → Prop)
    (d : S) (es : List (Edge S A E))
    (hPath : FinitePath sys sys.initial d es)
    (hAvoid : pathAvoids target sys.initial es)
    (hDead : isDeadlock sys d) :
    ¬ AF sys mode fairActions target := by
  intro hAF
  let r : LabeledRun sys := {
    state := pathStateAt sys.initial es
    edge := pathEdgeAt es
    validStep := pathStep_valid hPath hDead
  }
  have hInit : r.state 0 = sys.initial := pathStateAt_zero sys.initial es
  have hAdm : Admissible sys mode fairActions r := by
    cases mode with
    | none => trivial
    | weak =>
      intro a _ ⟨k0, hCont⟩
      exfalso
      have hEn := hCont (max k0 es.length) (Nat.le_max_left _ _)
      have hAtD : r.state (max k0 es.length) = d := pathStateAt_ge_len hPath _ (Nat.le_max_right _ _)
      rw [hAtD] at hEn
      exact not_actionEnabled_of_isDeadlock sys d a hDead hEn
    | strong =>
      intro a _ hInf
      exfalso
      rcases hInf es.length with ⟨i, hi, hEn⟩
      have hAtD : r.state i = d := pathStateAt_ge_len hPath i hi
      rw [hAtD] at hEn
      exact not_actionEnabled_of_isDeadlock sys d a hDead hEn
  rcases hAF r hInit hAdm with ⟨i, hHit⟩
  exact pathStateAt_avoids es hAvoid i hHit

/-- A lasso counterexample: a finite prefix to `loopEntry`, followed by a nonempty cycle
returning to `loopEntry`. -/
structure Lasso {S A E : Type} (sys : FTS S A E) where
  loopEntry : S
  prefixEdges : List (Edge S A E)
  cycleEdges : List (Edge S A E)
  cycleNonEmpty : cycleEdges.length > 0
  prefixValid : FinitePath sys sys.initial loopEntry prefixEdges
  cycleValid : FinitePath sys loopEntry loopEntry cycleEdges

def cycleEdgeAt {S A E : Type} (cycleEdges : List (Edge S A E)) (hPos : cycleEdges.length > 0) (k : Nat) :
    Edge S A E :=
  cycleEdges[k % cycleEdges.length]'(Nat.mod_lt k hPos)

/-- Construct the state at step `n` of a lasso execution. -/
def lassoState {S A E : Type} {sys : FTS S A E} (L : Lasso sys) (n : Nat) : S :=
  if n < L.prefixEdges.length then
    pathStateAt sys.initial L.prefixEdges n
  else
    pathStateAt L.loopEntry L.cycleEdges ((n - L.prefixEdges.length) % L.cycleEdges.length)

def lassoEdge {S A E : Type} {sys : FTS S A E} (L : Lasso sys) (n : Nat) : Option (Edge S A E) :=
  if n < L.prefixEdges.length then
    pathEdgeAt L.prefixEdges n
  else
    pathEdgeAt L.cycleEdges ((n - L.prefixEdges.length) % L.cycleEdges.length)

theorem pathStep_lt {S A E : Type} {sys : FTS S A E} {s t : S} {es : List (Edge S A E)}
    (hp : FinitePath sys s t es) :
    ∀ i, i < es.length →
      ∃ e, pathEdgeAt es i = some e ∧ e ∈ sys.edges ∧
        e.fromState = pathStateAt s es i ∧ e.toState = pathStateAt s es (i + 1) := by
  induction hp with
  | nil s =>
    intro i hi
    simp at hi
  | cons hMem hFrom hTo hp ih =>
    intro i hi
    cases i with
    | zero =>
      exact ⟨_, rfl, hMem, hFrom, by simp [pathStateAt, pathStateAt_zero]⟩
    | succ m =>
      simp only [pathEdgeAt, pathStateAt, hTo]
      exact ih m (Nat.lt_of_succ_lt_succ hi)

theorem lassoRun_validStep {S A E : Type} {sys : FTS S A E} (L : Lasso sys) :
    ∀ i, match lassoEdge L i with
      | some e => e ∈ sys.edges ∧ e.fromState = lassoState L i ∧ e.toState = lassoState L (i + 1)
      | none => isDeadlock sys (lassoState L i) ∧ lassoState L (i + 1) = lassoState L i := by
  intro i
  unfold lassoEdge lassoState
  by_cases hlt : i < L.prefixEdges.length
  · simp only [hlt, ↓reduceIte]
    rcases pathStep_lt L.prefixValid i hlt with ⟨e, hEq, hMem, hFrom, hTo⟩
    rw [hEq]
    refine ⟨hMem, hFrom, ?_⟩
    by_cases hlt1 : i + 1 < L.prefixEdges.length
    · simp only [hlt1, ↓reduceIte]; exact hTo
    · simp only [hlt1, ↓reduceIte]
      have hEqLen : i + 1 = L.prefixEdges.length := Nat.le_antisymm hlt (Nat.le_of_not_lt hlt1)
      have hSub : i + 1 - L.prefixEdges.length = 0 := by omega
      rw [hSub, Nat.zero_mod]
      simp only [pathStateAt]
      rw [hTo]
      exact pathStateAt_ge_len L.prefixValid (i + 1) (by omega)
  · simp only [hlt, ↓reduceIte]
    have hlt1 : ¬ (i + 1 < L.prefixEdges.length) := by omega
    simp only [hlt1, ↓reduceIte]
    let k := (i - L.prefixEdges.length) % L.cycleEdges.length
    have hk : k < L.cycleEdges.length := Nat.mod_lt _ L.cycleNonEmpty
    rcases pathStep_lt L.cycleValid k hk with ⟨e, hEq, hMem, hFrom, hTo⟩
    rw [hEq]
    refine ⟨hMem, hFrom, ?_⟩
    have hStep : i + 1 - L.prefixEdges.length = (i - L.prefixEdges.length) + 1 := by omega
    rw [hStep]
    by_cases hWrap : k + 1 < L.cycleEdges.length
    · have hMod2 : ((i - L.prefixEdges.length) + 1) % L.cycleEdges.length = k + 1 := by
        have hDiv := Nat.div_add_mod (i - L.prefixEdges.length) L.cycleEdges.length
        have hEq2 : (i - L.prefixEdges.length) + 1 =
            L.cycleEdges.length * ((i - L.prefixEdges.length) / L.cycleEdges.length) + (k + 1) := by
          omega
        rw [hEq2, Nat.mul_add_mod, Nat.mod_eq_of_lt hWrap]
      rw [hMod2]
      exact hTo
    · have hk1 : k + 1 = L.cycleEdges.length := Nat.le_antisymm hk (Nat.le_of_not_lt hWrap)
      have hMod2 : ((i - L.prefixEdges.length) + 1) % L.cycleEdges.length = 0 := by
        have hDiv := Nat.div_add_mod (i - L.prefixEdges.length) L.cycleEdges.length
        have hEq2 : (i - L.prefixEdges.length) + 1 =
            L.cycleEdges.length * (((i - L.prefixEdges.length) / L.cycleEdges.length) + 1) := by
          rw [Nat.mul_succ]; omega
        rw [hEq2, Nat.mul_mod_right]
      rw [hMod2]
      simp only [pathStateAt]
      rw [hTo]
      exact pathStateAt_ge_len L.cycleValid (k + 1) (by omega)

def lassoRun {S A E : Type} {sys : FTS S A E} (L : Lasso sys) : LabeledRun sys :=
  { state := lassoState L
    edge := lassoEdge L
    validStep := lassoRun_validStep L }

theorem lassoRun_init {S A E : Type} {sys : FTS S A E} (L : Lasso sys) :
    (lassoRun L).state 0 = sys.initial := by
  simp only [lassoRun, lassoState]
  split
  · exact pathStateAt_zero sys.initial L.prefixEdges
  · rename_i h
    have hLen : L.prefixEdges.length = 0 := Nat.eq_zero_of_not_pos (by omega)
    have hEq : sys.initial = L.loopEntry := by
      have h1 := pathStateAt_ge_len L.prefixValid 0 (by omega)
      rw [pathStateAt_zero] at h1
      exact h1
    rw [Nat.zero_sub, Nat.zero_mod, pathStateAt_zero, hEq]

/-- A cycle satisfies weak fairness if every fair action enabled at ALL cycle states
is taken by some edge in the cycle. -/
def CycleWeakFair {S A E : Type} {sys : FTS S A E} (fairActions : List A) (L : Lasso sys) : Prop :=
  ∀ a ∈ fairActions,
    (∀ idx, idx < L.cycleEdges.length → actionEnabled sys a (pathStateAt L.loopEntry L.cycleEdges idx)) →
    ∃ idx, idx < L.cycleEdges.length ∧ ∃ e, pathEdgeAt L.cycleEdges idx = some e ∧ e.action = a

/-- A cycle satisfies strong fairness if every fair action enabled at ANY cycle state
is taken by some edge in the cycle. -/
def CycleStrongFair {S A E : Type} {sys : FTS S A E} (fairActions : List A) (L : Lasso sys) : Prop :=
  ∀ a ∈ fairActions,
    (∃ idx, idx < L.cycleEdges.length ∧ actionEnabled sys a (pathStateAt L.loopEntry L.cycleEdges idx)) →
    ∃ idx, idx < L.cycleEdges.length ∧ ∃ e, pathEdgeAt L.cycleEdges idx = some e ∧ e.action = a

def CycleFair {S A E : Type} {sys : FTS S A E} (mode : FairnessMode) (fairActions : List A) (L : Lasso sys) : Prop :=
  match mode with
  | .none => True
  | .weak => CycleWeakFair fairActions L
  | .strong => CycleStrongFair fairActions L

/-- Every cycle edge index `idx` is visited at arbitrarily large step indices `i ≥ k`. -/
theorem lassoRun_visits_cycle_index {S A E : Type} {sys : FTS S A E} (L : Lasso sys)
    (idx : Nat) (hIdx : idx < L.cycleEdges.length) (k : Nat) :
    ∃ i, k ≤ i ∧
      (lassoRun L).state i = pathStateAt L.loopEntry L.cycleEdges idx ∧
      (lassoRun L).edge i = pathEdgeAt L.cycleEdges idx := by
  let q := (k + L.prefixEdges.length) / L.cycleEdges.length + 1
  let i := L.prefixEdges.length + q * L.cycleEdges.length + idx
  have hi_ge_pref : ¬ (i < L.prefixEdges.length) := by omega
  have hi_ge_k : k ≤ i := by
    have hmul : k + L.prefixEdges.length < q * L.cycleEdges.length := by
      have hdiv := Nat.div_add_mod (k + L.prefixEdges.length) L.cycleEdges.length
      have hmod := Nat.mod_lt (k + L.prefixEdges.length) L.cycleNonEmpty
      have hq : q * L.cycleEdges.length =
          ((k + L.prefixEdges.length) / L.cycleEdges.length) * L.cycleEdges.length + L.cycleEdges.length := by
        simp only [q, Nat.succ_mul]
      rw [Nat.mul_comm] at hdiv
      omega
    omega
  have hSub : i - L.prefixEdges.length = q * L.cycleEdges.length + idx := by omega
  have hMod : (i - L.prefixEdges.length) % L.cycleEdges.length = idx := by
    rw [hSub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hIdx]
  refine ⟨i, hi_ge_k, ?_, ?_⟩
  · simp only [lassoRun, lassoState, hi_ge_pref, ↓reduceIte, hMod]
  · simp only [lassoRun, lassoEdge, hi_ge_pref, ↓reduceIte, hMod]

/-- Soundness of cycle fairness: a fair lasso induces an admissible infinite run. -/
theorem lassoRun_admissible {S A E : Type} {sys : FTS S A E}
    (mode : FairnessMode) (fairActions : List A) (L : Lasso sys)
    (hFair : CycleFair mode fairActions L) :
    Admissible sys mode fairActions (lassoRun L) := by
  cases mode with
  | none => trivial
  | weak =>
    intro a ha ⟨k0, hCont⟩ k
    have hAllCycle : ∀ idx, idx < L.cycleEdges.length →
        actionEnabled sys a (pathStateAt L.loopEntry L.cycleEdges idx) := by
      intro idx hIdx
      rcases lassoRun_visits_cycle_index L idx hIdx k0 with ⟨i, hi, hSt, _⟩
      rw [← hSt]
      exact hCont i hi
    rcases hFair a ha hAllCycle with ⟨idx, hIdx, e, hEdge, hAct⟩
    rcases lassoRun_visits_cycle_index L idx hIdx k with ⟨i, hi, _, hEd⟩
    exact ⟨i, hi, e, by rw [hEd, hEdge], hAct⟩
  | strong =>
    intro a ha hInf k
    rcases hInf L.prefixEdges.length with ⟨i, hi, hEn⟩
    have hNotLt : ¬ (i < L.prefixEdges.length) := by omega
    have hSt : (lassoRun L).state i =
        pathStateAt L.loopEntry L.cycleEdges ((i - L.prefixEdges.length) % L.cycleEdges.length) := by
      simp only [lassoRun, lassoState, hNotLt, ↓reduceIte]
    rw [hSt] at hEn
    have hSomeCycle : ∃ idx, idx < L.cycleEdges.length ∧
        actionEnabled sys a (pathStateAt L.loopEntry L.cycleEdges idx) :=
      ⟨(i - L.prefixEdges.length) % L.cycleEdges.length, Nat.mod_lt _ L.cycleNonEmpty, hEn⟩
    rcases hFair a ha hSomeCycle with ⟨idx, hIdx, e, hEdge, hAct⟩
    rcases lassoRun_visits_cycle_index L idx hIdx k with ⟨j, hj, _, hEd⟩
    exact ⟨j, hj, e, by rw [hEd, hEdge], hAct⟩

/-- Soundness of lasso counterexamples for AF: a fair lasso avoiding `target` disproves `AF`. -/
theorem lasso_soundness_not_af {S A E : Type} (sys : FTS S A E)
    (mode : FairnessMode) (fairActions : List A) (target : S → Prop)
    (L : Lasso sys)
    (hFair : CycleFair mode fairActions L)
    (hAvPref : pathAvoids target sys.initial L.prefixEdges)
    (hAvCycle : pathAvoids target L.loopEntry L.cycleEdges) :
    ¬ AF sys mode fairActions target := by
  intro hAF
  rcases hAF (lassoRun L) (lassoRun_init L) (lassoRun_admissible mode fairActions L hFair) with ⟨i, hHit⟩
  simp only [lassoRun, lassoState] at hHit
  split at hHit
  · exact pathStateAt_avoids L.prefixEdges hAvPref i hHit
  · exact pathStateAt_avoids L.cycleEdges hAvCycle _ hHit

/-- Soundness of lasso counterexamples for LeadsTo: a fair lasso whose loop entry (or a suffix
starting at `triggerStep`) satisfies `p` and whose cycle avoids `q` disproves `LeadsTo p q`. -/
theorem lasso_soundness_not_leadsTo {S A E : Type} (sys : FTS S A E)
    (mode : FairnessMode) (fairActions : List A) (p q : S → Prop)
    (L : Lasso sys)
    (hFair : CycleFair mode fairActions L)
    (hTrig : p L.loopEntry)
    (hAvCycle : pathAvoids q L.loopEntry L.cycleEdges) :
    ¬ LeadsTo sys mode fairActions p q := by
  intro hLT
  have hAdm := lassoRun_admissible mode fairActions L hFair
  have hAtEntry : (lassoRun L).state L.prefixEdges.length = L.loopEntry := by
    simp only [lassoRun, lassoState, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.zero_mod, pathStateAt]
  have hP : p ((lassoRun L).state L.prefixEdges.length) := by rw [hAtEntry]; exact hTrig
  rcases hLT (lassoRun L) (lassoRun_init L) hAdm L.prefixEdges.length hP with ⟨j, hj, hQ⟩
  have hNotLt : ¬ (j < L.prefixEdges.length) := by omega
  simp only [lassoRun, lassoState, hNotLt, ↓reduceIte] at hQ
  exact pathStateAt_avoids L.cycleEdges hAvCycle _ hQ

/-- Finite-state ranking soundness for AF: if every non-target state transitions to either
`target` or a state with strictly smaller rank, then AF holds on every run. -/
theorem ranking_soundness_af {S A E : Type} (sys : FTS S A E)
    (mode : FairnessMode) (fairActions : List A) (target : S → Prop)
    (rank : S → Nat)
    (hDec : ∀ r : LabeledRun sys, r.state 0 = sys.initial → Admissible sys mode fairActions r →
      ∀ i, ¬ target (r.state i) → target (r.state (i + 1)) ∨ rank (r.state (i + 1)) < rank (r.state i)) :
    AF sys mode fairActions target := by
  intro r hInit hAdm
  suffices ∀ n i, rank (r.state i) ≤ n → ∃ j, target (r.state j) from
    this (rank (r.state 0)) 0 (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro i hLe
    by_cases hT : target (r.state i)
    · exact ⟨i, hT⟩
    · rcases hDec r hInit hAdm i hT with hNext | hLt
      · exact ⟨i + 1, hNext⟩
      · omega
  | succ m ih =>
    intro i hLe
    by_cases hT : target (r.state i)
    · exact ⟨i, hT⟩
    · rcases hDec r hInit hAdm i hT with hNext | hLt
      · exact ⟨i + 1, hNext⟩
      · exact ih (i + 1) (by omega)

/-- Counterexample A (32.R1/32.R4): EF holds while AF fails on the exact 3-state system
`pending -> done`, `pending -> retry`, `retry -> retry`, `done -> done`. -/
inductive CexAState where | pending | done | retry deriving DecidableEq, Repr

def cexASys : FTS CexAState String String := {
  states := [.pending, .done, .retry]
  initial := .pending
  edges := [
    { id := "e_done", fromState := .pending, toState := .done, action := "complete" },
    { id := "e_retry", fromState := .pending, toState := .retry, action := "retry" },
    { id := "e_loop", fromState := .retry, toState := .retry, action := "retry_loop" },
    { id := "e_stay", fromState := .done, toState := .done, action := "stay" }
  ]
}

theorem ef_does_not_imply_af :
    EF cexASys (· = .done) ∧ ¬ AF cexASys .none [] (· = .done) := by
  constructor
  · let eDone : Edge CexAState String String :=
      { id := "e_done", fromState := .pending, toState := .done, action := "complete" }
    let eStay : Edge CexAState String String :=
      { id := "e_stay", fromState := .done, toState := .done, action := "stay" }
    let r : LabeledRun cexASys := {
      state := fun i => if i = 0 then .pending else .done
      edge := fun i => if i = 0 then some eDone else some eStay
      validStep := fun i => by
        cases i with
        | zero => simp [cexASys, eDone]
        | succ m => simp [cexASys, eStay]
    }
    exact ⟨r, rfl, 1, rfl⟩
  · let eRetry : Edge CexAState String String :=
      { id := "e_retry", fromState := .pending, toState := .retry, action := "retry" }
    let eLoop : Edge CexAState String String :=
      { id := "e_loop", fromState := .retry, toState := .retry, action := "retry_loop" }
    let L : Lasso cexASys := {
      loopEntry := .retry
      prefixEdges := [eRetry]
      cycleEdges := [eLoop]
      cycleNonEmpty := by simp
      prefixValid := FinitePath.cons (by simp [cexASys, eRetry]) rfl rfl (FinitePath.nil CexAState.retry)
      cycleValid := FinitePath.cons (by simp [cexASys, eLoop]) rfl rfl (FinitePath.nil CexAState.retry)
    }
    exact lasso_soundness_not_af cexASys .none [] (· = .done) L trivial
      ⟨by decide, by change CexAState.retry ≠ CexAState.done; decide⟩
      ⟨by decide, by change CexAState.retry ≠ CexAState.done; decide⟩

/-- Finite-state pigeonhole principle: any sequence of `n + 1` elements in `Fin n` contains
a duplicate, establishing finite-state cycle detection termination. -/
theorem fin_list_pigeonhole :
    ∀ (n : Nat) (l : List (Fin n)), n < l.length → ¬ l.Nodup := by
  intro n
  induction n with
  | zero =>
    intro l hl
    cases l with
    | nil => simp at hl
    | cons x _ => exact Fin.elim0 x
  | succ m ih =>
    intro l hl hNodup
    let lastFin : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let l' : List (Fin m) := l.filterMap fun x =>
      if h : x.val < m then some (⟨x.val, h⟩ : Fin m) else none
    have hNodup' : l'.Nodup := by
      have hSub : ∀ (xs : List (Fin (m + 1))), xs.Nodup →
          (xs.filterMap fun x => if h : x.val < m then some (⟨x.val, h⟩ : Fin m) else none).Nodup := by
        intro xs hxs
        induction xs with
        | nil => exact List.nodup_nil
        | cons x rest ihx =>
          rcases List.nodup_cons.mp hxs with ⟨hNotMem, hRest⟩
          simp only [List.filterMap_cons]
          by_cases hlt : x.val < m
          · simp only [hlt, ↓reduceDIte]
            refine List.nodup_cons.mpr ⟨?_, ihx hRest⟩
            intro hMem
            rw [List.mem_filterMap] at hMem
            rcases hMem with ⟨y, hyMem, hyEq⟩
            by_cases hylt : y.val < m
            · simp only [hylt, ↓reduceDIte, Option.some.injEq] at hyEq
              have hEqFin : x = y := Fin.ext (congrArg Fin.val hyEq).symm
              exact hNotMem (hEqFin ▸ hyMem)
            · simp only [hylt, ↓reduceDIte] at hyEq
              contradiction
          · simp only [hlt, ↓reduceDIte]
            exact ihx hRest
      exact hSub l hNodup
    have hLen : l.length ≤ l'.length + 1 := by
      have hCount : ∀ (xs : List (Fin (m + 1))), xs.Nodup →
          xs.length ≤ (xs.filterMap fun x => if h : x.val < m then some (⟨x.val, h⟩ : Fin m) else none).length + 1 := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons x rest ihx =>
          rcases List.nodup_cons.mp hxs with ⟨hNotMem, hRest⟩
          simp only [List.filterMap_cons, List.length_cons]
          by_cases hlt : x.val < m
          · simp only [hlt, ↓reduceDIte, List.length_cons]
            have := ihx hRest
            omega
          · simp only [hlt, ↓reduceDIte]
            have hxLt : x.val < m + 1 := x.isLt
            have hxEq : x = lastFin := Fin.ext (show x.val = m by omega)
            have hAllLt : ∀ y ∈ rest, y.val < m := by
              intro y hy
              have hyLt : y.val < m + 1 := y.isLt
              have hne : y ≠ lastFin := fun h => hNotMem (hxEq ▸ h ▸ hy)
              have hneVal : y.val ≠ m := fun h => hne (Fin.ext h)
              omega
            have hSameLen : ∀ (ys : List (Fin (m + 1))), (∀ y ∈ ys, y.val < m) →
                (ys.filterMap fun y => if h : y.val < m then some (⟨y.val, h⟩ : Fin m) else none).length = ys.length := by
              intro ys hys
              induction ys with
              | nil => rfl
              | cons y ys' ihys =>
                simp only [List.filterMap_cons]
                have hy := hys y (List.mem_cons_self ..)
                simp only [hy, ↓reduceDIte, List.length_cons]
                exact congrArg Nat.succ (ihys fun z hz => hys z (List.mem_cons_of_mem _ hz))
            rw [hSameLen rest hAllLt]
            exact Nat.le_refl _
      exact hCount l hNodup
    exact ih l' (by omega) hNodup'

/-- Any infinite run over `Fin n` repeats a state within `n + 1` steps. -/
theorem finite_run_repeats (n : Nat) (f : Nat → Fin n) :
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  let l : List (Fin n) := (List.range (n + 1)).map f
  have hLen : n < l.length := by simp [l]
  have hNotNodup : ¬ l.Nodup := fin_list_pigeonhole n l hLen
  have hDup : ∃ a b, a < b ∧ b < l.length ∧ l[a]? = l[b]? := by
    -- Extract a duplicate index pair from ¬ l.Nodup
    have aux : ∀ (xs : List (Fin n)), ¬ xs.Nodup →
        ∃ a b, a < b ∧ b < xs.length ∧ xs[a]? = xs[b]? := by
      intro xs
      induction xs with
      | nil => intro h; exact absurd List.nodup_nil h
      | cons x rest ih =>
        intro hNot
        by_cases hMem : x ∈ rest
        · rcases List.mem_iff_getElem.mp hMem with ⟨k, hk, hEq⟩
          refine ⟨0, k + 1, Nat.zero_lt_succ k, Nat.succ_lt_succ hk, ?_⟩
          simp [List.getElem?_eq_getElem hk, hEq]
        · have hRestNot : ¬ rest.Nodup := fun hR => hNot (List.nodup_cons.mpr ⟨hMem, hR⟩)
          rcases ih hRestNot with ⟨a, b, hab, hb, hEq⟩
          exact ⟨a + 1, b + 1, Nat.succ_lt_succ hab, Nat.succ_lt_succ hb, hEq⟩
    exact aux l hNotNodup
  rcases hDup with ⟨i, j, hij, hjLen, hEq⟩
  have hjLe : j ≤ n := by simp [l] at hjLen; omega
  have hiLt : i < n + 1 := by omega
  have hjLt : j < n + 1 := by omega
  refine ⟨i, j, hij, hjLe, ?_⟩
  have hli : l[i]? = some (f i) := by simp [l, List.getElem?_map, List.getElem?_range hiLt]
  have hlj : l[j]? = some (f j) := by simp [l, List.getElem?_map, List.getElem?_range hjLt]
  rw [hli, hlj] at hEq
  injection hEq

end Rails.Liveness
