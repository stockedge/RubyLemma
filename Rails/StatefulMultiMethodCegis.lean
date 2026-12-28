import Std

/-!
W233: Cross-Method Stateful DB Transition CEGIS.

This module formalizes and proves core properties of cross-method stateful
database transition verification and Counterexample-Guided Inductive Synthesis
(CEGIS) over multi-method call sequences:

* Stateful account/escrow DB model (`AccountState` with `balance`, `reserved`,
  `status : active | frozen | closed`) and 7 multi-method operations
  (`deposit`, `reserve`, `capture`, `cancelReserve`, `withdraw`, `freeze`,
  `close`).
* Multi-method trace execution (`runSeq`) and version-space filtering over
  finite specification hypotheses (`traceConsistent`, `fitsTraces`,
  `versionSpace`), proved sound, complete, and monotone.
* Distinguishing call-sequence witness CEGIS: any distinguishing sequence
  separating two surviving hypotheses strictly shrinks the surviving version
  space for every possible oracle observation.
* Concrete length-3 distinguishing sequence theorem: Candidate A (`withdraw`
  checks total `balance >= amt`) vs Candidate B (`withdraw` checks available
  `balance - reserved >= amt`) agree on EVERY length-1 call from both
  `(balance=100, reserved=0)` and `(balance=0, reserved=0)`, yet are separated
  by the length-3 sequence `[deposit 100, reserve 60, withdraw 50]` from
  `(0, 0)`: Candidate A accepts it yielding `(balance=50, reserved=60)`
  (violating `reserved <= balance`), while Candidate B rejects it.
* State-machine invariant theorem: valid transitions under the sound spec
  preserve `0 <= reserved /\ reserved <= balance` across arbitrary call
  sequences and forbid `capture` (and all mutating ops) on `closed` accounts.
* Invalid transition refutation: buggy `capture` after `cancelReserve` is
  refuted by the minimal 4-op sequence
  `[deposit 100, reserve 60, cancelReserve 60, capture 60]`.
* Fail-closed non-normative boundary: budget exhaustion with at least two
  survivors or an opaque external callback yields `VerifyStatus.unknown`, and
  even a unique surviving hypothesis ALWAYS carries `normativeApproved = false`.

All syntax in this file is pure ASCII.
-/

namespace StatefulMultiMethodCegis

/-! ## Verification verdicts and stateful account DB model -/

inductive VerifyStatus where
  | checked
  | refuted
  | unknown
  deriving Repr, DecidableEq

inductive AccountStatus where
  | active
  | frozen
  | closed
  deriving Repr, DecidableEq

structure AccountState where
  balance : Int
  reserved : Int
  status : AccountStatus
  deriving Repr, DecidableEq

inductive Op where
  | deposit (amt : Int)
  | reserve (amt : Int)
  | capture (amt : Int)
  | cancelReserve (amt : Int)
  | withdraw (amt : Int)
  | freeze
  | close
  deriving Repr, DecidableEq

/-! ## Finite multi-method transition specification hypotheses -/

inductive WithdrawGuard where
  | checkTotalBalance
  | checkAvailableBalance
  deriving Repr, DecidableEq

inductive CaptureGuard where
  | checkReservedOnly
  | allowAfterCancelBuggy
  deriving Repr, DecidableEq

inductive CloseGuard where
  | requireZeroReserved
  | allowNonZeroReserved
  deriving Repr, DecidableEq

structure TransitionSpec where
  withdrawGuard : WithdrawGuard
  captureGuard : CaptureGuard
  closeGuard : CloseGuard
  deriving Repr, DecidableEq

/-- Canonical sound multi-method specification. -/
def soundSpec : TransitionSpec := {
  withdrawGuard := WithdrawGuard.checkAvailableBalance
  captureGuard := CaptureGuard.checkReservedOnly
  closeGuard := CloseGuard.requireZeroReserved
}

/-- Candidate A: buggy `withdraw` checking total `balance >= amt`. -/
def candidateA : TransitionSpec := {
  withdrawGuard := WithdrawGuard.checkTotalBalance
  captureGuard := CaptureGuard.checkReservedOnly
  closeGuard := CloseGuard.requireZeroReserved
}

/-- Candidate B: sound `withdraw` checking available `balance - reserved >= amt`. -/
def candidateB : TransitionSpec := soundSpec

/-- Candidate A2: total-balance withdraw and permissive close. -/
def candidateATotalAnyClose : TransitionSpec := {
  withdrawGuard := WithdrawGuard.checkTotalBalance
  captureGuard := CaptureGuard.checkReservedOnly
  closeGuard := CloseGuard.allowNonZeroReserved
}

/-- Candidate B2: available-balance withdraw and permissive close. -/
def candidateBAvailableAnyClose : TransitionSpec := {
  withdrawGuard := WithdrawGuard.checkAvailableBalance
  captureGuard := CaptureGuard.checkReservedOnly
  closeGuard := CloseGuard.allowNonZeroReserved
}

/-- Buggy capture implementation that ignores `reserved >= amt` after cancel. -/
def buggyCaptureSpec : TransitionSpec := {
  withdrawGuard := WithdrawGuard.checkAvailableBalance
  captureGuard := CaptureGuard.allowAfterCancelBuggy
  closeGuard := CloseGuard.requireZeroReserved
}

/-- Standard 4-candidate CEGIS hypothesis space. -/
def standardCandidates : List TransitionSpec :=
  [candidateB, candidateA, candidateBAvailableAnyClose, candidateATotalAnyClose]

/-- Account balance and reservation invariant. -/
def stateInvariant (st : AccountState) : Prop :=
  0 <= st.reserved /\ st.reserved <= st.balance

/-- Single-step transition semantics parameterized by `TransitionSpec`. -/
def stepSpec (spec : TransitionSpec) (st : AccountState) (op : Op) : Option AccountState :=
  match op with
  | Op.deposit amt =>
      if st.status == AccountStatus.active && decide (amt > 0) then
        some { st with balance := st.balance + amt }
      else
        none
  | Op.reserve amt =>
      if st.status == AccountStatus.active && decide (amt > 0) &&
         decide (st.balance - st.reserved >= amt) then
        some { st with reserved := st.reserved + amt }
      else
        none
  | Op.capture amt =>
      if st.status == AccountStatus.active && decide (amt > 0) then
        match spec.captureGuard with
        | CaptureGuard.checkReservedOnly =>
            if decide (st.reserved >= amt) && decide (st.balance >= amt) then
              some { st with balance := st.balance - amt, reserved := st.reserved - amt }
            else
              none
        | CaptureGuard.allowAfterCancelBuggy =>
            if decide (st.balance >= amt) then
              let newReserved := if decide (st.reserved >= amt) then st.reserved - amt else 0
              some { st with balance := st.balance - amt, reserved := newReserved }
            else
              none
      else
        none
  | Op.cancelReserve amt =>
      if st.status == AccountStatus.active && decide (amt > 0) &&
         decide (st.reserved >= amt) then
        some { st with reserved := st.reserved - amt }
      else
        none
  | Op.withdraw amt =>
      if st.status == AccountStatus.active && decide (amt > 0) then
        match spec.withdrawGuard with
        | WithdrawGuard.checkAvailableBalance =>
            if decide (st.balance - st.reserved >= amt) then
              some { st with balance := st.balance - amt }
            else
              none
        | WithdrawGuard.checkTotalBalance =>
            if decide (st.balance >= amt) then
              some { st with balance := st.balance - amt }
            else
              none
      else
        none
  | Op.freeze =>
      if st.status == AccountStatus.active then
        some { st with status := AccountStatus.frozen }
      else
        none
  | Op.close =>
      if st.status != AccountStatus.closed then
        match spec.closeGuard with
        | CloseGuard.requireZeroReserved =>
            if decide (st.reserved = 0) then
              some { st with status := AccountStatus.closed }
            else
              none
        | CloseGuard.allowNonZeroReserved =>
            some { st with status := AccountStatus.closed }
      else
        none

/-- Multi-method call-sequence execution starting from `st`. -/
def runSeq (spec : TransitionSpec) (st : AccountState) : List Op -> Option AccountState
  | [] => some st
  | op :: rest =>
      match stepSpec spec st op with
      | some st' => runSeq spec st' rest
      | none => none

/-! ## Trace observations and version space -/

structure TraceObs where
  init : AccountState
  ops : List Op
  observed : Option AccountState
  deriving Repr, DecidableEq

/-- A hypothesis is consistent with a single trace observation iff its executed
outcome equals the observed outcome. -/
def traceConsistent (spec : TransitionSpec) (obs : TraceObs) : Bool :=
  runSeq spec obs.init obs.ops == obs.observed

/-- A hypothesis fits a list of trace observations iff it is consistent with all of them. -/
def fitsTraces (spec : TransitionSpec) (traces : List TraceObs) : Bool :=
  traces.all (traceConsistent spec)

/-- Surviving version space of candidate specifications consistent with `traces`. -/
def versionSpace (candidates : List TransitionSpec) (traces : List TraceObs) : List TransitionSpec :=
  candidates.filter (fun spec => fitsTraces spec traces)

private theorem traceConsistent_eq_true_iff (spec : TransitionSpec) (obs : TraceObs) :
    traceConsistent spec obs = true <-> runSeq spec obs.init obs.ops = obs.observed := by
  unfold traceConsistent
  exact beq_iff_eq

private theorem fitsTraces_eq_true_iff (spec : TransitionSpec) (traces : List TraceObs) :
    fitsTraces spec traces = true <->
      forall obs : TraceObs, List.Mem obs traces ->
        runSeq spec obs.init obs.ops = obs.observed := by
  unfold fitsTraces
  constructor
  case mp =>
    intro hall obs hmem
    have hcons : traceConsistent spec obs = true := List.all_eq_true.mp hall obs hmem
    exact (traceConsistent_eq_true_iff spec obs).mp hcons
  case mpr =>
    intro hall
    apply List.all_eq_true.mpr
    intro obs hmem
    exact (traceConsistent_eq_true_iff spec obs).mpr (hall obs hmem)

private theorem fitsTraces_append_singleton (spec : TransitionSpec) (traces : List TraceObs)
    (obs : TraceObs) :
    fitsTraces spec (traces ++ [obs]) = (fitsTraces spec traces && traceConsistent spec obs) := by
  unfold fitsTraces
  simp [List.all_append]

private theorem versionSpace_append_singleton (candidates : List TransitionSpec)
    (traces : List TraceObs) (obs : TraceObs) :
    versionSpace candidates (traces ++ [obs]) =
      (versionSpace candidates traces).filter (fun spec => traceConsistent spec obs) := by
  unfold versionSpace
  induction candidates with
  | nil => rfl
  | cons hd tl ih =>
      dsimp only [List.filter]
      rw [fitsTraces_append_singleton]
      cases hf : fitsTraces hd traces with
      | false =>
          dsimp only [Bool.false_and]
          exact ih
      | true =>
          dsimp only [Bool.true_and]
          cases hc : traceConsistent hd obs with
          | false =>
              dsimp only [List.filter]
              rw [hc]
              exact ih
          | true =>
              dsimp only [List.filter]
              rw [hc]
              exact congrArg (List.cons hd) ih

/-- Theorem 1: `versionSpace` is sound, complete, and monotone with respect to
trace observations. -/
theorem trace_version_space_sound_and_complete
    (candidates : List TransitionSpec) (traces : List TraceObs) (spec : TransitionSpec) :
    (List.Mem spec (versionSpace candidates traces) <->
      List.Mem spec candidates /\
      forall obs : TraceObs, List.Mem obs traces ->
        runSeq spec obs.init obs.ops = obs.observed) /\
    (forall newObs : TraceObs,
      List.Mem spec (versionSpace candidates (traces ++ [newObs])) ->
      List.Mem spec (versionSpace candidates traces)) := by
  constructor
  case left =>
    unfold versionSpace
    constructor
    case mp =>
      intro hmem
      have hpair := List.mem_filter.mp hmem
      exact And.intro hpair.1 ((fitsTraces_eq_true_iff spec traces).mp hpair.2)
    case mpr =>
      intro hpair
      exact List.mem_filter.mpr (And.intro hpair.1 ((fitsTraces_eq_true_iff spec traces).mpr hpair.2))
  case right =>
    intro newObs hmem
    rw [versionSpace_append_singleton] at hmem
    exact (List.mem_filter.mp hmem).1

/-! ## Distinguishing call-sequence witness CEGIS shrinkage -/

private theorem filter_length_lt_of_false {alpha : Type} (xs : List alpha) (p : alpha -> Bool)
    (x : alpha) (hmem : List.Mem x xs) (hfalse : p x = false) :
    (xs.filter p).length < xs.length := by
  induction xs with
  | nil =>
      cases hmem
  | cons hd tl ih =>
      cases hmem with
      | head =>
          dsimp only [List.filter]
          rw [hfalse]
          dsimp only
          simp only [List.length_cons]
          have hle : (tl.filter p).length <= tl.length := List.length_filter_le p tl
          omega
      | tail _ htl =>
          have hlt := ih htl
          dsimp only [List.filter]
          cases hp : p hd with
          | false =>
              dsimp only
              simp only [List.length_cons]
              omega
          | true =>
              dsimp only
              simp only [List.length_cons]
              omega

/-- Theorem 2: If two surviving hypotheses disagree on a distinguishing call
sequence `(init, seq)`, then for EVERY possible oracle observation `obsOut`,
appending that observation eliminates at least one of the two hypotheses and
strictly shrinks the surviving version space. -/
theorem distinguishing_sequence_witness_strictly_shrinks
    (candidates : List TransitionSpec) (traces : List TraceObs)
    (h1 h2 : TransitionSpec) (init : AccountState) (seq : List Op)
    (obsOut : Option AccountState)
    (hm1 : List.Mem h1 (versionSpace candidates traces))
    (hm2 : List.Mem h2 (versionSpace candidates traces))
    (hdiff : runSeq h1 init seq != runSeq h2 init seq) :
    let newObs : TraceObs := { init := init, ops := seq, observed := obsOut }
    (versionSpace candidates (traces ++ [newObs])).length <
      (versionSpace candidates traces).length /\
    (Not (List.Mem h1 (versionSpace candidates (traces ++ [newObs]))) \/
     Not (List.Mem h2 (versionSpace candidates (traces ++ [newObs])))) := by
  dsimp only
  let newObs : TraceObs := { init := init, ops := seq, observed := obsOut }
  have hneq : runSeq h1 init seq != runSeq h2 init seq := hdiff
  cases hc1 : traceConsistent h1 newObs with
  | false =>
      have hshrink :
          ((versionSpace candidates traces).filter (fun s => traceConsistent s newObs)).length <
            (versionSpace candidates traces).length :=
        filter_length_lt_of_false (versionSpace candidates traces)
          (fun s => traceConsistent s newObs) h1 hm1 hc1
      rw [versionSpace_append_singleton]
      constructor
      case left => exact hshrink
      case right =>
        apply Or.inl
        intro hmem1
        have htrue : traceConsistent h1 newObs = true := (List.mem_filter.mp hmem1).2
        rw [hc1] at htrue
        cases htrue
  | true =>
      have heq1 : runSeq h1 init seq = obsOut := (traceConsistent_eq_true_iff h1 newObs).mp hc1
      have hc2 : traceConsistent h2 newObs = false := by
        cases hcase : traceConsistent h2 newObs with
        | false => rfl
        | true =>
            have heq2 : runSeq h2 init seq = obsOut :=
              (traceConsistent_eq_true_iff h2 newObs).mp hcase
            have hsame : runSeq h1 init seq = runSeq h2 init seq := Eq.trans heq1 heq2.symm
            simp [hsame] at hneq
      have hshrink :
          ((versionSpace candidates traces).filter (fun s => traceConsistent s newObs)).length <
            (versionSpace candidates traces).length :=
        filter_length_lt_of_false (versionSpace candidates traces)
          (fun s => traceConsistent s newObs) h2 hm2 hc2
      rw [versionSpace_append_singleton]
      constructor
      case left => exact hshrink
      case right =>
        apply Or.inr
        intro hmem2
        have htrue : traceConsistent h2 newObs = true := (List.mem_filter.mp hmem2).2
        rw [hc2] at htrue
        cases htrue

/-! ## Concrete length-3 distinguishing sequence theorem -/

def initAccount100 : AccountState :=
  { balance := 100, reserved := 0, status := AccountStatus.active }

def initAccountZero : AccountState :=
  { balance := 0, reserved := 0, status := AccountStatus.active }

def distinguishingSeq3 : List Op :=
  [Op.deposit 100, Op.reserve 60, Op.withdraw 50]

def closeDistinguishingSeq3 : List Op :=
  [Op.deposit 100, Op.reserve 60, Op.close]

private theorem candidateA_vs_candidateB_zero_reserved (bal : Int) (stStatus : AccountStatus)
    (op : Op) :
    runSeq candidateA { balance := bal, reserved := 0, status := stStatus } [op] =
      runSeq candidateB { balance := bal, reserved := 0, status := stStatus } [op] := by
  cases op with
  | deposit amt =>
      rfl
  | reserve amt =>
      rfl
  | capture amt =>
      rfl
  | cancelReserve amt =>
      rfl
  | withdraw amt =>
      simp [runSeq, stepSpec, candidateA, candidateB, soundSpec]
  | freeze =>
      rfl
  | close =>
      rfl

/-- Theorem 3: Candidate A (`withdraw` checks total `balance >= amt`) and
Candidate B (`withdraw` checks available `balance - reserved >= amt`) agree on
EVERY length-1 call from `(balance=100, reserved=0)` and from
`(balance=0, reserved=0)`, yet are separated by the length-3 sequence
`[deposit 100, reserve 60, withdraw 50]` from `(0, 0)`: Candidate A accepts it
producing `(balance=50, reserved=60)` (violating `reserved <= balance`), while
Candidate B rejects it and uniquely survives. -/
theorem available_vs_total_balance_length3_sequence_distinguishes :
    (forall op : Op,
      runSeq candidateA initAccount100 [op] = runSeq candidateB initAccount100 [op]) /\
    (forall op : Op,
      runSeq candidateA initAccountZero [op] = runSeq candidateB initAccountZero [op]) /\
    distinguishingSeq3.length = 3 /\
    runSeq candidateA initAccountZero distinguishingSeq3 =
      some { balance := 50, reserved := 60, status := AccountStatus.active } /\
    Not (stateInvariant { balance := 50, reserved := 60, status := AccountStatus.active }) /\
    runSeq candidateB initAccountZero distinguishingSeq3 = none /\
    versionSpace [candidateA, candidateB]
      [{ init := initAccountZero, ops := distinguishingSeq3, observed := none }] = [candidateB] := by
  have hlen1_100 : forall op : Op,
      runSeq candidateA initAccount100 [op] = runSeq candidateB initAccount100 [op] := by
    intro op
    exact candidateA_vs_candidateB_zero_reserved 100 AccountStatus.active op
  have hlen1_0 : forall op : Op,
      runSeq candidateA initAccountZero [op] = runSeq candidateB initAccountZero [op] := by
    intro op
    exact candidateA_vs_candidateB_zero_reserved 0 AccountStatus.active op
  have hlen3 : distinguishingSeq3.length = 3 := rfl
  have hA : runSeq candidateA initAccountZero distinguishingSeq3 =
      some { balance := 50, reserved := 60, status := AccountStatus.active } := rfl
  have hviol : Not (stateInvariant { balance := 50, reserved := 60, status := AccountStatus.active }) := by
    unfold stateInvariant
    dsimp only
    omega
  have hB : runSeq candidateB initAccountZero distinguishingSeq3 = none := rfl
  have hvs : versionSpace [candidateA, candidateB]
      [{ init := initAccountZero, ops := distinguishingSeq3, observed := none }] = [candidateB] := rfl
  exact And.intro hlen1_100
    (And.intro hlen1_0
      (And.intro hlen3
        (And.intro hA
          (And.intro hviol
            (And.intro hB hvs)))))

/-! ## State-machine invariant preservation under valid transitions -/

private theorem stepSpec_soundSpec_preserves_invariant (st st' : AccountState) (op : Op)
    (hinv : stateInvariant st) (hstep : stepSpec soundSpec st op = some st') :
    stateInvariant st' := by
  unfold stateInvariant at hinv |-
  cases op with
  | deposit amt =>
      simp only [stepSpec] at hstep
      split at hstep
      case isTrue hcond =>
        cases hstep
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        dsimp only
        omega
      case isFalse =>
        cases hstep
  | reserve amt =>
      simp only [stepSpec] at hstep
      split at hstep
      case isTrue hcond =>
        cases hstep
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        dsimp only
        omega
      case isFalse =>
        cases hstep
  | capture amt =>
      simp only [stepSpec, soundSpec] at hstep
      split at hstep
      case isTrue hcond1 =>
        split at hstep
        case isTrue hcond2 =>
          cases hstep
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond1 hcond2
          dsimp only
          omega
        case isFalse =>
          cases hstep
      case isFalse =>
        cases hstep
  | cancelReserve amt =>
      simp only [stepSpec] at hstep
      split at hstep
      case isTrue hcond =>
        cases hstep
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        dsimp only
        omega
      case isFalse =>
        cases hstep
  | withdraw amt =>
      simp only [stepSpec, soundSpec] at hstep
      split at hstep
      case isTrue hcond1 =>
        split at hstep
        case isTrue hcond2 =>
          cases hstep
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond1 hcond2
          dsimp only
          omega
        case isFalse =>
          cases hstep
      case isFalse =>
        cases hstep
  | freeze =>
      simp only [stepSpec] at hstep
      split at hstep
      case isTrue =>
        cases hstep
        exact hinv
      case isFalse =>
        cases hstep
  | close =>
      simp only [stepSpec, soundSpec] at hstep
      split at hstep
      case isTrue =>
        split at hstep
        case isTrue =>
          cases hstep
          exact hinv
        case isFalse =>
          cases hstep
      case isFalse =>
        cases hstep

/-- Theorem 4: Every valid multi-method sequence under `soundSpec` preserves
`0 <= reserved /\ reserved <= balance`, and `closed` accounts forbid `capture`
(and every other operation). -/
theorem state_machine_invariant_preserved_across_valid_transitions :
    (forall (st st' : AccountState) (ops : List Op),
      stateInvariant st ->
      runSeq soundSpec st ops = some st' ->
      stateInvariant st') /\
    (forall (st : AccountState) (amt : Int),
      st.status = AccountStatus.closed ->
      stepSpec soundSpec st (Op.capture amt) = none) /\
    (forall (st : AccountState) (op : Op),
      st.status = AccountStatus.closed ->
      stepSpec soundSpec st op = none) := by
  have hpres : forall (st st' : AccountState) (ops : List Op),
      stateInvariant st ->
      runSeq soundSpec st ops = some st' ->
      stateInvariant st' := by
    intro st st' ops hinv hrun
    induction ops generalizing st with
    | nil =>
        simp [runSeq] at hrun
        cases hrun
        exact hinv
    | cons op rest ih =>
        simp only [runSeq] at hrun
        cases hstep : stepSpec soundSpec st op with
        | none =>
            simp [hstep] at hrun
        | some stMid =>
            simp [hstep] at hrun
            have hmid := stepSpec_soundSpec_preserves_invariant st stMid op hinv hstep
            exact ih stMid hmid hrun
  have hclosedAny : forall (st : AccountState) (op : Op),
      st.status = AccountStatus.closed ->
      stepSpec soundSpec st op = none := by
    intro st op hclosed
    cases op <;> simp [stepSpec, hclosed]
  have hclosedCap : forall (st : AccountState) (amt : Int),
      st.status = AccountStatus.closed ->
      stepSpec soundSpec st (Op.capture amt) = none := by
    intro st amt hclosed
    exact hclosedAny st (Op.capture amt) hclosed
  exact And.intro hpres (And.intro hclosedCap hclosedAny)

/-! ## Invalid transition: capture after cancelReserve refuted -/

def captureAfterCancelSeq : List Op :=
  [Op.deposit 100, Op.reserve 60, Op.cancelReserve 60, Op.capture 60]

/-- Classifies a candidate implementation against `soundSpec` on a call sequence. -/
def classifyAgainstSoundSpec (impl : TransitionSpec) (init : AccountState) (seq : List Op) :
    VerifyStatus :=
  if runSeq impl init seq == runSeq soundSpec init seq then
    VerifyStatus.checked
  else
    VerifyStatus.refuted

/-- Theorem 5: Under `soundSpec`, `capture` is always rejected whenever
`reserved = 0` (including immediately after `cancelReserve`), whereas
`buggyCaptureSpec` erroneously accepts `[deposit 100, reserve 60, cancelReserve 60, capture 60]`
and is classified as `VerifyStatus.refuted`. -/
theorem invalid_transition_capture_after_cancel_refuted :
    (forall (st : AccountState) (amt : Int),
      st.reserved = 0 ->
      stepSpec soundSpec st (Op.capture amt) = none) /\
    runSeq soundSpec initAccountZero captureAfterCancelSeq = none /\
    runSeq buggyCaptureSpec initAccountZero captureAfterCancelSeq =
      some { balance := 40, reserved := 0, status := AccountStatus.active } /\
    classifyAgainstSoundSpec buggyCaptureSpec initAccountZero captureAfterCancelSeq =
      VerifyStatus.refuted /\
    classifyAgainstSoundSpec candidateA initAccountZero distinguishingSeq3 =
      VerifyStatus.refuted := by
  have hzero : forall (st : AccountState) (amt : Int),
      st.reserved = 0 ->
      stepSpec soundSpec st (Op.capture amt) = none := by
    intro st amt hres
    simp only [stepSpec, soundSpec, hres]
    split
    case isTrue hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hnot : Not (0 >= amt) := by omega
      simp [hnot]
    case isFalse =>
      rfl
  have hsound : runSeq soundSpec initAccountZero captureAfterCancelSeq = none := rfl
  have hbuggy : runSeq buggyCaptureSpec initAccountZero captureAfterCancelSeq =
      some { balance := 40, reserved := 0, status := AccountStatus.active } := rfl
  have href1 : classifyAgainstSoundSpec buggyCaptureSpec initAccountZero captureAfterCancelSeq =
      VerifyStatus.refuted := rfl
  have href2 : classifyAgainstSoundSpec candidateA initAccountZero distinguishingSeq3 =
      VerifyStatus.refuted := rfl
  exact And.intro hzero (And.intro hsound (And.intro hbuggy (And.intro href1 href2)))

/-! ## Fail-closed budget exhaustion and opaque external callback boundary -/

structure CegisBoundaryInput where
  survivorCount : Nat
  budgetRemaining : Nat
  hasOpaqueExternalCallback : Bool
  hasInvariantViolation : Bool
  deriving Repr, DecidableEq

structure CegisVerdict where
  status : VerifyStatus
  normativeApproved : Bool
  deriving Repr, DecidableEq

/-- Fail-closed CEGIS boundary evaluator. Never marks `normativeApproved = true`. -/
def evaluateCegisBoundary (inp : CegisBoundaryInput) : CegisVerdict :=
  if inp.hasOpaqueExternalCallback then
    { status := VerifyStatus.unknown, normativeApproved := false }
  else if inp.hasInvariantViolation then
    { status := VerifyStatus.refuted, normativeApproved := false }
  else if inp.survivorCount == 1 then
    { status := VerifyStatus.checked, normativeApproved := false }
  else
    { status := VerifyStatus.unknown, normativeApproved := false }

/-- Theorem 6: Budget exhaustion with at least two survivors or an opaque
external callback fails closed to `VerifyStatus.unknown`, and EVERY verdict
(including a unique surviving hypothesis) carries `normativeApproved = false`. -/
theorem budget_exhausted_or_opaque_callback_fails_closed_non_normative
    (inp : CegisBoundaryInput) :
    (evaluateCegisBoundary inp).normativeApproved = false /\
    (inp.hasOpaqueExternalCallback = true ->
      (evaluateCegisBoundary inp).status = VerifyStatus.unknown) /\
    (inp.hasOpaqueExternalCallback = false ->
      inp.hasInvariantViolation = false ->
      inp.budgetRemaining = 0 ->
      inp.survivorCount >= 2 ->
      (evaluateCegisBoundary inp).status = VerifyStatus.unknown) /\
    (inp.hasOpaqueExternalCallback = false ->
      inp.hasInvariantViolation = false ->
      inp.survivorCount = 1 ->
      evaluateCegisBoundary inp =
        { status := VerifyStatus.checked, normativeApproved := false }) := by
  constructor
  case left =>
    unfold evaluateCegisBoundary
    cases inp.hasOpaqueExternalCallback <;>
      cases inp.hasInvariantViolation <;>
      cases (inp.survivorCount == 1) <;>
      rfl
  case right =>
    constructor
    case left =>
      intro hopaque
      simp [evaluateCegisBoundary, hopaque]
    case right =>
      constructor
      case left =>
        intro hopaque hviol _hbud hsurv
        have hne1 : (inp.survivorCount == 1) = false := by
          simp only [beq_eq_false_iff_ne]
          omega
        simp [evaluateCegisBoundary, hopaque, hviol, hne1]
      case right =>
        intro hopaque hviol hsurv
        simp [evaluateCegisBoundary, hopaque, hviol, hsurv]

end StatefulMultiMethodCegis
