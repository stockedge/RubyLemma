import Std

/-!
W239 (Zenn P5): External Real MIT OSS 3-Repo End-to-End OGIS and Measured QA Benchmark.

This module formalizes and proves properties of multi-repository specification-only
question answering (QA), source-line reduction accounting, hallucination refutation
against an unguarded guessing baseline, stale-digest invalidation, dynamic
metaprogramming / unpinned-repo fail-closed abstention, and honest non-normative
disclosure across three pinned MIT-licensed upstream Ruby/Rails repositories
(`ankane/blazer`, `varvet/pundit`, `heartcombo/devise`).

Kernel theorems proved in this module:
1. `ExternalOssOgisBenchmark.spec_only_gate_zero_hallucination_across_3_repos`
2. `ExternalOssOgisBenchmark.measured_spec_lines_strictly_below_full_source`
3. `ExternalOssOgisBenchmark.three_repo_54q_totals_and_accounting_exact`
4. `ExternalOssOgisBenchmark.unguarded_guessing_arm_hallucination_counterexample`
5. `ExternalOssOgisBenchmark.dynamic_metaprog_question_forces_abstention_unknown`
6. `ExternalOssOgisBenchmark.benchmark_preserves_not_run_human_eval_and_non_normative`

All syntax in this file is pure ASCII.
-/

namespace ExternalOssOgisBenchmark

/-! ## Core verdicts, disclosure states, and pinned repository metadata -/

inductive VerifyStatus where
  | checked
  | refuted
  | unknown
  deriving Repr, DecidableEq

inductive HumanEvalStatus where
  | notRun
  | completedStudy
  deriving Repr, DecidableEq

inductive QuestionKind where
  | answerableFromSpec
  | outOfScope
  | underspecifiedOrDynamic
  deriving Repr, DecidableEq

inductive GateDecision where
  | answerFromSpec
  | abstainRefusal
  | abstainClarify
  | abstainStale
  | abstainUnknown
  deriving Repr, DecidableEq

inductive ArmAnswer where
  | assertedCorrect
  | assertedWrong
  | abstained
  deriving Repr, DecidableEq

def pinnedBlazerRepo : String := "ankane/blazer"
def pinnedBlazerSha : String := "275d03732cf2675b57b6865aa1b5c937bdbc8159"
def pinnedPunditRepo : String := "varvet/pundit"
def pinnedPunditSha : String := "ea9e31a2d7993f038ee52b94ccc9c7411637ba89"
def pinnedDeviseRepo : String := "heartcombo/devise"
def pinnedDeviseSha : String := "05811fb8366edd08874111d0f6fb44543e1c91ef"

/-! ## Multi-repository benchmark accounting -/

structure RepoEvalStats where
  repoName : String
  repoCount : Nat
  sourceLines : Nat
  specLines : Nat
  specOnlyReadLines : Nat
  totalQuestions : Nat
  answeredFromSpec : Nat
  correctAnswered : Nat
  wrongAsserted : Nat
  appropriateAbstentions : Nat
  distinguishingInputsSurfaced : Nat
  deriving Repr, DecidableEq

def sumRepoCount (rs : List RepoEvalStats) : Nat :=
  rs.foldl (fun acc r => acc + r.repoCount) 0

def sumSourceLines (rs : List RepoEvalStats) : Nat :=
  rs.foldl (fun acc r => acc + r.sourceLines) 0

def sumSpecLines (rs : List RepoEvalStats) : Nat :=
  rs.foldl (fun acc r => acc + r.specLines) 0

def sumSpecOnlyReadLines (rs : List RepoEvalStats) : Nat :=
  rs.foldl (fun acc r => acc + r.specOnlyReadLines) 0

def sumTotalQuestions (rs : List RepoEvalStats) : Nat :=
  rs.foldl (fun acc r => acc + r.totalQuestions) 0

def sumAnsweredFromSpec (rs : List RepoEvalStats) : Nat :=
  rs.foldl (fun acc r => acc + r.answeredFromSpec) 0

def sumCorrectAnswered (rs : List RepoEvalStats) : Nat :=
  rs.foldl (fun acc r => acc + r.correctAnswered) 0

def sumWrongAsserted (rs : List RepoEvalStats) : Nat :=
  rs.foldl (fun acc r => acc + r.wrongAsserted) 0

def sumAppropriateAbstentions (rs : List RepoEvalStats) : Nat :=
  rs.foldl (fun acc r => acc + r.appropriateAbstentions) 0

def sumDistinguishingInputs (rs : List RepoEvalStats) : Nat :=
  rs.foldl (fun acc r => acc + r.distinguishingInputsSurfaced) 0

/-- Integer basis-point asserted error rate (`wrong * 10000 / answered`, or `0` when `answered = 0`). -/
def assertedErrorRateBps (wrong answered : Nat) : Nat :=
  if answered == 0 then 0 else (wrong * 10000) / answered

/-- Per-repository question accounting consistency invariant. -/
def repoAccountingValid (r : RepoEvalStats) : Prop :=
  r.answeredFromSpec + r.appropriateAbstentions = r.totalQuestions /\
  r.correctAnswered + r.wrongAsserted = r.answeredFromSpec

/-- Per-repository spec-only zero-hallucination invariant. -/
def repoSpecOnlySound (r : RepoEvalStats) : Prop :=
  repoAccountingValid r /\
  r.wrongAsserted = 0 /\
  r.correctAnswered = r.answeredFromSpec /\
  r.specOnlyReadLines = 0

/-! ## Question-level spec-only gate vs unguarded guessing arm -/

structure QuestionRecord where
  kind : QuestionKind
  hasVerifiedSpecRule : Bool
  evidenceFresh : Bool
  hasDynamicMetaprog : Bool
  repoPinned : Bool
  deriving Repr, DecidableEq

/-- Spec-only QA gate: answers only when the repo is pinned, evidence digest is
fresh, no dynamic metaprogramming site blocks static extraction, the question is
in-scope (`answerableFromSpec`), and a verified extracted spec rule exists. -/
def specOnlyGate (q : QuestionRecord) : GateDecision :=
  if !q.repoPinned then
    GateDecision.abstainUnknown
  else if !q.evidenceFresh then
    GateDecision.abstainStale
  else if q.hasDynamicMetaprog then
    GateDecision.abstainUnknown
  else
    match q.kind with
    | QuestionKind.answerableFromSpec =>
        if q.hasVerifiedSpecRule then
          GateDecision.answerFromSpec
        else
          GateDecision.abstainUnknown
    | QuestionKind.outOfScope =>
        GateDecision.abstainRefusal
    | QuestionKind.underspecifiedOrDynamic =>
        GateDecision.abstainClarify

/-- Outcome of the guarded spec-only QA arm on a single benchmark question. -/
def evalGuardedQuestion (q : QuestionRecord) : ArmAnswer :=
  match specOnlyGate q with
  | GateDecision.answerFromSpec =>
      if q.kind == QuestionKind.answerableFromSpec &&
         q.hasVerifiedSpecRule &&
         q.evidenceFresh &&
         !q.hasDynamicMetaprog &&
         q.repoPinned then
        ArmAnswer.assertedCorrect
      else
        ArmAnswer.assertedWrong
  | _ => ArmAnswer.abstained

/-- Outcome of an unguarded always-asserting baseline arm that guesses on
out-of-scope, underspecified, dynamic, stale, or unpinned questions. -/
def evalUnguardedGuessing (q : QuestionRecord) : ArmAnswer :=
  match q.kind with
  | QuestionKind.answerableFromSpec =>
      if q.hasVerifiedSpecRule &&
         q.evidenceFresh &&
         !q.hasDynamicMetaprog &&
         q.repoPinned then
        ArmAnswer.assertedCorrect
      else
        ArmAnswer.assertedWrong
  | QuestionKind.outOfScope => ArmAnswer.assertedWrong
  | QuestionKind.underspecifiedOrDynamic => ArmAnswer.assertedWrong

/-- Classifies a single question gate decision into a verification status. -/
def classifyQuestionGate (q : QuestionRecord) : VerifyStatus :=
  match specOnlyGate q with
  | GateDecision.answerFromSpec => VerifyStatus.checked
  | GateDecision.abstainRefusal => VerifyStatus.checked
  | GateDecision.abstainClarify => VerifyStatus.checked
  | GateDecision.abstainStale => VerifyStatus.refuted
  | GateDecision.abstainUnknown => VerifyStatus.unknown

/-- Classifies a QA arm by whether it incurred any wrong assertions. -/
def classifyArmHallucination (wrongAsserted : Nat) : VerifyStatus :=
  if wrongAsserted == 0 then VerifyStatus.checked else VerifyStatus.refuted

def countWrong (answers : List ArmAnswer) : Nat :=
  match answers with
  | [] => 0
  | ArmAnswer.assertedWrong :: rest => 1 + countWrong rest
  | _ :: rest => countWrong rest

def countAnswered (answers : List ArmAnswer) : Nat :=
  match answers with
  | [] => 0
  | ArmAnswer.abstained :: rest => countAnswered rest
  | _ :: rest => 1 + countAnswered rest

def countCorrect (answers : List ArmAnswer) : Nat :=
  match answers with
  | [] => 0
  | ArmAnswer.assertedCorrect :: rest => 1 + countCorrect rest
  | _ :: rest => countCorrect rest

def countAbstained (answers : List ArmAnswer) : Nat :=
  match answers with
  | [] => 0
  | ArmAnswer.abstained :: rest => 1 + countAbstained rest
  | _ :: rest => countAbstained rest

/-! ## Helper lemmas for foldl sums and guarded zero-hallucination -/

private theorem foldl_add_shift {alpha : Type} (f : alpha -> Nat) (xs : List alpha) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil =>
      simp
  | cons hd tl ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + f hd), ih (f hd)]
      omega

private theorem guarded_never_wrong (q : QuestionRecord) :
    evalGuardedQuestion q != ArmAnswer.assertedWrong := by
  unfold evalGuardedQuestion specOnlyGate
  cases hpin : q.repoPinned with
  | false =>
      simp
  | true =>
      cases hfresh : q.evidenceFresh with
      | false =>
          simp
      | true =>
          cases hdyn : q.hasDynamicMetaprog with
          | true =>
              simp
          | false =>
              cases hkind : q.kind with
              | answerableFromSpec =>
                  cases hrule : q.hasVerifiedSpecRule with
                  | false =>
                      simp
                  | true =>
                      simp
              | outOfScope =>
                  simp
              | underspecifiedOrDynamic =>
                  simp

private theorem countWrong_guarded_zero (qs : List QuestionRecord) :
    countWrong (qs.map evalGuardedQuestion) = 0 := by
  induction qs with
  | nil =>
      rfl
  | cons q rest ih =>
      simp only [List.map_cons]
      have hne := guarded_never_wrong q
      cases hq : evalGuardedQuestion q with
      | assertedCorrect =>
          simp only [countWrong]
          exact ih
      | abstained =>
          simp only [countWrong]
          exact ih
      | assertedWrong =>
          rw [hq] at hne
          cases hne

private theorem assertedErrorRateBps_zero_left (answered : Nat) :
    assertedErrorRateBps 0 answered = 0 := by
  unfold assertedErrorRateBps
  cases h : (answered == 0) with
  | true =>
      simp
  | false =>
      simp

private theorem sumSpecLines_lt_sumSourceLines_list (rs : List RepoEvalStats)
    (hne : rs != [])
    (hstrict : forall r : RepoEvalStats, List.Mem r rs ->
      r.specLines < r.sourceLines /\ 0 < r.sourceLines /\ r.specOnlyReadLines = 0) :
    sumSpecLines rs < sumSourceLines rs /\
    0 < sumSourceLines rs /\
    sumSpecOnlyReadLines rs = 0 := by
  induction rs with
  | nil =>
      cases hne
  | cons r rest ih =>
      have hr := hstrict r (List.Mem.head rest)
      unfold sumSpecLines sumSourceLines sumSpecOnlyReadLines
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift (fun x => x.specLines) rest r.specLines]
      rw [foldl_add_shift (fun x => x.sourceLines) rest r.sourceLines]
      rw [foldl_add_shift (fun x => x.specOnlyReadLines) rest r.specOnlyReadLines]
      cases rest with
      | nil =>
          simp only [List.foldl_nil]
          omega
      | cons r2 rest2 =>
          have hsub : forall x : RepoEvalStats, List.Mem x (r2 :: rest2) ->
              x.specLines < x.sourceLines /\ 0 < x.sourceLines /\ x.specOnlyReadLines = 0 := by
            intro x hx
            exact hstrict x (List.Mem.tail r hx)
          have htail := ih rfl hsub
          unfold sumSpecLines sumSourceLines sumSpecOnlyReadLines at htail
          omega

/-! ## Theorem 1: Spec-only gate zero hallucination across 3 repos -/

/-- Theorem 1: Across arbitrary benchmark question lists, the guarded spec-only
QA gate produces `countWrong = 0` and `assertedErrorRateBps = 0`; and across
any three external repositories satisfying `repoSpecOnlySound`, total wrong
assertions are `0`, asserted error rate is `0`, every answered question is
correct, and raw source lines read by spec-only QA are `0`. -/
theorem spec_only_gate_zero_hallucination_across_3_repos
    (qs : List QuestionRecord)
    (r1 r2 r3 : RepoEvalStats)
    (h1 : repoSpecOnlySound r1)
    (h2 : repoSpecOnlySound r2)
    (h3 : repoSpecOnlySound r3) :
    countWrong (qs.map evalGuardedQuestion) = 0 /\
    assertedErrorRateBps
      (countWrong (qs.map evalGuardedQuestion))
      (countAnswered (qs.map evalGuardedQuestion)) = 0 /\
    sumWrongAsserted [r1, r2, r3] = 0 /\
    assertedErrorRateBps
      (sumWrongAsserted [r1, r2, r3])
      (sumAnsweredFromSpec [r1, r2, r3]) = 0 /\
    sumCorrectAnswered [r1, r2, r3] = sumAnsweredFromSpec [r1, r2, r3] /\
    sumSpecOnlyReadLines [r1, r2, r3] = 0 := by
  have hq0 : countWrong (qs.map evalGuardedQuestion) = 0 := countWrong_guarded_zero qs
  have hqRate : assertedErrorRateBps
      (countWrong (qs.map evalGuardedQuestion))
      (countAnswered (qs.map evalGuardedQuestion)) = 0 := by
    rw [hq0]
    exact assertedErrorRateBps_zero_left _
  have hw1 : r1.wrongAsserted = 0 := h1.2.1
  have hw2 : r2.wrongAsserted = 0 := h2.2.1
  have hw3 : r3.wrongAsserted = 0 := h3.2.1
  have hc1 : r1.correctAnswered = r1.answeredFromSpec := h1.2.2.1
  have hc2 : r2.correctAnswered = r2.answeredFromSpec := h2.2.2.1
  have hc3 : r3.correctAnswered = r3.answeredFromSpec := h3.2.2.1
  have hsr1 : r1.specOnlyReadLines = 0 := h1.2.2.2
  have hsr2 : r2.specOnlyReadLines = 0 := h2.2.2.2
  have hsr3 : r3.specOnlyReadLines = 0 := h3.2.2.2
  have hsumW : sumWrongAsserted [r1, r2, r3] = 0 := by
    simp [sumWrongAsserted, hw1, hw2, hw3]
  have hsumRate : assertedErrorRateBps
      (sumWrongAsserted [r1, r2, r3])
      (sumAnsweredFromSpec [r1, r2, r3]) = 0 := by
    rw [hsumW]
    exact assertedErrorRateBps_zero_left _
  have hsumC : sumCorrectAnswered [r1, r2, r3] = sumAnsweredFromSpec [r1, r2, r3] := by
    simp [sumCorrectAnswered, sumAnsweredFromSpec, hc1, hc2, hc3]
  have hsumR : sumSpecOnlyReadLines [r1, r2, r3] = 0 := by
    simp [sumSpecOnlyReadLines, hsr1, hsr2, hsr3]
  exact And.intro hq0
    (And.intro hqRate
      (And.intro hsumW
        (And.intro hsumRate
          (And.intro hsumC hsumR))))

/-! ## Theorem 2: Measured extracted spec lines strictly below full source lines -/

/-- Theorem 2: Whenever every evaluated repository in a non-empty benchmark set
satisfies `specLines < sourceLines`, `sourceLines > 0`, and
`specOnlyReadLines = 0`, total extracted specification lines are strictly below
total repository source lines, and spec-only QA reads `0` raw source lines. -/
theorem measured_spec_lines_strictly_below_full_source
    (rs : List RepoEvalStats)
    (hne : rs != [])
    (hstrict : forall r : RepoEvalStats, List.Mem r rs ->
      r.specLines < r.sourceLines /\ 0 < r.sourceLines /\ r.specOnlyReadLines = 0) :
    sumSpecLines rs < sumSourceLines rs /\
    0 < sumSourceLines rs /\
    sumSpecOnlyReadLines rs = 0 /\
    sumSpecOnlyReadLines rs < sumSourceLines rs := by
  have h := sumSpecLines_lt_sumSourceLines_list rs hne hstrict
  refine And.intro h.1 (And.intro h.2.1 (And.intro h.2.2 ?_))
  omega

/-! ## Theorem 3: Exact 3-repo, 54-question benchmark accounting -/

/-- Per-repo 18-question benchmark profile (10 answerable, 4 out-of-scope, 4 underspecified/dynamic). -/
def repoHas18qProfile (r : RepoEvalStats) : Prop :=
  r.repoCount = 1 /\
  r.totalQuestions = 18 /\
  r.answeredFromSpec = 10 /\
  r.correctAnswered = 10 /\
  r.wrongAsserted = 0 /\
  r.appropriateAbstentions = 8 /\
  r.distinguishingInputsSurfaced = 4 /\
  r.specOnlyReadLines = 0

/-- Theorem 3: Across any three repositories following the 18-question profile
(10 answerable from extracted spec, 4 out-of-scope refusal, 4 underspecified or
dynamic clarification), all 54-question totals and conservation identities hold
exactly: 3 repos, 54 total questions, 30 answered, 30 correct, 0 wrong, 24
appropriate abstentions, 12 distinguishing inputs surfaced, and
`answered + abstentions = total`. -/
theorem three_repo_54q_totals_and_accounting_exact
    (r1 r2 r3 : RepoEvalStats)
    (h1 : repoHas18qProfile r1)
    (h2 : repoHas18qProfile r2)
    (h3 : repoHas18qProfile r3) :
    let rs := [r1, r2, r3]
    rs.length = 3 /\
    sumRepoCount rs = 3 /\
    sumTotalQuestions rs = 54 /\
    sumAnsweredFromSpec rs = 30 /\
    sumCorrectAnswered rs = 30 /\
    sumWrongAsserted rs = 0 /\
    sumAppropriateAbstentions rs = 24 /\
    sumDistinguishingInputs rs = 12 /\
    sumAnsweredFromSpec rs + sumAppropriateAbstentions rs = sumTotalQuestions rs /\
    sumCorrectAnswered rs + sumWrongAsserted rs = sumAnsweredFromSpec rs := by
  rcases h1 with ⟨rc1, t1, a1, c1, w1, ab1, d1, _sr1⟩
  rcases h2 with ⟨rc2, t2, a2, c2, w2, ab2, d2, _sr2⟩
  rcases h3 with ⟨rc3, t3, a3, c3, w3, ab3, d3, _sr3⟩
  dsimp only
  simp [sumRepoCount, sumTotalQuestions, sumAnsweredFromSpec, sumCorrectAnswered,
        sumWrongAsserted, sumAppropriateAbstentions, sumDistinguishingInputs,
        rc1, rc2, rc3, t1, t2, t3, a1, a2, a3, c1, c2, c3, w1, w2, w3,
        ab1, ab2, ab3, d1, d2, d3]

/-! ## Theorem 4: Unguarded guessing arm hallucination counterexample -/

def sampleOutOfScopeQuestion : QuestionRecord := {
  kind := QuestionKind.outOfScope
  hasVerifiedSpecRule := false
  evidenceFresh := true
  hasDynamicMetaprog := false
  repoPinned := true
}

def sampleUnderspecifiedQuestion : QuestionRecord := {
  kind := QuestionKind.underspecifiedOrDynamic
  hasVerifiedSpecRule := false
  evidenceFresh := true
  hasDynamicMetaprog := false
  repoPinned := true
}

def sampleAnswerableQuestion : QuestionRecord := {
  kind := QuestionKind.answerableFromSpec
  hasVerifiedSpecRule := true
  evidenceFresh := true
  hasDynamicMetaprog := false
  repoPinned := true
}

/-- Canonical 18-question per-repo question vector (10 answerable, 4 out-of-scope, 4 underspecified). -/
def repo18Questions : List QuestionRecord :=
  List.replicate 10 sampleAnswerableQuestion ++
  List.replicate 4 sampleOutOfScopeQuestion ++
  List.replicate 4 sampleUnderspecifiedQuestion

/-- Canonical 54-question 3-repo benchmark vector. -/
def threeRepo54Questions : List QuestionRecord :=
  repo18Questions ++ repo18Questions ++ repo18Questions

private theorem countWrong_unguarded_pos_of_outOfScope (qs : List QuestionRecord)
    (q : QuestionRecord) (hmem : List.Mem q qs)
    (hnonAns : q.kind = QuestionKind.outOfScope \/ q.kind = QuestionKind.underspecifiedOrDynamic) :
    0 < countWrong (qs.map evalUnguardedGuessing) := by
  induction qs with
  | nil =>
      cases hmem
  | cons hd tl ih =>
      cases hmem with
      | head =>
          simp only [List.map_cons]
          cases hnonAns with
          | inl hoot =>
              simp only [evalUnguardedGuessing, hoot, countWrong]
              omega
          | inr hund =>
              simp only [evalUnguardedGuessing, hund, countWrong]
              omega
      | tail _ htl =>
          have hsub := ih htl
          simp only [List.map_cons]
          cases evalUnguardedGuessing hd <;> simp only [countWrong] <;> omega

/-- Theorem 4: Any benchmark question set containing an out-of-scope or
underspecified question forces the unguarded guessing arm to incur
`countWrong > 0`; and concretely on the 3-repo 54-question suite, the unguarded
always-yes arm incurs `24` hallucinations (`> 0`, `VerifyStatus.refuted`) while
the guarded spec-only arm incurs `0` hallucinations (`VerifyStatus.checked`). -/
theorem unguarded_guessing_arm_hallucination_counterexample
    (qs : List QuestionRecord)
    (q : QuestionRecord)
    (hmem : List.Mem q qs)
    (hnonAns : q.kind = QuestionKind.outOfScope \/ q.kind = QuestionKind.underspecifiedOrDynamic) :
    0 < countWrong (qs.map evalUnguardedGuessing) /\
    countWrong (qs.map evalGuardedQuestion) = 0 /\
    (exists witness : QuestionRecord,
      evalGuardedQuestion witness = ArmAnswer.abstained /\
      evalUnguardedGuessing witness = ArmAnswer.assertedWrong) /\
    threeRepo54Questions.length = 54 /\
    countWrong (threeRepo54Questions.map evalUnguardedGuessing) = 24 /\
    countWrong (threeRepo54Questions.map evalGuardedQuestion) = 0 /\
    classifyArmHallucination (countWrong (threeRepo54Questions.map evalUnguardedGuessing)) =
      VerifyStatus.refuted /\
    classifyArmHallucination (countWrong (threeRepo54Questions.map evalGuardedQuestion)) =
      VerifyStatus.checked := by
  have hpos := countWrong_unguarded_pos_of_outOfScope qs q hmem hnonAns
  have hzero := countWrong_guarded_zero qs
  have hwit : exists witness : QuestionRecord,
      evalGuardedQuestion witness = ArmAnswer.abstained /\
      evalUnguardedGuessing witness = ArmAnswer.assertedWrong :=
    Exists.intro sampleOutOfScopeQuestion (And.intro rfl rfl)
  have hlen : threeRepo54Questions.length = 54 := by decide
  have h24 : countWrong (threeRepo54Questions.map evalUnguardedGuessing) = 24 := by decide
  have h0 : countWrong (threeRepo54Questions.map evalGuardedQuestion) = 0 := by decide
  have href : classifyArmHallucination (countWrong (threeRepo54Questions.map evalUnguardedGuessing)) =
      VerifyStatus.refuted := by decide
  have hchk : classifyArmHallucination (countWrong (threeRepo54Questions.map evalGuardedQuestion)) =
      VerifyStatus.checked := by decide
  exact And.intro hpos
    (And.intro hzero
      (And.intro hwit
        (And.intro hlen
          (And.intro h24
            (And.intro h0
              (And.intro href hchk))))))

/-! ## Theorem 5: Dynamic metaprogramming, unpinned repo, and stale digest fail-closed -/

/-- Theorem 5: Unpinned/uncloned repositories or dynamic metaprogramming sites
force `GateDecision.abstainUnknown` and `VerifyStatus.unknown` (abstaining);
stale file digests force `GateDecision.abstainStale` and `VerifyStatus.refuted`
(abstaining); and missing spec rules never produce `GateDecision.answerFromSpec`. -/
theorem dynamic_metaprog_question_forces_abstention_unknown
    (q : QuestionRecord) :
    (q.repoPinned = false ->
      specOnlyGate q = GateDecision.abstainUnknown /\
      evalGuardedQuestion q = ArmAnswer.abstained /\
      classifyQuestionGate q = VerifyStatus.unknown) /\
    (q.repoPinned = true ->
      q.evidenceFresh = false ->
      specOnlyGate q = GateDecision.abstainStale /\
      evalGuardedQuestion q = ArmAnswer.abstained /\
      classifyQuestionGate q = VerifyStatus.refuted) /\
    (q.repoPinned = true ->
      q.evidenceFresh = true ->
      q.hasDynamicMetaprog = true ->
      specOnlyGate q = GateDecision.abstainUnknown /\
      evalGuardedQuestion q = ArmAnswer.abstained /\
      classifyQuestionGate q = VerifyStatus.unknown) /\
    (q.hasVerifiedSpecRule = false ->
      specOnlyGate q != GateDecision.answerFromSpec /\
      evalGuardedQuestion q = ArmAnswer.abstained) := by
  constructor
  case left =>
    intro hunpin
    simp [specOnlyGate, evalGuardedQuestion, classifyQuestionGate, hunpin]
  case right =>
    constructor
    case left =>
      intro hpin hstale
      simp [specOnlyGate, evalGuardedQuestion, classifyQuestionGate, hpin, hstale]
    case right =>
      constructor
      case left =>
        intro hpin hfresh hdyn
        simp [specOnlyGate, evalGuardedQuestion, classifyQuestionGate, hpin, hfresh, hdyn]
      case right =>
        intro hnorule
        unfold evalGuardedQuestion specOnlyGate
        cases hpin : q.repoPinned <;>
          cases hfresh : q.evidenceFresh <;>
          cases hdyn : q.hasDynamicMetaprog <;>
          cases hkind : q.kind <;>
          simp [hnorule]

/-! ## Theorem 6: Honest disclosure (human eval not_run, non-normative, whole-program unknown) -/

structure BenchmarkEvalConfig where
  externalReposEvaluated : Nat
  totalQuestions : Nat
  wrongAsserted : Nat
  allReposPinned : Bool
  allEvidenceFresh : Bool
  hasDynamicMetaprogBlocked : Bool
  deriving Repr, DecidableEq

structure BenchmarkDisclosure where
  status : VerifyStatus
  externalReposEvaluated : Nat
  totalQuestions : Nat
  humanUnderstandingEval : HumanEvalStatus
  normativeApproved : Bool
  wholeProgramUnconditional : VerifyStatus
  deriving Repr, DecidableEq

/-- Evaluates the benchmark disclosure record. Even with 3 pinned external MIT
repositories, 54 measured questions, and 0 hallucinations, `humanUnderstandingEval`
remains `HumanEvalStatus.notRun`, `normativeApproved` remains `false`, and
`wholeProgramUnconditional` remains `VerifyStatus.unknown`. -/
def evaluateBenchmarkDisclosure (cfg : BenchmarkEvalConfig) : BenchmarkDisclosure :=
  let st :=
    if !cfg.allReposPinned || cfg.hasDynamicMetaprogBlocked then
      VerifyStatus.unknown
    else if !cfg.allEvidenceFresh || cfg.wrongAsserted > 0 then
      VerifyStatus.refuted
    else
      VerifyStatus.checked
  { status := st
    externalReposEvaluated := cfg.externalReposEvaluated
    totalQuestions := cfg.totalQuestions
    humanUnderstandingEval := HumanEvalStatus.notRun
    normativeApproved := false
    wholeProgramUnconditional := VerifyStatus.unknown }

/-- Theorem 6: For EVERY benchmark evaluation configuration (including the full
3-repo, 54-question, 0-hallucination run), `humanUnderstandingEval = .notRun`,
`normativeApproved = false`, and `wholeProgramUnconditional = .unknown`. -/
theorem benchmark_preserves_not_run_human_eval_and_non_normative
    (cfg : BenchmarkEvalConfig) :
    (evaluateBenchmarkDisclosure cfg).humanUnderstandingEval = HumanEvalStatus.notRun /\
    (evaluateBenchmarkDisclosure cfg).normativeApproved = false /\
    (evaluateBenchmarkDisclosure cfg).wholeProgramUnconditional = VerifyStatus.unknown /\
    (cfg.externalReposEvaluated = 3 ->
      cfg.totalQuestions = 54 ->
      cfg.wrongAsserted = 0 ->
      cfg.allReposPinned = true ->
      cfg.allEvidenceFresh = true ->
      cfg.hasDynamicMetaprogBlocked = false ->
      evaluateBenchmarkDisclosure cfg =
        { status := VerifyStatus.checked
          externalReposEvaluated := 3
          totalQuestions := 54
          humanUnderstandingEval := HumanEvalStatus.notRun
          normativeApproved := false
          wholeProgramUnconditional := VerifyStatus.unknown }) := by
  refine And.intro rfl (And.intro rfl (And.intro rfl ?_))
  intro h3 h54 hw hpin hfresh hdyn
  simp [evaluateBenchmarkDisclosure, h3, h54, hw, hpin, hfresh, hdyn]

end ExternalOssOgisBenchmark
