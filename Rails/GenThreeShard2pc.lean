import Std

namespace GenThreeShard2pc

inductive ShardPhase where
  | init
  | prepared
  | committed
  | aborted
  deriving DecidableEq, Repr

inductive CoordDecision where
  | undecided
  | commit
  | abort
  deriving DecidableEq, Repr

structure ShardState where
  balance : Int
  phase : ShardPhase
  delta : Int
  deriving DecidableEq, Repr

structure Cluster3 where
  a : ShardState
  b : ShardState
  c : ShardState
  coord : CoordDecision
  deriving DecidableEq, Repr

def prepareAll (s : Cluster3) (dA dB dC : Int) : Cluster3 :=
  if s.a.balance + dA ≥ 0 ∧ s.b.balance + dB ≥ 0 ∧ s.c.balance + dC ≥ 0 then
    { a := { s.a with phase := .prepared, delta := dA }
      b := { s.b with phase := .prepared, delta := dB }
      c := { s.c with phase := .prepared, delta := dC }
      coord := s.coord }
  else
    { s with coord := .abort }

def decideCommit (s : Cluster3) : Cluster3 :=
  if s.a.phase = .prepared ∧ s.b.phase = .prepared ∧ s.c.phase = .prepared then
    { s with coord := .commit }
  else
    s

def decideAbort (s : Cluster3) : Cluster3 :=
  if s.coord = .undecided then
    { s with coord := .abort }
  else
    s

def applyShard (sh : ShardState) (dec : CoordDecision) : ShardState :=
  match sh.phase, dec with
  | .committed, _ => sh
  | .aborted, _ => sh
  | .prepared, .commit =>
      { balance := sh.balance + sh.delta, phase := .committed, delta := 0 }
  | .prepared, .abort => { sh with phase := .aborted, delta := 0 }
  | _, .abort => { sh with phase := .aborted, delta := 0 }
  | _, _ => sh

def applyAll (s : Cluster3) : Cluster3 :=
  { a := applyShard s.a s.coord
    b := applyShard s.b s.coord
    c := applyShard s.c s.coord
    coord := s.coord }

def totalBalance (s : Cluster3) : Int :=
  s.a.balance + s.b.balance + s.c.balance

def initShard (balance : Int) : ShardState :=
  { balance := balance, phase := .init, delta := 0 }

def initialCluster (a b c : Int) : Cluster3 :=
  { a := initShard a, b := initShard b, c := initShard c, coord := .undecided }

inductive Reachable : Cluster3 → Prop
  | initial (a b c : Int) : Reachable (initialCluster a b c)
  | prepare {s : Cluster3} (dA dB dC : Int) (h : Reachable s)
      (ok : s.a.balance + dA ≥ 0 ∧ s.b.balance + dB ≥ 0 ∧ s.c.balance + dC ≥ 0) :
      Reachable (prepareAll s dA dB dC)
  | decideCommit {s : Cluster3} (h : Reachable s)
      (ok : s.a.phase = .prepared ∧ s.b.phase = .prepared ∧ s.c.phase = .prepared) :
      Reachable (decideCommit s)
  | decideAbort {s : Cluster3} (h : Reachable s) (hc : s.coord = .undecided) :
      Reachable (decideAbort s)
  | applyA {s : Cluster3} (h : Reachable s) :
      Reachable { s with a := applyShard s.a s.coord }
  | applyB {s : Cluster3} (h : Reachable s) :
      Reachable { s with b := applyShard s.b s.coord }
  | applyC {s : Cluster3} (h : Reachable s) :
      Reachable { s with c := applyShard s.c s.coord }

theorem two_pc_commit_preserves_three_shard_total
    (s : Cluster3) (dA dB dC : Int)
    (hsum : dA + dB + dC = 0)
    (hprep : s.a.balance + dA ≥ 0 ∧ s.b.balance + dB ≥ 0 ∧ s.c.balance + dC ≥ 0) :
    let p := prepareAll s dA dB dC
    let c := decideCommit p
    let f := applyAll c
    totalBalance f = totalBalance s ∧
    f.a.balance ≥ 0 ∧ f.b.balance ≥ 0 ∧ f.c.balance ≥ 0 ∧
    f.a.phase = .committed ∧ f.b.phase = .committed ∧ f.c.phase = .committed := by
  simp [prepareAll, decideCommit, applyAll, applyShard, totalBalance, hprep]
  omega

theorem two_pc_apply_idempotent (sh : ShardState) (dec : CoordDecision) :
    applyShard (applyShard sh dec) dec = applyShard sh dec := by
  cases sh with
  | mk balance phase delta =>
    cases phase <;> cases dec <;> simp [applyShard]

theorem two_pc_abort_preserves_initial_state
    (s : Cluster3) (dA dB dC : Int)
    (hcoord : s.coord = .undecided)
    (hprep : s.a.balance + dA ≥ 0 ∧ s.b.balance + dB ≥ 0 ∧ s.c.balance + dC ≥ 0) :
    let p := prepareAll s dA dB dC
    let a := decideAbort p
    let f := applyAll a
    f.a.balance = s.a.balance ∧
    f.b.balance = s.b.balance ∧
    f.c.balance = s.c.balance := by
  simp [prepareAll, decideAbort, applyAll, applyShard, hcoord, hprep]

theorem two_pc_prepared_uncertain_blocking (localRule : ShardState → CoordDecision) :
    ∃ h1 h2 : Cluster3,
      Reachable h1 ∧ Reachable h2 ∧
      h1.a = h2.a ∧ h1.a.phase = .prepared ∧
      h1.coord = .commit ∧ h1.b.phase = .committed ∧
      h2.coord = .abort ∧ h2.b.phase = .aborted ∧
      (localRule h1.a ≠ h1.coord ∨ localRule h2.a ≠ h2.coord) := by
  let base : Cluster3 := prepareAll (initialCluster 10 10 10) 5 (-5) 0
  have hbase : Reachable base := by
    apply Reachable.prepare
    · exact Reachable.initial 10 10 10
    · decide +kernel
  have hcommit : Reachable (decideCommit base) := by
    apply Reachable.decideCommit
    · exact hbase
    · decide +kernel
  have habort : Reachable (decideAbort base) := by
    apply Reachable.decideAbort
    · exact hbase
    · decide +kernel
  let h1 : Cluster3 :=
    { decideCommit base with b := applyShard (decideCommit base).b (decideCommit base).coord }
  let h2 : Cluster3 :=
    { decideAbort base with b := applyShard (decideAbort base).b (decideAbort base).coord }
  have hr1 : Reachable h1 := Reachable.applyB hcommit
  have hr2 : Reachable h2 := Reachable.applyB habort
  have hs1 : h1.a = h2.a := by decide +kernel
  have hp1 : h1.a.phase = .prepared := by decide +kernel
  have hc1 : h1.coord = .commit := by decide +kernel
  have hb1 : h1.b.phase = .committed := by decide +kernel
  have hc2 : h2.coord = .abort := by decide +kernel
  have hb2 : h2.b.phase = .aborted := by decide +kernel
  refine ⟨h1, h2, hr1, hr2, hs1, hp1, hc1, hb1, hc2, hb2, ?_⟩
  by_cases hrule : localRule h1.a = .commit
  · right
    rw [← hs1, hrule, hc2]
    decide
  · left
    intro heq
    rw [hc1] at heq
    exact hrule heq

theorem two_pc_insufficient_vote_aborts
    (s : Cluster3) (dA dB dC : Int)
    (hneg : s.a.balance + dA < 0 ∨ s.b.balance + dB < 0 ∨ s.c.balance + dC < 0) :
    (prepareAll s dA dB dC).coord = .abort ∧
    (prepareAll s dA dB dC).a.balance = s.a.balance ∧
    (prepareAll s dA dB dC).b.balance = s.b.balance ∧
    (prepareAll s dA dB dC).c.balance = s.c.balance := by
  have hn : ¬ (s.a.balance + dA ≥ 0 ∧ s.b.balance + dB ≥ 0 ∧ s.c.balance + dC ≥ 0) := by
    omega
  simp [prepareAll, hn]

end GenThreeShard2pc
