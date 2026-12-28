import Std

namespace GenMultiDbRails

/-! ## 3PC: non-blocking recovery without partition vs split brain under partition -/

inductive Phase3 where
  | init
  | waiting
  | preCommitted
  | committed
  | aborted
  deriving DecidableEq, Repr

structure Node3 where
  balance : Int
  phase : Phase3
  delta : Int
  deriving DecidableEq, Repr

def node3Init (balance : Int) : Node3 :=
  { balance := balance, phase := .init, delta := 0 }

def node3Wait (n : Node3) : Node3 :=
  { n with phase := .waiting, delta := 0 }

def node3PreCommit (n : Node3) (delta : Int) : Node3 :=
  { n with phase := .preCommitted, delta := delta }

/-- Non-blocking recovery rule used by a surviving coordinator when every
participant in its partition is pre-committed. -/
def node3TimeoutCommit (n : Node3) : Node3 :=
  match n.phase with
  | .preCommitted =>
      { balance := n.balance + n.delta, phase := .committed, delta := 0 }
  | _ => n

/-- Non-blocking timeout rule for a participant that is still merely waiting. -/
def node3TimeoutAbort (n : Node3) : Node3 :=
  match n.phase with
  | .waiting => { n with phase := .aborted, delta := 0 }
  | _ => n

theorem three_pc_no_partition_precommit_safe
    (initA initB dA dB : Int) (hsum : dA + dB = 0) :
    let a := node3TimeoutCommit (node3PreCommit (node3Init initA) dA)
    let b := node3TimeoutCommit (node3PreCommit (node3Init initB) dB)
    a.phase = .committed ∧ b.phase = .committed ∧
    a.balance + b.balance = initA + initB := by
  simp [node3TimeoutCommit, node3PreCommit, node3Init]
  omega

theorem three_pc_no_partition_waiting_abort_safe (initA initB : Int) :
    let a := node3TimeoutAbort (node3Wait (node3Init initA))
    let b := node3TimeoutAbort (node3Wait (node3Init initB))
    a.phase = .aborted ∧ b.phase = .aborted ∧
    a.balance = initA ∧ b.balance = initB ∧
    a.balance + b.balance = initA + initB := by
  simp [node3TimeoutAbort, node3Wait, node3Init]

theorem three_pc_partition_split_brain_exists :
    ∃ (initA initB d : Int),
      d ≠ 0 ∧
      let a := node3TimeoutCommit (node3PreCommit (node3Init initA) d)
      let b := node3TimeoutAbort (node3Wait (node3Init initB))
      a.phase = .committed ∧ b.phase = .aborted ∧
      a.balance + b.balance ≠ initA + initB := by
  refine ⟨10, 10, 5, by decide +kernel, ?_⟩
  simp [node3TimeoutCommit, node3PreCommit, node3Init,
        node3TimeoutAbort, node3Wait]

/-! ## ActiveRecord multi-DB notification event model -/

inductive ArEvent where
  | beginTx (shard : Nat)
  | update (shard : Nat) (delta : Int)
  | commitTx (shard : Nat)
  | rollbackTx (shard : Nat)
  deriving DecidableEq, Repr

structure ArState where
  balance0 : Int
  balance1 : Int
  buffer0 : Int
  buffer1 : Int
  active0 : Bool
  active1 : Bool
  deriving DecidableEq, Repr

def arInit (b0 b1 : Int) : ArState :=
  { balance0 := b0, balance1 := b1,
    buffer0 := 0, buffer1 := 0, active0 := false, active1 := false }

def arBegin (s : ArState) (shard : Nat) : ArState :=
  match shard with
  | 0 => { s with buffer0 := 0, active0 := true }
  | 1 => { s with buffer1 := 0, active1 := true }
  | _ => s

def arUpdate (s : ArState) (shard : Nat) (delta : Int) : ArState :=
  match shard with
  | 0 => if s.active0 then { s with buffer0 := s.buffer0 + delta } else s
  | 1 => if s.active1 then { s with buffer1 := s.buffer1 + delta } else s
  | _ => s

def arCommit (s : ArState) (shard : Nat) : ArState :=
  match shard with
  | 0 =>
      if s.active0 then
        { s with balance0 := s.balance0 + s.buffer0, buffer0 := 0, active0 := false }
      else s
  | 1 =>
      if s.active1 then
        { s with balance1 := s.balance1 + s.buffer1, buffer1 := 0, active1 := false }
      else s
  | _ => s

def arRollback (s : ArState) (shard : Nat) : ArState :=
  match shard with
  | 0 => if s.active0 then { s with buffer0 := 0, active0 := false } else s
  | 1 => if s.active1 then { s with buffer1 := 0, active1 := false } else s
  | _ => s

def stepAr (s : ArState) (e : ArEvent) : ArState :=
  match e with
  | .beginTx sh => arBegin s sh
  | .update sh d => arUpdate s sh d
  | .commitTx sh => arCommit s sh
  | .rollbackTx sh => arRollback s sh

def runAr (s : ArState) (es : List ArEvent) : ArState :=
  es.foldl stepAr s

def arBalancedEvents (amt : Int) : List ArEvent :=
  [ .beginTx 0, .update 0 (-amt), .commitTx 0,
    .beginTx 1, .update 1 amt, .commitTx 1 ]

theorem ar_rollback_restores_shard (b0 b1 : Int) (shard : Nat) (delta : Int) :
    let base := arInit b0 b1
    let after :=
      stepAr (stepAr (stepAr base (.beginTx shard)) (.update shard delta)) (.rollbackTx shard)
    after = base ∧ after.balance0 = b0 ∧ after.balance1 = b1 := by
  rcases shard with _ | _ | n <;>
    simp [stepAr, arBegin, arUpdate, arRollback, arInit]

theorem ar_balanced_dual_commit_preserves_total (b0 b1 amt : Int) :
    let base := arInit b0 b1
    let final := runAr base (arBalancedEvents amt)
    final.balance0 + final.balance1 = base.balance0 + base.balance1 := by
  simp [runAr, arBalancedEvents, stepAr, arBegin, arUpdate, arCommit, arInit]
  omega

end GenMultiDbRails
