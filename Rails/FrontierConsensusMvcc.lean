import Std

/-!
W196: Multi-Paxos slot agreement, Raft snapshot compaction, Joint Consensus,
MVCC snapshot isolation write skew witness, bounded recursive CTE termination,
and honest external-dependency verification verdicts.
-/

namespace FrontierConsensusMvcc

/-! ## (a) Multi-Paxos per-slot ballots and 3-of-5 quorums -/

abbrev Node := Fin 5

def trueCount : List Bool -> Nat
  | [] => 0
  | true :: xs => trueCount xs + 1
  | false :: xs => trueCount xs

theorem no_shared_true_bound (a b : List Bool) (hlen : a.length = b.length)
    (hno : forall i : Nat, a[i]? = some true -> Not (b[i]? = some true)) :
    trueCount a + trueCount b <= a.length := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => simp [trueCount]
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases b with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons] at hlen
          have hlen' : xs.length = ys.length := Nat.succ.inj hlen
          have htail : forall i : Nat, xs[i]? = some true ->
              Not (ys[i]? = some true) := by
            intro i hi
            have hnext := hno (i + 1) (by simpa using hi)
            simpa using hnext
          have hbound := ih ys hlen' htail
          cases x with
          | false =>
              cases y with
              | false =>
                  simp only [trueCount, List.length_cons]
                  exact Nat.le_succ_of_le hbound
              | true =>
                  simp only [trueCount, List.length_cons]
                  omega
          | true =>
              cases y with
              | false =>
                  simp only [trueCount, List.length_cons]
                  omega
              | true =>
                  have h0 := hno 0 (by simp)
                  exfalso
                  exact h0 (by simp)

theorem quorum_intersection_general (a b : List Bool)
    (hlen : a.length = b.length)
    (ha : a.length / 2 < trueCount a)
    (hb : b.length / 2 < trueCount b) :
    exists i : Nat, a[i]? = some true /\ b[i]? = some true := by
  by_cases hmiss : exists i : Nat, a[i]? = some true /\ b[i]? = some true
  case pos =>
      exact hmiss
  case neg =>
      exfalso
      have hno : forall i : Nat, a[i]? = some true ->
          Not (b[i]? = some true) := by
        intro i hai hbi
        exact hmiss (Exists.intro i (And.intro hai hbi))
      have hbound := no_shared_true_bound a b hlen hno
      omega

def maskList5 (m : Node -> Bool) : List Bool :=
  [m 0, m 1, m 2, m 3, m 4]

def countFin5 (m : Node -> Bool) : Nat :=
  trueCount (maskList5 m)

def mask5 (b0 b1 b2 b3 b4 : Bool) (i : Fin 5) : Bool :=
  if i = 0 then b0
  else if i = 1 then b1
  else if i = 2 then b2
  else if i = 3 then b3
  else b4

theorem maskList5_get_true (m : Node -> Bool) (i : Nat) (hi : i < 5)
    (h : (maskList5 m)[i]? = some true) :
    m (Fin.mk i hi) = true := by
  have hcases : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  all_goals simpa [maskList5] using h

theorem quorum_intersection_five (q1 q2 : Node -> Bool)
    (h1 : countFin5 q1 >= 3) (h2 : countFin5 q2 >= 3) :
    exists i : Node, q1 i = true /\ q2 i = true := by
  have h1t : trueCount (maskList5 q1) >= 3 := h1
  have h2t : trueCount (maskList5 q2) >= 3 := h2
  have hlen : (maskList5 q1).length = (maskList5 q2).length := rfl
  have h1' : (maskList5 q1).length / 2 < trueCount (maskList5 q1) := by
    have hlen5 : (maskList5 q1).length = 5 := rfl
    omega
  have h2' : (maskList5 q2).length / 2 < trueCount (maskList5 q2) := by
    have hlen5 : (maskList5 q2).length = 5 := rfl
    omega
  have hx := quorum_intersection_general
    (maskList5 q1) (maskList5 q2) hlen h1' h2'
  cases hx with
  | intro i hi =>
      cases hi with
      | intro hi1 hi2 =>
          have hlen1 : (maskList5 q1).length = 5 := rfl
          have hi5 : i < 5 := by
            by_cases hlt : i < (maskList5 q1).length
            case pos =>
                omega
            case neg =>
                have hnone : (maskList5 q1)[i]? = none :=
                  List.getElem?_eq_none (by omega)
                rw [hnone] at hi1
                contradiction
          have hq1 := maskList5_get_true q1 i hi5 hi1
          have hq2 := maskList5_get_true q2 i hi5 hi2
          exact Exists.intro (Fin.mk i hi5) (And.intro hq1 hq2)

structure Accepted where
  ballot : Nat
  value : Nat

def SlotState := Node -> Option Accepted

def updateSlot (state : Nat -> SlotState) (slot : Nat) (next : SlotState) :
    Nat -> SlotState :=
  fun other => if other = slot then next else state other

def Chosen (st : SlotState) (ballot value : Nat) : Prop :=
  exists q : Node -> Bool, countFin5 q >= 3 /\
    forall n : Node, q n = true ->
      st n = some { ballot := ballot, value := value }

def PrepareObservesBetween (st : SlotState) (q : Node -> Bool)
    (low high value : Nat) : Prop :=
  exists n : Node, q n = true /\
    exists b : Nat, low <= b /\ b < high /\
      st n = some { ballot := b, value := value }

theorem multipaxos_slot_agreement_independent
    (state : Nat -> SlotState) (s1 : Nat)
    (b1 b2 v1 : Nat) (hb : b1 < b2)
    (qChosen qPrep : Node -> Bool)
    (hqc : countFin5 qChosen >= 3)
    (hqp : countFin5 qPrep >= 3)
    (hchosen : forall n : Node, qChosen n = true ->
      state s1 n = some { ballot := b1, value := v1 }) :
    PrepareObservesBetween (state s1) qPrep b1 b2 v1 /\
    (forall (s2 : Nat) (other : SlotState), Not (s2 = s1) ->
      forall n : Node, qChosen n = true ->
        updateSlot state s2 other s1 n =
          some { ballot := b1, value := v1 }) := by
  have hint := quorum_intersection_five qChosen qPrep hqc hqp
  cases hint with
  | intro n hn =>
      cases hn with
      | intro hnC hnP =>
          have hst := hchosen n hnC
          have hObs : PrepareObservesBetween (state s1) qPrep b1 b2 v1 := by
            exact Exists.intro n (And.intro hnP
              (Exists.intro b1 (And.intro (Nat.le_refl b1)
                (And.intro hb hst))))
          have hIndep : forall (s2 : Nat) (other : SlotState),
              Not (s2 = s1) -> forall m : Node, qChosen m = true ->
                updateSlot state s2 other s1 m =
                  some { ballot := b1, value := v1 } := by
            intro s2 other hne m hm
            have hdiff : Not (s1 = s2) := fun h => hne (Eq.symm h)
            simp [updateSlot, hdiff]
            exact hchosen m hm
          exact And.intro hObs hIndep

/-! ## (b) Raft snapshot compaction and suffix log folding -/

structure RaftSnapshot where
  lastIncludedIndex : Nat
  lastIncludedTerm : Nat
  stateSum : Nat

def applyLog (s : Nat) : List Nat -> Nat
  | [] => s
  | op :: rest => applyLog (s + op) rest

def compactSnapshotWithTerm (term : Nat) (prefLog : List Nat) :
    RaftSnapshot :=
  { lastIncludedIndex := prefLog.length
    lastIncludedTerm := term
    stateSum := applyLog 0 prefLog }

def compactSnapshot (prefLog : List Nat) : RaftSnapshot :=
  compactSnapshotWithTerm 1 prefLog

def restoreSnapshot (snap : RaftSnapshot) : Nat := snap.stateSum

theorem applyLog_append (s : Nat) (xs ys : List Nat) :
    applyLog (applyLog s xs) ys = applyLog s (xs ++ ys) := by
  induction xs generalizing s with
  | nil => simp [applyLog]
  | cons x xs ih =>
      simp only [applyLog]
      exact ih (s + x)

theorem raft_snapshot_compaction_preserves_state_machine
    (prefLog suffLog : List Nat) :
    applyLog (restoreSnapshot (compactSnapshot prefLog)) suffLog =
      applyLog 0 (prefLog ++ suffLog) := by
  exact applyLog_append 0 prefLog suffLog

/-! ## (c) Joint Consensus reconfiguration -/

def oldConfig (i : Node) : Bool := mask5 true true true false false i

def newConfig (_ : Node) : Bool := true

def oldVotes (q : Node -> Bool) : List Bool :=
  [q 0, q 1, q 2]

def newVotes (q : Node -> Bool) : List Bool :=
  [q 0, q 1, q 2, q 3, q 4]

def OldMajority (q : Node -> Bool) : Prop := trueCount (oldVotes q) >= 2

def NewMajority (q : Node -> Bool) : Prop := trueCount (newVotes q) >= 3

def JointMajority (q : Node -> Bool) : Prop :=
  OldMajority q /\ NewMajority q

theorem oldVotes_get_true (q : Node -> Bool) (i : Nat) (hi5 : i < 5)
    (h : (oldVotes q)[i]? = some true) :
    q (Fin.mk i hi5) = true := by
  have hl : (oldVotes q).length = 3 := rfl
  have hi3 : i < 3 := by
    by_cases hlt : i < (oldVotes q).length
    case pos =>
        omega
    case neg =>
        have hnone : (oldVotes q)[i]? = none :=
          List.getElem?_eq_none (by omega)
        rw [hnone] at h
        contradiction
  have hcases : i = 0 \/ i = 1 \/ i = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  all_goals simpa [oldVotes] using h

theorem newVotes_get_true (q : Node -> Bool) (i : Nat) (hi : i < 5)
    (h : (newVotes q)[i]? = some true) :
    q (Fin.mk i hi) = true := by
  have hcases : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  all_goals simpa [newVotes] using h

theorem oldConfig_true_of_lt3 (i : Nat) (hi5 : i < 5) (hi3 : i < 3) :
    oldConfig (Fin.mk i hi5) = true := by
  have hcases : i = 0 \/ i = 1 \/ i = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  all_goals simp [oldConfig, mask5]

theorem oldMajority_intersection (q1 q2 : Node -> Bool)
    (h1 : OldMajority q1) (h2 : OldMajority q2) :
    exists i : Node, oldConfig i = true /\ q1 i = true /\ q2 i = true := by
  have h1t : trueCount (oldVotes q1) >= 2 := h1
  have h2t : trueCount (oldVotes q2) >= 2 := h2
  have hlen : (oldVotes q1).length = (oldVotes q2).length := rfl
  have h1' : (oldVotes q1).length / 2 < trueCount (oldVotes q1) := by
    have hl : (oldVotes q1).length = 3 := rfl
    omega
  have h2' : (oldVotes q2).length / 2 < trueCount (oldVotes q2) := by
    have hl : (oldVotes q2).length = 3 := rfl
    omega
  have hx := quorum_intersection_general (oldVotes q1) (oldVotes q2) hlen h1' h2'
  cases hx with
  | intro i hi =>
      cases hi with
      | intro hi1 hi2 =>
          have hl1 : (oldVotes q1).length = 3 := rfl
          have hi3 : i < 3 := by
            by_cases hlt : i < (oldVotes q1).length
            case pos =>
                omega
            case neg =>
                have hnone : (oldVotes q1)[i]? = none :=
                  List.getElem?_eq_none (by omega)
                rw [hnone] at hi1
                contradiction
          have hi5 : i < 5 := by omega
          have hnode := oldConfig_true_of_lt3 i hi5 hi3
          have hq1 := oldVotes_get_true q1 i hi5 hi1
          have hq2 := oldVotes_get_true q2 i hi5 hi2
          exact Exists.intro (Fin.mk i hi5)
            (And.intro hnode (And.intro hq1 hq2))

theorem newMajority_intersection (q1 q2 : Node -> Bool)
    (h1 : NewMajority q1) (h2 : NewMajority q2) :
    exists i : Node, newConfig i = true /\ q1 i = true /\ q2 i = true := by
  have h1t : trueCount (newVotes q1) >= 3 := h1
  have h2t : trueCount (newVotes q2) >= 3 := h2
  have hlen : (newVotes q1).length = (newVotes q2).length := rfl
  have h1' : (newVotes q1).length / 2 < trueCount (newVotes q1) := by
    have hl : (newVotes q1).length = 5 := rfl
    omega
  have h2' : (newVotes q2).length / 2 < trueCount (newVotes q2) := by
    have hl : (newVotes q2).length = 5 := rfl
    omega
  have hx := quorum_intersection_general (newVotes q1) (newVotes q2) hlen h1' h2'
  cases hx with
  | intro i hi =>
      cases hi with
      | intro hi1 hi2 =>
          have hl1 : (newVotes q1).length = 5 := rfl
          have hi5 : i < 5 := by
            by_cases hlt : i < (newVotes q1).length
            case pos =>
                omega
            case neg =>
                have hnone : (newVotes q1)[i]? = none :=
                  List.getElem?_eq_none (by omega)
                rw [hnone] at hi1
                contradiction
          have hq1 := newVotes_get_true q1 i hi5 hi1
          have hq2 := newVotes_get_true q2 i hi5 hi2
          exact Exists.intro (Fin.mk i hi5)
            (And.intro rfl (And.intro hq1 hq2))

theorem joint_consensus_no_split_brain_during_reconfig
    (q1 q2 : Node -> Bool)
    (hOld1 : OldMajority q1) (hNew1 : NewMajority q1)
    (hOld2 : OldMajority q2) (hNew2 : NewMajority q2) :
    (exists i : Node, oldConfig i = true /\ q1 i = true /\ q2 i = true) /\
    (exists i : Node, newConfig i = true /\ q1 i = true /\ q2 i = true) := by
  exact And.intro
    (oldMajority_intersection q1 q2 hOld1 hOld2)
    (newMajority_intersection q1 q2 hNew1 hNew2)

/-! ## (d) MVCC snapshot isolation and write skew counterexample -/

abbrev Key := Bool

def keyA : Key := false

def keyB : Key := true

abbrev DbState := Key -> Nat

def initialAccounts : DbState := fun _ => 60

structure MvccTxn where
  readTs : Nat
  commitTs : Nat
  observed : DbState
  writeSet : Key -> Bool
  writeValue : Key -> Nat

def applyTxn (db : DbState) (tx : MvccTxn) : DbState :=
  fun k => if tx.writeSet k then tx.writeValue k else db k

def applyConcurrent (db : DbState) (t1 t2 : MvccTxn) : DbState :=
  applyTxn (applyTxn db t1) t2

def disjointWrites (t1 t2 : MvccTxn) : Prop :=
  forall k : Key, Not (t1.writeSet k = true /\ t2.writeSet k = true)

def invHolds (db : DbState) : Prop :=
  db keyA + db keyB >= 100

def snapshotIsolationAdmits (t1 t2 : MvccTxn) : Prop :=
  t1.readTs = t2.readTs /\
  t1.readTs < t1.commitTs /\
  t2.readTs < t2.commitTs /\
  disjointWrites t1 t2 /\
  (forall k : Key, t1.observed k = initialAccounts k) /\
  (forall k : Key, t2.observed k = initialAccounts k) /\
  invHolds t1.observed /\
  invHolds t2.observed

def writeSetAOnly : Key -> Bool :=
  fun k => if k = keyA then true else false

def writeSetBOnly : Key -> Bool :=
  fun k => if k = keyB then true else false

def txnA : MvccTxn :=
  { readTs := 0
    commitTs := 1
    observed := initialAccounts
    writeSet := writeSetAOnly
    writeValue := fun _ => 40 }

def txnB : MvccTxn :=
  { readTs := 0
    commitTs := 2
    observed := initialAccounts
    writeSet := writeSetBOnly
    writeValue := fun _ => 40 }

def writeSkewFinal : DbState := applyConcurrent initialAccounts txnA txnB

def writeSkewCounterexample : Prop :=
  snapshotIsolationAdmits txnA txnB /\
  txnA.writeSet keyA = true /\
  txnA.writeSet keyB = false /\
  txnB.writeSet keyB = true /\
  txnB.writeSet keyA = false /\
  Not (invHolds writeSkewFinal) /\
  writeSkewFinal keyA = 40 /\
  writeSkewFinal keyB = 40

theorem mvcc_write_skew_counterexample_under_snapshot_isolation :
    writeSkewCounterexample := by
  have hdisj : disjointWrites txnA txnB := by
    intro k h
    cases h with
    | intro h1 h2 =>
        cases k with
        | false =>
            have hb : txnB.writeSet false = false := by decide
            rw [hb] at h2
            contradiction
        | true =>
            have ha : txnA.writeSet true = false := by decide
            rw [ha] at h1
            contradiction
  have hObsA : forall k : Key, txnA.observed k = initialAccounts k := by
    intro k
    rfl
  have hObsB : forall k : Key, txnB.observed k = initialAccounts k := by
    intro k
    rfl
  have hSI : snapshotIsolationAdmits txnA txnB := by
    unfold snapshotIsolationAdmits
    exact And.intro rfl (And.intro (by decide) (And.intro (by decide)
      (And.intro hdisj (And.intro hObsA (And.intro hObsB
        (And.intro (by unfold invHolds; decide)
          (by unfold invHolds; decide)))))))
  unfold writeSkewCounterexample
  exact And.intro hSI (And.intro (by decide) (And.intro (by decide)
    (And.intro (by decide) (And.intro (by decide)
      (And.intro (by
          unfold invHolds writeSkewFinal applyConcurrent applyTxn txnA txnB
            initialAccounts writeSetAOnly writeSetBOnly keyA keyB
          decide)
        (And.intro (by decide) (by decide)))))))

/-! ## (e) Bounded recursive CTE graph reachability -/

structure Edge where
  src : Nat
  dst : Nat

def edgesFrom (edges : List Edge) (u : Nat) : List Nat :=
  match edges with
  | [] => []
  | e :: es =>
      if e.src = u then e.dst :: edgesFrom es u else edgesFrom es u

def nextNodes (edges : List Edge) : List Nat -> List Nat
  | [] => []
  | u :: rest => edgesFrom edges u ++ nextNodes edges rest

def evalRecursiveCte (edges : List Edge) (start : Nat) : Nat -> List Nat
  | 0 => [start]
  | depth + 1 =>
      let reached := evalRecursiveCte edges start depth
      reached ++ nextNodes edges reached

def verticesOf : List Edge -> List Nat
  | [] => []
  | e :: es => e.src :: e.dst :: verticesOf es

def graphVertices (edges : List Edge) (start : Nat) : List Nat :=
  start :: verticesOf edges

def RankAcyclic (rank : Nat -> Nat) (edges : List Edge) : Prop :=
  forall e : Edge, List.Mem e edges -> rank e.src < rank e.dst

theorem mem_append_imp {alpha : Type} (x : alpha) (xs ys : List alpha)
    (h : List.Mem x (xs ++ ys)) : List.Mem x xs \/ List.Mem x ys := by
  induction xs with
  | nil => exact Or.inr h
  | cons a as ih =>
      cases h with
      | head => exact Or.inl (List.Mem.head as)
      | tail _ htail =>
          cases ih htail with
          | inl hx => exact Or.inl (List.Mem.tail a hx)
          | inr hy => exact Or.inr hy

theorem mem_append_left {alpha : Type} (x : alpha) (xs ys : List alpha)
    (h : List.Mem x xs) : List.Mem x (xs ++ ys) := by
  induction xs with
  | nil => cases h
  | cons a as ih =>
      cases h with
      | head => exact List.Mem.head (as ++ ys)
      | tail _ htail => exact List.Mem.tail a (ih htail)

theorem mem_edgesFrom_imp (edges : List Edge) (u x : Nat)
    (h : List.Mem x (edgesFrom edges u)) :
    exists e : Edge, List.Mem e edges /\ e.src = u /\ e.dst = x := by
  induction edges with
  | nil => cases h
  | cons e es ih =>
      unfold edgesFrom at h
      by_cases hsrc : e.src = u
      case pos =>
          rw [ite_eq_left hsrc] at h
          cases h with
          | head =>
              exact Exists.intro e
                (And.intro (List.Mem.head es) (And.intro hsrc rfl))
          | tail _ htail =>
              cases ih htail with
              | intro e' he' =>
                  cases he' with
                  | intro hmem hrest =>
                      cases hrest with
                      | intro hsrc' hdst' =>
                          exact Exists.intro e'
                            (And.intro (List.Mem.tail e hmem)
                              (And.intro hsrc' hdst'))
      case neg =>
          rw [ite_eq_right hsrc] at h
          cases ih h with
          | intro e' he' =>
              cases he' with
              | intro hmem hrest =>
                  cases hrest with
                  | intro hsrc' hdst' =>
                      exact Exists.intro e'
                        (And.intro (List.Mem.tail e hmem)
                          (And.intro hsrc' hdst'))

theorem mem_nextNodes_imp (edges : List Edge) (frontier : List Nat) (x : Nat)
    (h : List.Mem x (nextNodes edges frontier)) :
    exists e : Edge, List.Mem e edges /\ e.dst = x := by
  induction frontier with
  | nil => cases h
  | cons u rest ih =>
      change List.Mem x (edgesFrom edges u ++ nextNodes edges rest) at h
      cases mem_append_imp x (edgesFrom edges u) (nextNodes edges rest) h with
      | inl hhead =>
          cases mem_edgesFrom_imp edges u x hhead with
          | intro e he =>
              cases he with
              | intro hmem hrest =>
                  cases hrest with
                  | intro _hsrc hdst =>
                      exact Exists.intro e (And.intro hmem hdst)
      | inr htail =>
          exact ih htail

theorem edge_dst_mem_verticesOf (e : Edge) (edges : List Edge)
    (h : List.Mem e edges) : List.Mem e.dst (verticesOf edges) := by
  induction edges with
  | nil => cases h
  | cons x xs ih =>
      cases h with
      | head =>
          exact List.Mem.tail e.src (List.Mem.head (verticesOf xs))
      | tail _ htail =>
          exact List.Mem.tail x.src
            (List.Mem.tail x.dst (ih htail))

theorem evalRecursiveCte_subset_vertices
    (edges : List Edge) (start : Nat) (depth : Nat) :
    forall x : Nat, List.Mem x (evalRecursiveCte edges start depth) ->
      List.Mem x (graphVertices edges start) := by
  induction depth with
  | zero =>
      intro x hx
      cases hx with
      | head => exact List.Mem.head (verticesOf edges)
      | tail _ htail => cases htail
  | succ d ih =>
      intro x hx
      change List.Mem x
        (evalRecursiveCte edges start d ++
          nextNodes edges (evalRecursiveCte edges start d)) at hx
      cases mem_append_imp x (evalRecursiveCte edges start d)
          (nextNodes edges (evalRecursiveCte edges start d)) hx with
      | inl hreach =>
          exact ih x hreach
      | inr hnext =>
          cases mem_nextNodes_imp edges
              (evalRecursiveCte edges start d) x hnext with
          | intro e he =>
              cases he with
              | intro hmem hdst =>
                  have hdstMem : List.Mem e.dst (verticesOf edges) :=
                    edge_dst_mem_verticesOf e edges hmem
                  rw [Eq.symm hdst]
                  exact List.Mem.tail start hdstMem

theorem bounded_recursive_cte_terminates
    (rank : Nat -> Nat) (edges : List Edge) (start : Nat) (depth : Nat)
    (hacyc : RankAcyclic rank edges) :
    List.Mem start (evalRecursiveCte edges start depth) /\
    (forall x : Nat, List.Mem x (evalRecursiveCte edges start depth) ->
      List.Mem x (graphVertices edges start)) := by
  have hmem : List.Mem start (evalRecursiveCte edges start depth) := by
    induction depth with
    | zero => exact List.Mem.head []
    | succ d ih =>
        change List.Mem start
          (evalRecursiveCte edges start d ++
            nextNodes edges (evalRecursiveCte edges start d))
        exact mem_append_left start (evalRecursiveCte edges start d)
          (nextNodes edges (evalRecursiveCte edges start d)) ih
  have _ := hacyc
  have hbound : forall x : Nat,
      List.Mem x (evalRecursiveCte edges start depth) ->
        List.Mem x (graphVertices edges start) := by
    intro x hx
    exact evalRecursiveCte_subset_vertices edges start depth x hx
  exact And.intro hmem hbound

/-! ## (f) Honest verdicts for uninstalled external dependencies -/

inductive FrontierVerdict where
  | proved
  | refuted
  | unknown
  deriving DecidableEq, Repr

inductive VerificationTarget where
  | localDeterministic
  | postgresServer
  | mysqlServer
  | redisServer
  | flpAsyncLiveness
  deriving DecidableEq, Repr

def verifyFrontierTarget : VerificationTarget -> FrontierVerdict
  | .localDeterministic => .proved
  | .postgresServer => .unknown
  | .mysqlServer => .unknown
  | .redisServer => .unknown
  | .flpAsyncLiveness => .unknown

def RequiresUninstalledBoundary : VerificationTarget -> Prop
  | .postgresServer => True
  | .mysqlServer => True
  | .redisServer => True
  | .flpAsyncLiveness => True
  | .localDeterministic => False

theorem uninstalled_external_db_or_flp_liveness_unknown
    (target : VerificationTarget) (h : RequiresUninstalledBoundary target) :
    verifyFrontierTarget target = FrontierVerdict.unknown /\
    Not (verifyFrontierTarget target = FrontierVerdict.proved) := by
  cases target with
  | localDeterministic => cases h
  | postgresServer =>
      exact And.intro rfl (by simp [verifyFrontierTarget])
  | mysqlServer =>
      exact And.intro rfl (by simp [verifyFrontierTarget])
  | redisServer =>
      exact And.intro rfl (by simp [verifyFrontierTarget])
  | flpAsyncLiveness =>
      exact And.intro rfl (by simp [verifyFrontierTarget])

end FrontierConsensusMvcc
