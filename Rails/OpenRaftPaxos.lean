import Std

namespace OpenRaftPaxos

/-! ## Five-shard majority quorum intersection -/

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
          cases x <;> cases y
          · simp only [trueCount, List.length_cons]
            exact Nat.le_succ_of_le hbound
          · simp only [trueCount, List.length_cons]
            omega
          · simp only [trueCount, List.length_cons]
            omega
          · have h0 := hno 0 (by simp)
            exfalso
            exact h0 (by simp)

theorem quorum_intersection_general (a b : List Bool)
    (hlen : a.length = b.length)
    (ha : a.length / 2 < trueCount a)
    (hb : b.length / 2 < trueCount b) :
    exists i : Nat, a[i]? = some true /\ b[i]? = some true := by
  by_cases hmiss : exists i : Nat, a[i]? = some true /\ b[i]? = some true
  · exact hmiss
  · exfalso
    have hno : forall i : Nat, a[i]? = some true ->
        Not (b[i]? = some true) := by
      intro i hai hbi
      exact hmiss ⟨i, hai, hbi⟩
    have hbound := no_shared_true_bound a b hlen hno
    omega

def maskList5 (m : Fin 5 -> Bool) : List Bool :=
  [m 0, m 1, m 2, m 3, m 4]

def countFin5 (m : Fin 5 -> Bool) : Nat :=
  trueCount (maskList5 m)

def mask5 (b0 b1 b2 b3 b4 : Bool) (i : Fin 5) : Bool :=
  if i = 0 then b0
  else if i = 1 then b1
  else if i = 2 then b2
  else if i = 3 then b3
  else b4

theorem fin5_cases (i : Fin 5) :
    i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 := by
  rcases i with ⟨n, hn⟩
  have hn' : n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 := by omega
  rcases hn' with rfl | rfl | rfl | rfl | rfl <;> simp

theorem quorum_intersection_five (q1 q2 : Fin 5 -> Bool)
    (h1 : countFin5 q1 >= 3) (h2 : countFin5 q2 >= 3) :
    exists i : Fin 5, q1 i = true /\ q2 i = true := by
  have hlen : (maskList5 q1).length = (maskList5 q2).length := rfl
  have h1t : trueCount (maskList5 q1) >= 3 := h1
  have h2t : trueCount (maskList5 q2) >= 3 := h2
  have h1' : (maskList5 q1).length / 2 < trueCount (maskList5 q1) := by
    have hlen5 : (maskList5 q1).length = 5 := rfl
    omega
  have h2' : (maskList5 q2).length / 2 < trueCount (maskList5 q2) := by
    have hlen5 : (maskList5 q2).length = 5 := rfl
    omega
  obtain ⟨i, hi1, hi2⟩ :=
    quorum_intersection_general (maskList5 q1) (maskList5 q2) hlen h1' h2'
  have hi5 : i < 5 := by
    by_cases hlt : i < (maskList5 q1).length
    · simpa [maskList5] using hlt
    · have hnone : (maskList5 q1)[i]? = none := List.getElem?_eq_none (by omega)
      rw [hnone] at hi1
      contradiction
  have hi0 : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 := by omega
  rcases hi0 with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by simpa [maskList5] using hi1, by simpa [maskList5] using hi2⟩
  · exact ⟨1, by simpa [maskList5] using hi1, by simpa [maskList5] using hi2⟩
  · exact ⟨2, by simpa [maskList5] using hi1, by simpa [maskList5] using hi2⟩
  · exact ⟨3, by simpa [maskList5] using hi1, by simpa [maskList5] using hi2⟩
  · exact ⟨4, by simpa [maskList5] using hi1, by simpa [maskList5] using hi2⟩

theorem countFin5_complement (m : Fin 5 -> Bool) :
    countFin5 m + countFin5 (fun i => !m i) = 5 := by
  cases h0 : m 0 <;> cases h1 : m 1 <;> cases h2 : m 2 <;>
    cases h3 : m 3 <;> cases h4 : m 4 <;>
    simp [countFin5, maskList5, trueCount, h0, h1, h2, h3, h4]

theorem exists_true_of_countFin5_ge_one (m : Fin 5 -> Bool)
    (h : countFin5 m >= 1) :
    exists i : Fin 5, m i = true := by
  by_cases h0 : m 0 = true
  · exact ⟨0, h0⟩
  by_cases h1 : m 1 = true
  · exact ⟨1, h1⟩
  by_cases h2 : m 2 = true
  · exact ⟨2, h2⟩
  by_cases h3 : m 3 = true
  · exact ⟨3, h3⟩
  by_cases h4 : m 4 = true
  · exact ⟨4, h4⟩
  exfalso
  have f0 : m 0 = false := by cases hv : m 0 <;> simp_all
  have f1 : m 1 = false := by cases hv : m 1 <;> simp_all
  have f2 : m 2 = false := by cases hv : m 2 <;> simp_all
  have f3 : m 3 = false := by cases hv : m 3 <;> simp_all
  have f4 : m 4 = false := by cases hv : m 4 <;> simp_all
  have hz : countFin5 m = 0 := by
    simp [countFin5, maskList5, trueCount, f0, f1, f2, f3, f4]
  omega

/-! ## Raft election safety and log matching -/

structure Candidate where
  id : Nat
  deriving DecidableEq, Repr

def voteMask (vote : Fin 5 -> Option Candidate) (c : Candidate) : Fin 5 -> Bool :=
  fun i => decide (vote i = some c)

theorem raft_election_safety_one_leader_per_term
    (vote : Fin 5 -> Option Candidate) (c1 c2 : Candidate)
    (h1 : countFin5 (voteMask vote c1) >= 3)
    (h2 : countFin5 (voteMask vote c2) >= 3) :
    c1 = c2 := by
  obtain ⟨i, hi1, hi2⟩ :=
    quorum_intersection_five (voteMask vote c1) (voteMask vote c2) h1 h2
  simp [voteMask] at hi1 hi2
  have hsome : some c1 = some c2 := by rw [← hi1, ← hi2]
  exact Option.some.inj hsome

structure LogEntry where
  index : Nat
  term : Nat
  value : Nat
  prevKeys : List (Prod Nat Nat)
  deriving DecidableEq, Repr

def entryKey (e : LogEntry) : Prod Nat Nat :=
  (e.index, e.term)

def logKeys (es : List LogEntry) : List (Prod Nat Nat) :=
  es.map entryKey

def validLog (es : List LogEntry) : Prop :=
  (forall (j : Nat) (e : LogEntry), es[j]? = some e -> e.index = j) /\
  (forall (j : Nat) (e : LogEntry), es[j]? = some e ->
      e.prevKeys = logKeys (es.take j))

def uniqueByIndexTerm (es : List LogEntry) : Prop :=
  forall (e1 e2 : LogEntry), e1 ∈ es -> e2 ∈ es ->
    e1.index = e2.index -> e1.term = e2.term -> e1 = e2

def RaftLogInvariant (l1 l2 : List LogEntry) : Prop :=
  validLog l1 /\ validLog l2 /\ uniqueByIndexTerm (l1 ++ l2)

def HasEntryAt (es : List LogEntry) (index term : Nat) : Prop :=
  exists e : LogEntry, es[index]? = some e /\ e.index = index /\ e.term = term

theorem entries_eq_of_keys_eq_aux
    (combined : List LogEntry) (a b : List LogEntry)
    (ha : forall e : LogEntry, e ∈ a -> e ∈ combined)
    (hb : forall e : LogEntry, e ∈ b -> e ∈ combined)
    (huniq : uniqueByIndexTerm combined)
    (hkeys : logKeys a = logKeys b) :
    a = b := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => rfl
      | cons _ _ => simp [logKeys] at hkeys
  | cons x xs ih =>
      cases b with
      | nil => simp [logKeys] at hkeys
      | cons y ys =>
          simp [logKeys] at hkeys
          obtain ⟨hkey, htail⟩ := hkeys
          have hpair := Prod.mk.inj hkey
          have hxy : x = y :=
            huniq x y (ha x (by simp)) (hb y (by simp)) hpair.1 hpair.2
          cases hxy
          have ha' : forall e : LogEntry, e ∈ xs -> e ∈ combined := by
            intro e he
            exact ha e (List.mem_cons_of_mem x he)
          have hb' : forall e : LogEntry, e ∈ ys -> e ∈ combined := by
            intro e he
            exact hb e (List.mem_cons_of_mem x he)
          have htailEq : xs = ys := ih ys ha' hb' htail
          rw [htailEq]

theorem entries_eq_of_keys_eq
    (l1 l2 : List LogEntry) (n : Nat)
    (huniq : uniqueByIndexTerm (l1 ++ l2))
    (hkeys : logKeys (l1.take n) = logKeys (l2.take n)) :
    l1.take n = l2.take n := by
  apply entries_eq_of_keys_eq_aux (l1 ++ l2) (l1.take n) (l2.take n)
  · intro e he
    exact List.mem_append_left l2 (List.mem_of_mem_take he)
  · intro e he
    exact List.mem_append_right l1 (List.mem_of_mem_take he)
  · exact huniq
  · exact hkeys

theorem raft_log_matching_property
    (l1 l2 : List LogEntry) (index term : Nat)
    (hinv : RaftLogInvariant l1 l2)
    (h1 : HasEntryAt l1 index term)
    (h2 : HasEntryAt l2 index term) :
    l1.take (index + 1) = l2.take (index + 1) := by
  obtain ⟨hv1, hv2, huniq⟩ := hinv
  obtain ⟨e1, hget1, hidx1, hterm1⟩ := h1
  obtain ⟨e2, hget2, hidx2, hterm2⟩ := h2
  have he1_mem : e1 ∈ l1 := by
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hget1
    rw [← heq]
    exact List.getElem_mem hlt
  have he2_mem : e2 ∈ l2 := by
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hget2
    rw [← heq]
    exact List.getElem_mem hlt
  have heq : e1 = e2 := by
    apply huniq e1 e2
    · exact List.mem_append_left l2 he1_mem
    · exact List.mem_append_right l1 he2_mem
    · exact hidx1.trans hidx2.symm
    · exact hterm1.trans hterm2.symm
  have hprev1 : e1.prevKeys = logKeys (l1.take index) := hv1.2 index e1 hget1
  have hprev2 : e2.prevKeys = logKeys (l2.take index) := hv2.2 index e2 hget2
  have hkeys : logKeys (l1.take index) = logKeys (l2.take index) := by
    rw [← hprev1, ← hprev2, heq]
  have hprefix : l1.take index = l2.take index :=
    entries_eq_of_keys_eq l1 l2 index huniq hkeys
  rw [List.take_add_one, List.take_add_one, hprefix, hget1, hget2, heq]

/-! ## Single-decree Paxos ballot safety -/

abbrev Ballot := Nat

structure PaxosAcceptor where
  promised : Ballot
  accepted : Option (Prod Ballot Nat)
  deriving DecidableEq, Repr

def AcceptedAt (a : PaxosAcceptor) (b : Ballot) (v : Nat) : Prop :=
  a.accepted = some (Prod.mk b v)

def PaxosAcceptQuorum (s : Fin 5 -> PaxosAcceptor) (mask : Fin 5 -> Bool)
    (b : Ballot) (v : Nat) : Prop :=
  countFin5 mask >= 3 /\
  forall i : Fin 5, mask i = true -> AcceptedAt (s i) b v

def PaxosPromiseQuorum (s : Fin 5 -> PaxosAcceptor) (mask : Fin 5 -> Bool)
    (b2 : Ballot) : Prop :=
  countFin5 mask >= 3 /\
  forall i : Fin 5, mask i = true -> (s i).promised <= b2

def PrepareProposal (s : Fin 5 -> PaxosAcceptor) (mask : Fin 5 -> Bool)
    (b1 : Ballot) (v : Nat) : Prop :=
  (exists i : Fin 5, mask i = true /\
      (exists b : Ballot, AcceptedAt (s i) b v /\ b >= b1)) /\
  (forall i : Fin 5, mask i = true ->
      forall b : Ballot, forall w : Nat,
        AcceptedAt (s i) b w -> b >= b1 -> w = v)

def AcceptedAgreementFrom (s : Fin 5 -> PaxosAcceptor)
    (mask : Fin 5 -> Bool) (b1 : Ballot) (v1 : Nat) : Prop :=
  forall i : Fin 5, mask i = true ->
    match (s i).accepted with
    | none => True
    | some p => p.1 >= b1 -> p.2 = v1

theorem paxos_value_agreement_across_ballots
    (s : Fin 5 -> PaxosAcceptor) (accMask promMask : Fin 5 -> Bool)
    (b1 b2 : Ballot) (v1 : Nat)
    (_hb : b1 < b2)
    (hacc : PaxosAcceptQuorum s accMask b1 v1)
    (hprom : PaxosPromiseQuorum s promMask b2)
    (hConsistent : AcceptedAgreementFrom s promMask b1 v1) :
    (exists i : Fin 5, accMask i = true /\ promMask i = true /\
        AcceptedAt (s i) b1 v1 /\ (s i).promised <= b2) /\
    PrepareProposal s promMask b1 v1 := by
  have haccMask : countFin5 accMask >= 3 := hacc.1
  have hpromMask : countFin5 promMask >= 3 := hprom.1
  obtain ⟨i, hiAcc, hiProm⟩ :=
    quorum_intersection_five accMask promMask haccMask hpromMask
  have h_i_acc : AcceptedAt (s i) b1 v1 := hacc.2 i hiAcc
  have h_i_prom : (s i).promised <= b2 := hprom.2 i hiProm
  have hobs : exists j : Fin 5, promMask j = true /\
      (exists b : Ballot, AcceptedAt (s j) b v1 /\ b >= b1) :=
    ⟨i, hiProm, b1, h_i_acc, Nat.le_refl b1⟩
  have hval : forall j : Fin 5, promMask j = true ->
      forall b : Ballot, forall w : Nat,
        AcceptedAt (s j) b w -> b >= b1 -> w = v1 := by
    intro j hj b w ha hb
    have hc := hConsistent j hj
    unfold AcceptedAt at ha
    rw [ha] at hc
    exact hc hb
  exact ⟨⟨i, hiAcc, hiProm, h_i_acc, h_i_prom⟩, hobs, hval⟩

/-! ## Five-shard replicated state, crash tolerance and minority safety -/

structure Cluster5 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  deriving DecidableEq, Repr

def Cluster5.get (c : Cluster5) (i : Fin 5) : Nat :=
  if i = 0 then c.v0
  else if i = 1 then c.v1
  else if i = 2 then c.v2
  else if i = 3 then c.v3
  else c.v4

def applyWrite (c : Cluster5) (mask : Fin 5 -> Bool) (v : Nat) : Cluster5 :=
  { v0 := if mask 0 then v else c.v0,
    v1 := if mask 1 then v else c.v1,
    v2 := if mask 2 then v else c.v2,
    v3 := if mask 3 then v else c.v3,
    v4 := if mask 4 then v else c.v4 }

def quorumThresholdFive : Nat := 3

def canCommit (mask : Fin 5 -> Bool) : Prop :=
  countFin5 mask >= quorumThresholdFive

def tryWriteWithThreshold (threshold : Nat) (c : Cluster5)
    (mask : Fin 5 -> Bool) (v : Nat) : Cluster5 :=
  if countFin5 mask >= threshold then applyWrite c mask v else c

def tryWrite (c : Cluster5) (mask : Fin 5 -> Bool) (v : Nat) : Cluster5 :=
  if countFin5 mask >= quorumThresholdFive then applyWrite c mask v else c

def readVersion (c : Cluster5) (mask : Fin 5 -> Bool) : Nat :=
  max (if mask 0 then c.get 0 else 0)
    (max (if mask 1 then c.get 1 else 0)
      (max (if mask 2 then c.get 2 else 0)
        (max (if mask 3 then c.get 3 else 0)
          (if mask 4 then c.get 4 else 0))))

def healthyMask (crashed : Fin 5 -> Bool) : Fin 5 -> Bool :=
  fun i => !crashed i

theorem applyWrite_get_eq (c : Cluster5) (mask : Fin 5 -> Bool)
    (v : Nat) (i : Fin 5) (hi : mask i = true) :
    (applyWrite c mask v).get i = v := by
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    simp [applyWrite, Cluster5.get, hi]

theorem applyWrite_get_of_false (c : Cluster5) (mask : Fin 5 -> Bool)
    (v : Nat) (i : Fin 5) (hi : mask i = false) :
    (applyWrite c mask v).get i = c.get i := by
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    simp [applyWrite, Cluster5.get, hi]

theorem le_max5_0 (a b c d e : Nat) : a <= max a (max b (max c (max d e))) :=
  Nat.le_max_left _ _

theorem le_max5_1 (a b c d e : Nat) : b <= max a (max b (max c (max d e))) :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)

theorem le_max5_2 (a b c d e : Nat) : c <= max a (max b (max c (max d e))) :=
  Nat.le_trans (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

theorem le_max5_3 (a b c d e : Nat) : d <= max a (max b (max c (max d e))) :=
  Nat.le_trans (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

theorem le_max5_4 (a b c d e : Nat) : e <= max a (max b (max c (max d e))) :=
  Nat.le_trans (Nat.le_max_right _ _)
    (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

theorem readVersion_ge_of_member (c : Cluster5) (mask : Fin 5 -> Bool)
    (i : Fin 5) (hi : mask i = true) (bound : Nat)
    (hbound : bound <= c.get i) :
    bound <= readVersion c mask := by
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · rw [readVersion]
    simp [hi]
    exact Nat.le_trans hbound
      (le_max5_0 (c.get 0) (if mask 1 then c.get 1 else 0)
        (if mask 2 then c.get 2 else 0)
        (if mask 3 then c.get 3 else 0)
        (if mask 4 then c.get 4 else 0))
  · rw [readVersion]
    simp [hi]
    exact Nat.le_trans hbound
      (le_max5_1 (if mask 0 then c.get 0 else 0) (c.get 1)
        (if mask 2 then c.get 2 else 0)
        (if mask 3 then c.get 3 else 0)
        (if mask 4 then c.get 4 else 0))
  · rw [readVersion]
    simp [hi]
    exact Nat.le_trans hbound
      (le_max5_2 (if mask 0 then c.get 0 else 0)
        (if mask 1 then c.get 1 else 0) (c.get 2)
        (if mask 3 then c.get 3 else 0)
        (if mask 4 then c.get 4 else 0))
  · rw [readVersion]
    simp [hi]
    exact Nat.le_trans hbound
      (le_max5_3 (if mask 0 then c.get 0 else 0)
        (if mask 1 then c.get 1 else 0)
        (if mask 2 then c.get 2 else 0) (c.get 3)
        (if mask 4 then c.get 4 else 0))
  · rw [readVersion]
    simp [hi]
    exact Nat.le_trans hbound
      (le_max5_4 (if mask 0 then c.get 0 else 0)
        (if mask 1 then c.get 1 else 0)
        (if mask 2 then c.get 2 else 0)
        (if mask 3 then c.get 3 else 0) (c.get 4))

theorem five_shard_tolerates_two_crashes
    (crashed : Fin 5 -> Bool) (hcrash : countFin5 crashed <= 2)
    (c : Cluster5) (version : Nat) :
    countFin5 (healthyMask crashed) >= 3 /\
    canCommit (healthyMask crashed) /\
    (forall i : Fin 5, healthyMask crashed i = true ->
      (applyWrite c (healthyMask crashed) version).get i = version) /\
    version <= readVersion (tryWrite c (healthyMask crashed) version)
      (healthyMask crashed) := by
  have hcomp := countFin5_complement crashed
  have hhealthy : countFin5 (healthyMask crashed) >= 3 := by
    have hdef : healthyMask crashed = fun i => !crashed i := rfl
    rw [hdef, ← hcomp] at *
    omega
  have hcan : canCommit (healthyMask crashed) := hhealthy
  have hif : countFin5 (healthyMask crashed) >= quorumThresholdFive := hhealthy
  have hwrite : tryWrite c (healthyMask crashed) version =
      applyWrite c (healthyMask crashed) version := by
    unfold tryWrite
    rw [ite_eq_left hif]
  obtain ⟨i, hi⟩ := exists_true_of_countFin5_ge_one (healthyMask crashed)
    (by omega)
  have hget : (applyWrite c (healthyMask crashed) version).get i = version :=
    applyWrite_get_eq c (healthyMask crashed) version i hi
  have hread : version <=
      readVersion (applyWrite c (healthyMask crashed) version)
        (healthyMask crashed) := by
    apply readVersion_ge_of_member
      (applyWrite c (healthyMask crashed) version) (healthyMask crashed)
      i hi version
    rw [hget]
    exact Nat.le_refl version
  refine ⟨hhealthy, hcan, ?_, ?_⟩
  · intro j hj
    exact applyWrite_get_eq c (healthyMask crashed) version j hj
  · rw [hwrite]
    exact hread

def ElectedCandidateOn (votes : Fin 5 -> Option Candidate)
    (candidate : Candidate) (mask : Fin 5 -> Bool) : Prop :=
  countFin5 mask >= quorumThresholdFive /\
  forall i : Fin 5, mask i = true -> votes i = some candidate

theorem minority_split_brain_impossible
    (minority : Fin 5 -> Bool) (hm : countFin5 minority <= 2)
    (c : Cluster5) (version : Nat)
    (votes : Fin 5 -> Option Candidate) (candidate : Candidate) :
    Not (canCommit minority) /\
    tryWrite c minority version = c /\
    Not (ElectedCandidateOn votes candidate minority) := by
  have hnot : Not (countFin5 minority >= quorumThresholdFive) := by
    intro hge
    unfold quorumThresholdFive at hge
    omega
  have hnoCommit : Not (canCommit minority) := by
    unfold canCommit
    exact hnot
  have hnoop : tryWrite c minority version = c := by
    unfold tryWrite
    rw [ite_eq_right hnot]
  have hnoElect : Not (ElectedCandidateOn votes candidate minority) := by
    intro he
    exact hnot he.1
  exact ⟨hnoCommit, hnoop, hnoElect⟩

theorem unsafe_two_of_five_split_brain_exists :
    exists (v1 v2 : Nat) (m1 m2 : Fin 5 -> Bool),
      Not (v1 = v2) /\
      countFin5 m1 >= 2 /\
      countFin5 m2 >= 2 /\
      (forall i : Fin 5, Not (m1 i = true /\ m2 i = true)) := by
  refine ⟨1, 2, mask5 true true false false false,
    mask5 false false true true false, ?_⟩
  decide +kernel

end OpenRaftPaxos
