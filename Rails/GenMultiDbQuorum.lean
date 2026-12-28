import Std

namespace GenMultiDbQuorum

/-! ## Quorum intersection -/

/-- Number of true entries in a boolean mask. -/
def trueCount : List Bool → Nat
  | [] => 0
  | true :: xs => trueCount xs + 1
  | false :: xs => trueCount xs

/-- Two equal-length boolean masks with no shared true index together contain at
most n true entries. -/
theorem no_shared_true_bound (a b : List Bool) (hlen : a.length = b.length)
    (hno : ∀ i : Nat, a[i]? = some true → b[i]? ≠ some true) :
    trueCount a + trueCount b ≤ a.length := by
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
          have htail : ∀ i : Nat, xs[i]? = some true → ys[i]? ≠ some true := by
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

/-- General quorum intersection: any two boolean masks of common length n with
more than n / 2 true entries share at least one true index. -/
theorem quorum_intersection_general (a b : List Bool)
    (hlen : a.length = b.length)
    (ha : a.length / 2 < trueCount a)
    (hb : b.length / 2 < trueCount b) :
    ∃ i : Nat, a[i]? = some true ∧ b[i]? = some true := by
  by_cases hmiss : ∃ i : Nat, a[i]? = some true ∧ b[i]? = some true
  · exact hmiss
  · exfalso
    have hno : ∀ i : Nat, a[i]? = some true → b[i]? ≠ some true := by
      intro i hai hbi
      exact hmiss ⟨i, hai, hbi⟩
    have hbound := no_shared_true_bound a b hlen hno
    omega

/-- Number of active shards in a three-shard mask. -/
def countFin3 (m : Fin 3 → Bool) : Nat :=
  (if m 0 then 1 else 0) + (if m 1 then 1 else 0) + (if m 2 then 1 else 0)

/-- Every element of Fin 3 is one of 0, 1 or 2. -/
theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨n, _⟩
  have hn : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hn with rfl | rfl | rfl <;> simp

/-- Concrete three-shard quorum intersection: any two masks with at least two
active shards intersect. -/
theorem quorum_intersection_three (m1 m2 : Fin 3 → Bool)
    (h1 : countFin3 m1 ≥ 2) (h2 : countFin3 m2 ≥ 2) :
    ∃ i : Fin 3, m1 i = true ∧ m2 i = true := by
  by_cases hmiss : ∃ i : Fin 3, m1 i = true ∧ m2 i = true
  · exact hmiss
  · exfalso
    have hn0 : ¬ (m1 0 = true ∧ m2 0 = true) := fun h => hmiss ⟨0, h⟩
    have hn1 : ¬ (m1 1 = true ∧ m2 1 = true) := fun h => hmiss ⟨1, h⟩
    have hn2 : ¬ (m1 2 = true ∧ m2 2 = true) := fun h => hmiss ⟨2, h⟩
    cases h10 : m1 0 <;> cases h11 : m1 1 <;> cases h12 : m1 2 <;>
      cases h20 : m2 0 <;> cases h21 : m2 1 <;> cases h22 : m2 2 <;>
      simp_all [countFin3] <;> omega

/-! ## Three-shard majority quorum replication model -/

/-- Version stored on each of the three shards. -/
structure Cluster where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  deriving DecidableEq, Repr

/-- Version stored on a given shard. -/
def Cluster.get (c : Cluster) (i : Fin 3) : Nat :=
  if i = 0 then c.v0 else if i = 1 then c.v1 else c.v2

/-- Write v to every shard selected by mask. -/
def applyWrite (c : Cluster) (mask : Fin 3 → Bool) (v : Nat) : Cluster :=
  { v0 := if mask 0 then v else c.v0,
    v1 := if mask 1 then v else c.v1,
    v2 := if mask 2 then v else c.v2 }

/-- Build a mask from three explicit booleans. -/
def mask3 (b0 b1 b2 : Bool) (i : Fin 3) : Bool :=
  if i = 0 then b0 else if i = 1 then b1 else b2

/-- Mask containing exactly one shard. -/
def singleMask (i : Fin 3) : Fin 3 → Bool :=
  fun j => decide (j = i)

/-- Mask containing every shard except one. -/
def otherMask (i : Fin 3) : Fin 3 → Bool :=
  fun j => decide (j ≠ i)

/-- Majority threshold for three shards. -/
def quorumThreshold : Nat := 2

/-- A mask may commit if it contains a majority quorum. -/
def canCommit (mask : Fin 3 → Bool) : Prop :=
  countFin3 mask ≥ quorumThreshold

/-- Quorum-gated write: apply the write only when the mask is a majority. -/
def tryWrite (c : Cluster) (mask : Fin 3 → Bool) (v : Nat) : Cluster :=
  if countFin3 mask ≥ quorumThreshold then applyWrite c mask v else c

/-- Version returned by reading the maximum version across the read mask. -/
def readVersion (c : Cluster) (mask : Fin 3 → Bool) : Nat :=
  max (if mask 0 then c.get 0 else 0)
    (max (if mask 1 then c.get 1 else 0)
      (if mask 2 then c.get 2 else 0))

/-- A written quorum member returns its new version from applyWrite. -/
theorem applyWrite_get_eq (c : Cluster) (mask : Fin 3 → Bool) (v : Nat)
    (i : Fin 3) (hi : mask i = true) :
    (applyWrite c mask v).get i = v := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp [applyWrite, Cluster.get, hi]

/-- A shard outside the write mask keeps its previous version. -/
theorem applyWrite_get_of_false (c : Cluster) (mask : Fin 3 → Bool) (v : Nat)
    (i : Fin 3) (hi : mask i = false) :
    (applyWrite c mask v).get i = c.get i := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp [applyWrite, Cluster.get, hi]

/-- Every coordinate of a three-way maximum bounds the maximum from below. -/
theorem le_max3_left (a b c : Nat) : a ≤ max a (max b c) :=
  Nat.le_max_left a (max b c)

theorem le_max3_mid (a b c : Nat) : b ≤ max a (max b c) :=
  Nat.le_trans (Nat.le_max_left b c) (Nat.le_max_right a (max b c))

theorem le_max3_right (a b c : Nat) : c ≤ max a (max b c) :=
  Nat.le_trans (Nat.le_max_right b c) (Nat.le_max_right a (max b c))

/-- Any majority write followed by any majority read observes at least the
written version. -/
theorem majority_quorum_read_sees_latest_write
    (wmask rmask : Fin 3 → Bool) (v : Nat) (c : Cluster)
    (hw : countFin3 wmask ≥ 2) (hr : countFin3 rmask ≥ 2) :
    v ≤ readVersion (applyWrite c wmask v) rmask := by
  obtain ⟨i, hwi, hri⟩ := quorum_intersection_three wmask rmask hw hr
  have hget : (applyWrite c wmask v).get i = v := applyWrite_get_eq c wmask v i hwi
  rcases fin3_cases i with rfl | rfl | rfl
  · have h0 : (if rmask 0 = true then (applyWrite c wmask v).get 0 else 0) = v := by
      simp [hri, hget]
    rw [readVersion]
    simp only [h0]
    exact le_max3_left v (if rmask 1 then (applyWrite c wmask v).get 1 else 0)
      (if rmask 2 then (applyWrite c wmask v).get 2 else 0)
  · have h1 : (if rmask 1 = true then (applyWrite c wmask v).get 1 else 0) = v := by
      simp [hri, hget]
    rw [readVersion]
    simp only [h1]
    exact le_max3_mid (if rmask 0 then (applyWrite c wmask v).get 0 else 0) v
      (if rmask 2 then (applyWrite c wmask v).get 2 else 0)
  · have h2 : (if rmask 2 = true then (applyWrite c wmask v).get 2 else 0) = v := by
      simp [hri, hget]
    rw [readVersion]
    simp only [h2]
    exact le_max3_right (if rmask 0 then (applyWrite c wmask v).get 0 else 0)
      (if rmask 1 then (applyWrite c wmask v).get 1 else 0) v

/-- The two remaining healthy shards form a majority quorum. -/
def healthyMask (crashed : Fin 3) : Fin 3 → Bool :=
  fun i => decide (i ≠ crashed)

theorem healthy_mask_count (crashed : Fin 3) :
    countFin3 (healthyMask crashed) = 2 := by
  rcases fin3_cases crashed with rfl | rfl | rfl <;> decide +kernel

/-- One crashed/stale shard is tolerated: the two healthy shards commit a new
version while the crashed shard keeps its stale version, and any majority read
still returns at least the committed version. -/
theorem single_shard_crash_tolerated
    (c : Cluster) (crashed : Fin 3) (staleVersion freshVersion : Nat)
    (rmask : Fin 3 → Bool) (hr : countFin3 rmask ≥ 2)
    (hcrashedStale : c.get crashed = staleVersion)
    (hfresh : staleVersion < freshVersion) :
    let wmask := healthyMask crashed
    let c' := applyWrite c wmask freshVersion
    countFin3 wmask = 2 ∧
    wmask crashed = false ∧
    c'.get crashed = staleVersion ∧
    staleVersion < freshVersion ∧
    freshVersion ≤ readVersion c' rmask := by
  have hmaj : countFin3 (healthyMask crashed) = 2 := healthy_mask_count crashed
  have hnot : healthyMask crashed crashed = false := by simp [healthyMask]
  have hstale : (applyWrite c (healthyMask crashed) freshVersion).get crashed =
      staleVersion := by
    rw [applyWrite_get_of_false c (healthyMask crashed) freshVersion crashed hnot]
    exact hcrashedStale
  have hread : freshVersion ≤
      readVersion (applyWrite c (healthyMask crashed) freshVersion) rmask :=
    majority_quorum_read_sees_latest_write (healthyMask crashed) rmask
      freshVersion c (by omega) hr
  exact ⟨hmaj, hnot, hstale, hfresh, hread⟩

/-- A minority partition of at most one shard cannot commit, so it cannot
produce a divergent committed version (CAP safety over minority availability). -/
theorem minority_partition_unavailable_no_split_brain
    (c : Cluster) (minority majority : Fin 3 → Bool) (vMinor vMajor : Nat)
    (hmin : countFin3 minority ≤ 1) :
    ¬ canCommit minority ∧
    tryWrite c minority vMinor = c ∧
    tryWrite (tryWrite c minority vMinor) majority vMajor =
      tryWrite c majority vMajor := by
  have hnot : ¬ countFin3 minority ≥ quorumThreshold := by
    simp only [quorumThreshold]
    omega
  have hnoop : tryWrite c minority vMinor = c := by
    simp [tryWrite, hnot]
  exact ⟨hnot, hnoop, by rw [hnoop]⟩

/-- Writing only one shard (not a quorum) allows a subsequent two-shard read
that avoids it to return the stale version. -/
theorem non_quorum_write_loses_linearizability :
    ∃ (c : Cluster) (writeMask readMask : Fin 3 → Bool) (v : Nat),
      countFin3 writeMask = 1 ∧
      countFin3 readMask = 2 ∧
      readVersion (applyWrite c writeMask v) readMask = 1 ∧
      readVersion (applyWrite c writeMask v) readMask < v := by
  refine ⟨{ v0 := 1, v1 := 1, v2 := 1 }, singleMask 0, otherMask 0, 2, ?_⟩
  decide +kernel

end GenMultiDbQuorum
