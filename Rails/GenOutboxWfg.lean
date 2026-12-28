import Std

namespace GenOutboxWfg

/-! ### General finite wait-for graphs under a strict resource order -/

inductive WfgPath (edges : List (Nat × Nat)) : Nat → Nat → Prop where
  | edge {a b : Nat} : (a, b) ∈ edges → WfgPath edges a b
  | trans {a b c : Nat} : WfgPath edges a b → WfgPath edges b c → WfgPath edges a c

theorem wfgPath_rank_lt {edges : List (Nat × Nat)} {rank : Nat → Nat}
    (horder : ∀ e ∈ edges, rank e.1 < rank e.2) :
    ∀ {a b : Nat}, WfgPath edges a b → rank a < rank b := by
  intro a b h
  induction h with
  | edge he => exact horder _ he
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

structure WaitForGraph where
  resources : List Nat
  rank : Nat → Nat
  edges : List (Nat × Nat)

def WellOrdered (g : WaitForGraph) : Prop :=
  ∀ e ∈ g.edges, e.1 ∈ g.resources ∧ e.2 ∈ g.resources ∧ g.rank e.1 < g.rank e.2

def WellOrderedB (g : WaitForGraph) : Bool :=
  g.edges.all (fun e =>
    decide (e.1 ∈ g.resources) && decide (e.2 ∈ g.resources) &&
      decide (g.rank e.1 < g.rank e.2))

theorem wellOrdered_of_bool (g : WaitForGraph) (h : WellOrderedB g = true) :
    WellOrdered g := by
  intro e he
  unfold WellOrderedB at h
  rw [List.all_eq_true] at h
  have hh := h e he
  simp only [Bool.and_eq_true] at hh
  exact ⟨of_decide_eq_true hh.1.1, of_decide_eq_true hh.1.2,
    of_decide_eq_true hh.2⟩

def Blocked (g : WaitForGraph) (r : Nat) : Prop :=
  ∃ s : Nat, (r, s) ∈ g.edges

def Unblocked (g : WaitForGraph) (r : Nat) : Prop :=
  ¬ Blocked g r

theorem exists_max_rank_mem (rank : Nat → Nat) :
    ∀ xs : List Nat, xs ≠ [] →
      ∃ m ∈ xs, ∀ x ∈ xs, rank x ≤ rank m := by
  intro xs
  induction xs with
  | nil => intro h; exact absurd rfl h
  | cons y ys ih =>
      intro _
      cases ys with
      | nil =>
          refine ⟨y, by simp, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with heq | hnil
          · rw [heq]
            exact Nat.le_refl (rank y)
          · cases hnil
      | cons z zs =>
          have hne : z :: zs ≠ [] := by simp
          rcases ih hne with ⟨m, hm, hmax⟩
          by_cases hle : rank y ≤ rank m
          · refine ⟨m, by simp [hm], ?_⟩
            intro x hx
            rcases List.mem_cons.mp hx with heq | hxs
            · rw [heq]
              exact hle
            · exact hmax x hxs
          · refine ⟨y, by simp, ?_⟩
            intro x hx
            rcases List.mem_cons.mp hx with heq | hxs
            · rw [heq]
              exact Nat.le_refl (rank y)
            · have hgt : rank m < rank y := by omega
              exact Nat.le_trans (hmax x hxs) (Nat.le_of_lt hgt)

theorem strict_order_no_cycle (g : WaitForGraph)
    (horder : WellOrdered g) :
    ∀ r : Nat, ¬ WfgPath g.edges r r := by
  intro r hpath
  have hlt : g.rank r < g.rank r :=
    wfgPath_rank_lt (edges := g.edges) (rank := g.rank)
      (fun e he => (horder e he).2.2) hpath
  exact Nat.lt_irrefl (g.rank r) hlt

theorem strict_order_unblocked_holder (g : WaitForGraph)
    (hne : g.resources ≠ [])
    (horder : WellOrdered g) :
    ∃ r ∈ g.resources, Unblocked g r := by
  rcases exists_max_rank_mem g.rank g.resources hne with ⟨m, hm, hmax⟩
  refine ⟨m, hm, ?_⟩
  intro hblocked
  rcases hblocked with ⟨s, hs⟩
  have hord := horder (m, s) hs
  have hlt : g.rank m < g.rank s := hord.2.2
  have hle : g.rank s ≤ g.rank m := hmax s hord.2.1
  exact Nat.lt_irrefl (g.rank m) (Nat.lt_of_lt_of_le hlt hle)

/-- Strict resource ordering makes the general N-resource wait-for graph
    acyclic and guarantees that a maximal-rank holder is unblocked. -/
theorem strict_order_acyclic_no_deadlock (g : WaitForGraph)
    (hne : g.resources ≠ [])
    (horder : WellOrdered g) :
    (∀ r : Nat, ¬ WfgPath g.edges r r) ∧
      ∃ r ∈ g.resources, Unblocked g r :=
  ⟨strict_order_no_cycle g horder, strict_order_unblocked_holder g hne horder⟩

/-! ### Concrete cyclic hold-and-wait over resources `0 .. k-1` -/

def cycleRequest (k i : Nat) : Nat :=
  (i + 1) % k

def cycleHeld (k : Nat) : List Nat :=
  List.range k

def cycleEdges (k : Nat) : List (Nat × Nat) :=
  (List.range k).map (fun i => (i, cycleRequest k i))

def cycleEnabled (k i : Nat) : Prop :=
  i < k ∧ cycleRequest k i ∉ cycleHeld k

theorem cycleRequest_mem_cycleHeld (k i : Nat) (hk : 0 < k) :
    cycleRequest k i ∈ cycleHeld k := by
  unfold cycleRequest cycleHeld
  rw [List.mem_range]
  exact Nat.mod_lt (i + 1) hk

/-- Every holder `i < k` waits for `(i + 1) % k`, which is itself held by
    another thread in `0 .. k-1`, so no acquisition transition is enabled. -/
theorem wfg_cycle_implies_deadlock (k : Nat) (hk : 0 < k) :
    (∀ i < k, ¬ cycleEnabled k i) ∧
      (∀ i < k, cycleRequest k i ∈ cycleHeld k) := by
  constructor
  · intro i _ h
    exact h.2 (cycleRequest_mem_cycleHeld k i hk)
  · intro i _
    exact cycleRequest_mem_cycleHeld k i hk

/-! ### Non-transactional outbox crash counterexample -/

structure OutboxState where
  committed : List Nat
  outbox : List Nat
  published : List Nat
  crashed : Bool
  deriving DecidableEq, Repr

def noOutboxInitial : OutboxState :=
  { committed := [], outbox := [], published := [], crashed := false }

def commitNoOutbox (id : Nat) (s : OutboxState) : OutboxState :=
  { s with committed := id :: s.committed }

def crashProcess (s : OutboxState) : OutboxState :=
  { s with crashed := true }

def publishBroker (id : Nat) (s : OutboxState) : OutboxState :=
  if s.crashed then s else { s with published := id :: s.published }

theorem no_outbox_crash_loses_any_message (id : Nat) :
    let s1 := commitNoOutbox id noOutboxInitial
    let s2 := crashProcess s1
    let s3 := publishBroker id s2
    id ∈ s3.committed ∧ id ∉ s3.outbox ∧ id ∉ s3.published ∧ s3.crashed = true := by
  simp [commitNoOutbox, crashProcess, publishBroker, noOutboxInitial]

/-- A database commit followed by a crash before broker publication leaves
    the committed record permanently unpublished without an outbox row. -/
theorem no_outbox_crash_loses_message :
    let s1 := commitNoOutbox 1 noOutboxInitial
    let s2 := crashProcess s1
    let s3 := publishBroker 1 s2
    1 ∈ s3.committed ∧ 1 ∉ s3.outbox ∧ 1 ∉ s3.published ∧ s3.crashed = true := by
  decide

/-! ### Transactional outbox preserves delivery -/

structure Tx where
  id : Nat
  data : Nat
  deriving DecidableEq, Repr

structure OutboxRow where
  txId : Nat
  data : Nat
  deriving DecidableEq, Repr

structure TxState where
  committed : List Tx
  durableOutbox : List OutboxRow
  crashed : Bool
  deriving DecidableEq, Repr

def emptyTxState : TxState :=
  { committed := [], durableOutbox := [], crashed := false }

def OutboxBacked (s : TxState) : Prop :=
  ∀ tx : Tx, tx ∈ s.committed →
    ∃ row : OutboxRow, row ∈ s.durableOutbox ∧ row.txId = tx.id

def atomicOutboxTx (id data : Nat) (s : TxState) : TxState :=
  { s with committed := { id := id, data := data } :: s.committed,
           durableOutbox := { txId := id, data := data } :: s.durableOutbox }

def crashTx (s : TxState) : TxState :=
  { s with crashed := true }

theorem outboxBacked_empty : OutboxBacked emptyTxState := by
  intro tx htx
  cases htx

theorem outboxBacked_crash (s : TxState) (h : OutboxBacked s) :
    OutboxBacked (crashTx s) := by
  intro tx htx
  exact h tx htx

/-- The DB record and its durable outbox row are created atomically; even a
    crash immediately afterwards leaves every committed transaction backed by
    a durable outbox row. -/
theorem transactional_outbox_preserves_delivery (s : TxState)
    (h : OutboxBacked s) (id data : Nat) :
    OutboxBacked (crashTx (atomicOutboxTx id data s)) := by
  intro tx htx
  have hmem : tx ∈ ({ id := id, data := data } : Tx) :: s.committed := htx
  rcases List.mem_cons.mp hmem with rfl | hprev
  · refine ⟨{ txId := id, data := data }, ?_, rfl⟩
    simp [crashTx, atomicOutboxTx]
  · rcases h tx hprev with ⟨row, hrow, hid⟩
    refine ⟨row, ?_, hid⟩
    simp [crashTx, atomicOutboxTx, hrow]

/-! ### Persistent deduplicating inbox: effectively-once effects -/

structure InboxState where
  inbox : List Nat
  effects : Nat
  deriving DecidableEq, Repr

def inboxReceive (id : Nat) (s : InboxState) : InboxState :=
  if id ∈ s.inbox then s
  else { inbox := id :: s.inbox, effects := s.effects + 1 }

def relayRepeat (id : Nat) : Nat → InboxState → InboxState
  | 0, s => s
  | n + 1, s => relayRepeat id n (inboxReceive id s)

theorem mem_inboxReceive_of_not_mem (id : Nat) (s : InboxState)
    (h : id ∉ s.inbox) :
    id ∈ (inboxReceive id s).inbox := by
  unfold inboxReceive
  rw [ite_eq_right h]
  simp

theorem effects_inboxReceive_of_not_mem (id : Nat) (s : InboxState)
    (h : id ∉ s.inbox) :
    (inboxReceive id s).effects = s.effects + 1 := by
  unfold inboxReceive
  rw [ite_eq_right h]

theorem relayRepeat_of_mem (id : Nat) (n : Nat) (s : InboxState)
    (h : id ∈ s.inbox) :
    relayRepeat id n s = s := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
      have hrecv : inboxReceive id s = s := by
        unfold inboxReceive
        rw [ite_eq_left h]
      change relayRepeat id k (inboxReceive id s) = s
      rw [hrecv]
      exact ih s h

theorem relayRepeat_after_first (id : Nat) (s : InboxState)
    (h : id ∉ s.inbox) :
    ∀ n : Nat, relayRepeat id n (inboxReceive id s) = inboxReceive id s := by
  intro n
  exact relayRepeat_of_mem id n (inboxReceive id s)
    (mem_inboxReceive_of_not_mem id s h)

theorem relayRepeat_effects_eq_first (id : Nat) (s : InboxState)
    (h : id ∉ s.inbox) :
    ∀ n : Nat, (relayRepeat id (n + 1) s).effects = s.effects + 1 := by
  intro n
  change (relayRepeat id n (inboxReceive id s)).effects = s.effects + 1
  rw [relayRepeat_after_first id s h n]
  exact effects_inboxReceive_of_not_mem id s h

theorem relayRepeat_effects_le_first (id : Nat) (s : InboxState)
    (h : id ∉ s.inbox) :
    ∀ n : Nat, (relayRepeat id n s).effects ≤ s.effects + 1 := by
  intro n
  cases n with
  | zero => simp [relayRepeat]
  | succ k =>
      rw [relayRepeat_effects_eq_first id s h k]
      exact Nat.le_refl (s.effects + 1)

/-- With a persistent deduplicating inbox, the first relay applies the effect
    once and any number of duplicate relay redeliveries are no-ops. -/
theorem outbox_plus_persistent_inbox_effectively_once (id : Nat) (s : InboxState)
    (h : id ∉ s.inbox) :
    (inboxReceive id s).effects = s.effects + 1 ∧
      id ∈ (inboxReceive id s).inbox ∧
      (∀ n : Nat, relayRepeat id n (inboxReceive id s) = inboxReceive id s) ∧
      (∀ n : Nat, (relayRepeat id n s).effects ≤ s.effects + 1) :=
  ⟨effects_inboxReceive_of_not_mem id s h,
   mem_inboxReceive_of_not_mem id s h,
   relayRepeat_after_first id s h,
   relayRepeat_effects_le_first id s h⟩

/-! ### Evicting the dedup inbox loses effectively-once -/

def evictKey (id : Nat) (s : InboxState) : InboxState :=
  { s with inbox := s.inbox.filter (fun x => decide (x ≠ id)) }

theorem inbox_eviction_allows_duplicate_effect :
    let s1 := inboxReceive 1 { inbox := [], effects := 0 }
    let s2 := evictKey 1 s1
    let s3 := inboxReceive 1 s2
    s1.effects = 1 ∧ s2.inbox = [] ∧ s3.effects = 2 := by
  decide

end GenOutboxWfg
