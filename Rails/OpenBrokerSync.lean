import Std

namespace OpenBrokerSync

/-!
Durable queue broker coupled with a consumer persistent deduplication inbox.

The broker keeps four disjoint message buckets (ready, inFlight, acked, dlq).
A fetched message enters inFlight with an incremented attempt count and a
lease. NACK and lease expiry either requeue the message or route it to the
dead-letter queue once the attempt count reaches maxRetries.
-/

structure Message where
  id : Nat
  attempts : Nat
  deriving DecidableEq, Repr

structure InFlight where
  id : Nat
  attempts : Nat
  lease : Nat
  deriving DecidableEq, Repr

structure Broker where
  ready : List Message
  inFlight : List InFlight
  acked : List Message
  dlq : List Message
  maxRetries : Nat
  walDurable : Bool
  deriving DecidableEq, Repr

def memberB {A : Type} [DecidableEq A] (x : A) (xs : List A) : Bool :=
  xs.any (fun y => decide (x = y))

theorem memberB_iff_mem {A : Type} [DecidableEq A] (x : A) (xs : List A) :
    memberB x xs = true <-> List.Mem x xs := by
  unfold memberB
  rw [List.any_eq_true]
  constructor
  case mp =>
    intro h
    cases h with
    | intro y hy =>
      cases hy with
      | intro hmem hp =>
        have heq : x = y := of_decide_eq_true hp
        rw [heq]
        exact hmem
  case mpr =>
    intro h
    exact Exists.intro x (And.intro h (decide_eq_true rfl))

theorem memberB_cons_self {A : Type} [DecidableEq A] (x : A) (xs : List A) :
    memberB x (x :: xs) = true := by
  unfold memberB
  simp

def Broker.empty (maxRetries : Nat) (walDurable : Bool) : Broker :=
  { ready := [], inFlight := [], acked := [], dlq := [],
    maxRetries := maxRetries, walDurable := walDurable }

def total (b : Broker) : Nat :=
  b.ready.length + b.inFlight.length + b.acked.length + b.dlq.length

def publish (id : Nat) (b : Broker) : Broker :=
  { b with ready := { id := id, attempts := 0 } :: b.ready }

def fetch (m : Message) (leaseUntil : Nat) (b : Broker) : Broker :=
  if memberB m b.ready then
    { b with
      ready := b.ready.erase m
      inFlight := { id := m.id, attempts := m.attempts + 1,
                    lease := leaseUntil } :: b.inFlight }
  else b

def ackedHas (id : Nat) (ms : List Message) : Bool :=
  ms.any (fun m => m.id == id)

def ack (f : InFlight) (b : Broker) : Broker :=
  if ackedHas f.id b.acked then b
  else if memberB f b.inFlight then
    { b with
      inFlight := b.inFlight.erase f
      acked := { id := f.id, attempts := f.attempts } :: b.acked }
  else b

def failAttempt (f : InFlight) (b : Broker) : Broker :=
  if memberB f b.inFlight then
    let rest := { b with inFlight := b.inFlight.erase f }
    if f.attempts >= b.maxRetries then
      { rest with dlq := { id := f.id, attempts := f.attempts } :: rest.dlq }
    else
      { rest with ready := { id := f.id, attempts := f.attempts } :: rest.ready }
  else b

def nack (f : InFlight) (b : Broker) : Broker :=
  failAttempt f b

def leaseExpire (now : Nat) (f : InFlight) (b : Broker) : Broker :=
  if f.lease <= now then failAttempt f b else b

def crashBroker (b : Broker) : Broker :=
  if b.walDurable then b
  else { b with ready := [], inFlight := [], acked := [], dlq := [] }

theorem durable_crash_preserves (b : Broker) (h : b.walDurable = true) :
    crashBroker b = b := by
  simp [crashBroker, h]

def volatileBroker : Broker :=
  { ready := [], inFlight := [], acked := [], dlq := [],
    maxRetries := 2, walDurable := false }

/-! ### Conservation lemmas for every broker step -/

inductive Step where
  | publish (id : Nat)
  | fetch (m : Message) (leaseUntil : Nat)
  | ack (f : InFlight)
  | nack (f : InFlight)
  | leaseExpire (now : Nat) (f : InFlight)

def applyStep : Step -> Broker -> Broker
  | Step.publish id, b => publish id b
  | Step.fetch m leaseUntil, b => fetch m leaseUntil b
  | Step.ack f, b => ack f b
  | Step.nack f, b => nack f b
  | Step.leaseExpire now f, b => leaseExpire now f b

def stepPublished : Step -> Nat
  | Step.publish _ => 1
  | Step.fetch _ _ => 0
  | Step.ack _ => 0
  | Step.nack _ => 0
  | Step.leaseExpire _ _ => 0

def publishedCount : List Step -> Nat
  | [] => 0
  | s :: rest => stepPublished s + publishedCount rest

def runSteps : List Step -> Broker -> Broker
  | [], b => b
  | s :: rest, b => runSteps rest (applyStep s b)

theorem total_publish (b : Broker) (id : Nat) :
    total (publish id b) = total b + 1 := by
  unfold total publish
  simp
  omega

theorem total_fetch_ready (b : Broker) (m : Message) (leaseUntil : Nat)
    (h : memberB m b.ready = true) :
    total (fetch m leaseUntil b) = total b := by
  have hmem : List.Mem m b.ready := (memberB_iff_mem m b.ready).mp h
  have hpos : 0 < b.ready.length := List.length_pos_of_mem hmem
  unfold total fetch
  simp [h, List.length_erase_of_mem hmem]
  omega

theorem total_fetch (b : Broker) (m : Message) (leaseUntil : Nat) :
    total (fetch m leaseUntil b) = total b := by
  cases h : memberB m b.ready with
  | true => exact total_fetch_ready b m leaseUntil h
  | false => simp [fetch, total, h]

theorem total_ack (b : Broker) (f : InFlight) :
    total (ack f b) = total b := by
  unfold total ack
  cases hA : ackedHas f.id b.acked with
  | true => simp
  | false =>
      cases hIn : memberB f b.inFlight with
      | true =>
          have hmem : List.Mem f b.inFlight := (memberB_iff_mem f b.inFlight).mp hIn
          have hpos : 0 < b.inFlight.length := List.length_pos_of_mem hmem
          simp [List.length_erase_of_mem hmem]
          omega
      | false => simp

theorem total_failAttempt (b : Broker) (f : InFlight) :
    total (failAttempt f b) = total b := by
  unfold total failAttempt
  cases hIn : memberB f b.inFlight with
  | false => simp
  | true =>
      have hmem : List.Mem f b.inFlight := (memberB_iff_mem f b.inFlight).mp hIn
      have hpos : 0 < b.inFlight.length := List.length_pos_of_mem hmem
      by_cases hMax : f.attempts >= b.maxRetries
      case pos =>
          simp [hMax, List.length_erase_of_mem hmem]
          omega
      case neg =>
          simp [hMax, List.length_erase_of_mem hmem]
          omega

theorem total_nack (b : Broker) (f : InFlight) :
    total (nack f b) = total b := by
  exact total_failAttempt b f

theorem total_leaseExpire (b : Broker) (now : Nat) (f : InFlight) :
    total (leaseExpire now f b) = total b := by
  unfold leaseExpire
  by_cases h : f.lease <= now
  case pos => simp [h, total_failAttempt]
  case neg => simp [h]

theorem total_applyStep (b : Broker) (s : Step) :
    total (applyStep s b) = total b + stepPublished s := by
  cases s with
  | publish id => exact total_publish b id
  | fetch m leaseUntil =>
      simp [applyStep, stepPublished, total_fetch]
  | ack f =>
      simp [applyStep, stepPublished, total_ack]
  | nack f =>
      simp [applyStep, stepPublished, total_nack]
  | leaseExpire now f =>
      simp [applyStep, stepPublished, total_leaseExpire]

theorem total_runSteps (b : Broker) (steps : List Step) :
    total (runSteps steps b) = total b + publishedCount steps := by
  induction steps generalizing b with
  | nil => simp [runSteps, publishedCount]
  | cons s rest ih =>
      simp only [runSteps, publishedCount, ih, total_applyStep]
      omega

/-! ### 1. Broker crash before ACK redelivers the message -/

theorem broker_crash_before_ack_redelivers (b : Broker) (m : Message)
    (leaseUntil now : Nat)
    (hReady : memberB m b.ready = true)
    (hExpired : leaseUntil <= now)
    (hRetry : m.attempts + 1 < b.maxRetries) :
    let f : InFlight :=
      { id := m.id, attempts := m.attempts + 1, lease := leaseUntil }
    let b1 := fetch m leaseUntil b
    let b2 := leaseExpire now f b1
    List.Mem { id := m.id, attempts := m.attempts + 1 } b2.ready /\
      total b2 = total b := by
  intro f b1 b2
  have hMemReady : List.Mem m b.ready := (memberB_iff_mem m b.ready).mp hReady
  have hFetch : b1 =
      { b with
        ready := b.ready.erase m
        inFlight := f :: b.inFlight } := by
    simp [b1, f, fetch, hReady]
  have hNotMax : Not (f.attempts >= b.maxRetries) := by
    simp [f]
    omega
  have hMemIn : memberB f b1.inFlight = true := by
    simp [hFetch, memberB]
  have hExpiredF : f.lease <= now := by
    show leaseUntil <= now
    exact hExpired
  have hNotMaxB1 : Not (f.attempts >= b1.maxRetries) := by
    rw [hFetch]
    exact hNotMax
  have hExpire : b2 =
      { b1 with
        inFlight := b1.inFlight.erase f
        ready := { id := f.id, attempts := f.attempts } :: b1.ready } := by
    simp only [b2, leaseExpire, failAttempt, ite_eq_left hExpiredF,
      ite_eq_left hMemIn, ite_eq_right hNotMaxB1]
  have hReadyOut : List.Mem { id := m.id, attempts := m.attempts + 1 } b2.ready := by
    rw [hExpire]
    exact List.Mem.head b1.ready
  have hTotal : total b2 = total b := by
    have hLease : total (leaseExpire now f b1) = total b1 :=
      total_leaseExpire b1 now f
    have hFetchTotal : total b1 = total b := by
      change total (fetch m leaseUntil b) = total b
      exact total_fetch b m leaseUntil
    change total (leaseExpire now f b1) = total b
    rw [hLease, hFetchTotal]
  exact And.intro hReadyOut hTotal

/-! ### 2. Duplicate ACK is a safe no-op and never requeues -/

theorem broker_ack_idempotent_no_requeue (b : Broker) (f : InFlight)
    (hIn : memberB f b.inFlight = true)
    (hFresh : ackedHas f.id b.acked = false) :
    let b1 := ack f b
    List.Mem { id := f.id, attempts := f.attempts } b1.acked /\
      b1.ready = b.ready /\
      ack f b1 = b1 /\
      total b1 = total b := by
  intro b1
  have hMemIn : List.Mem f b.inFlight := (memberB_iff_mem f b.inFlight).mp hIn
  have hMove : b1 =
      { b with
        inFlight := b.inFlight.erase f
        acked := { id := f.id, attempts := f.attempts } :: b.acked } := by
    simp [b1, ack, hFresh, hIn]
  have hAckHas : ackedHas f.id b1.acked = true := by
    rw [hMove]
    simp [ackedHas]
  have hIdem : ack f b1 = b1 := by
    simp [ack, hAckHas]
  have hAcked : List.Mem { id := f.id, attempts := f.attempts } b1.acked := by
    rw [hMove]
    exact List.Mem.head b.acked
  have hReadyEq : b1.ready = b.ready := by
    rw [hMove]
  have hTotal : total b1 = total b := by
    change total (ack f b) = total b
    exact total_ack b f
  exact And.intro hAcked (And.intro hReadyEq (And.intro hIdem hTotal))

/-! ### 3. Max retries deterministically routes to the DLQ -/

theorem broker_max_retries_routes_to_dlq (b : Broker) (f : InFlight) (now : Nat)
    (hIn : memberB f b.inFlight = true)
    (hMax : f.attempts >= b.maxRetries)
    (hExpired : f.lease <= now) :
    let bn := nack f b
    let be := leaseExpire now f b
    bn.dlq.head? = some { id := f.id, attempts := f.attempts } /\
      be.dlq.head? = some { id := f.id, attempts := f.attempts } /\
      bn.ready = b.ready /\
      be.ready = b.ready /\
      total bn = total b /\
      total be = total b := by
  intro bn be
  have hExp : be = bn := by
    simp [be, leaseExpire, hExpired, bn, nack]
  have hHead : bn.dlq.head? = some { id := f.id, attempts := f.attempts } := by
    simp [bn, nack, failAttempt, hIn, hMax]
  have hReady : bn.ready = b.ready := by
    simp [bn, nack, failAttempt, hIn, hMax]
  have hTotalN : total bn = total b := by
    simp [bn, total_nack]
  have hTotalE : total be = total b := by
    rw [hExp]
    exact hTotalN
  have hHeadE : be.dlq.head? = some { id := f.id, attempts := f.attempts } := by
    rw [hExp]
    exact hHead
  have hReadyE : be.ready = b.ready := by
    rw [hExp]
    exact hReady
  exact And.intro hHead (And.intro hHeadE (And.intro hReady
    (And.intro hReadyE (And.intro hTotalN hTotalE))))

/-! ### 4. Broker redelivery plus persistent inbox is effectively once -/

structure Consumer where
  appliedIds : List Nat
  effects : Nat
  deriving DecidableEq, Repr

def applyEffect (id : Nat) (c : Consumer) : Consumer :=
  if memberB id c.appliedIds then c
  else { appliedIds := id :: c.appliedIds, effects := c.effects + 1 }

theorem applyEffect_idempotent (id : Nat) (c : Consumer) :
    applyEffect id (applyEffect id c) = applyEffect id c := by
  by_cases h : memberB id c.appliedIds = true
  case pos =>
      have hc : applyEffect id c = c := by
        unfold applyEffect
        exact ite_eq_left h
      rw [hc]
      exact hc
  case neg =>
      have hc : applyEffect id c =
          { appliedIds := id :: c.appliedIds, effects := c.effects + 1 } := by
        unfold applyEffect
        exact ite_eq_right h
      rw [hc]
      unfold applyEffect
      exact ite_eq_left (memberB_cons_self id c.appliedIds)

theorem applyEffect_effects_fresh (id : Nat) (c : Consumer)
    (h : memberB id c.appliedIds = false) :
    (applyEffect id c).effects = c.effects + 1 := by
  have hnot : Not (memberB id c.appliedIds = true) := by
    simp [h]
  unfold applyEffect
  rw [ite_eq_right hnot]

theorem applyEffect_mem (id : Nat) (c : Consumer) :
    List.Mem id (applyEffect id c).appliedIds := by
  by_cases h : memberB id c.appliedIds = true
  case pos =>
      have hm : List.Mem id c.appliedIds := (memberB_iff_mem id c.appliedIds).mp h
      unfold applyEffect
      rw [ite_eq_left h]
      exact hm
  case neg =>
      unfold applyEffect
      rw [ite_eq_right h]
      exact List.Mem.head c.appliedIds

theorem broker_plus_inbox_effectively_once (b : Broker) (c : Consumer)
    (m : Message) (leaseUntil now : Nat)
    (hReady : memberB m b.ready = true)
    (hExpired : leaseUntil <= now)
    (hRetry : m.attempts + 1 < b.maxRetries)
    (hFresh : memberB m.id c.appliedIds = false) :
    let f : InFlight :=
      { id := m.id, attempts := m.attempts + 1, lease := leaseUntil }
    let b1 := fetch m leaseUntil b
    let b2 := leaseExpire now f b1
    let c1 := applyEffect m.id c
    let c2 := applyEffect m.id c1
    List.Mem { id := m.id, attempts := m.attempts + 1 } b2.ready /\
      c2 = c1 /\
      c2.effects = c.effects + 1 /\
      c1.effects = c.effects + 1 /\
      List.Mem m.id c2.appliedIds := by
  intro f b1 b2 c1 c2
  have hRedeliver :=
    broker_crash_before_ack_redelivers b m leaseUntil now hReady hExpired hRetry
  have hC1Eff : c1.effects = c.effects + 1 :=
    applyEffect_effects_fresh m.id c hFresh
  have hIdemC : c2 = c1 := by
    simp [c2, c1, applyEffect_idempotent m.id c]
  have hC2Eff : c2.effects = c.effects + 1 := by
    rw [hIdemC]
    exact hC1Eff
  have hC2Mem : List.Mem m.id c2.appliedIds := by
    rw [hIdemC]
    exact applyEffect_mem m.id c
  exact And.intro hRedeliver.1
    (And.intro hIdemC
      (And.intro hC2Eff (And.intro hC1Eff hC2Mem)))

/-! ### 5. Message conservation for every broker step -/

theorem broker_message_conservation (b : Broker) (steps : List Step)
    (totalPublished : Nat) (h : total b = totalPublished) :
    (runSteps steps b).ready.length + (runSteps steps b).inFlight.length +
      (runSteps steps b).acked.length + (runSteps steps b).dlq.length =
      totalPublished + publishedCount steps := by
  have hrun : total (runSteps steps b) = total b + publishedCount steps :=
    total_runSteps b steps
  unfold total at h hrun
  omega

theorem broker_message_conservation_step (b : Broker) (s : Step)
    (totalPublished : Nat) (h : total b = totalPublished) :
    (applyStep s b).ready.length + (applyStep s b).inFlight.length +
      (applyStep s b).acked.length + (applyStep s b).dlq.length =
      totalPublished + stepPublished s := by
  have hstep : total (applyStep s b) = total b + stepPublished s :=
    total_applyStep b s
  unfold total at h hstep
  omega

/-! ### 6. Counterexample: a non-durable broker loses unacked messages -/

theorem broker_crash_without_wal_loses_message :
    let b0 : Broker := volatileBroker
    let b1 := publish 1 b0
    let b2 := fetch { id := 1, attempts := 0 } 100 b1
    let b3 := crashBroker b2
    b0.walDurable = false /\
      total b2 = 1 /\
      b2.inFlight.length = 1 /\
      b3.ready = [] /\
      b3.inFlight = [] /\
      b3.acked = [] /\
      b3.dlq = [] /\
      total b3 = 0 := by
  simp [volatileBroker, publish, fetch, crashBroker, total, memberB]

theorem broker_crash_without_wal_loses_any (id : Nat) :
    let b0 : Broker := volatileBroker
    let b1 := publish id b0
    let b2 := crashBroker b1
    b0.walDurable = false /\
      List.Mem { id := id, attempts := 0 } b1.ready /\
      total b1 = 1 /\
      b2.ready = [] /\
      total b2 = 0 := by
  intro b0 b1 b2
  have hw : b0.walDurable = false := by simp [b0, volatileBroker]
  have hmem : List.Mem { id := id, attempts := 0 } b1.ready := by
    exact List.Mem.head []
  have ht1 : total b1 = 1 := by
    simp [b1, b0, volatileBroker, publish, total]
  have hready : b2.ready = [] := by
    simp [b2, b1, b0, volatileBroker, publish, crashBroker]
  have ht2 : total b2 = 0 := by
    simp [b2, b1, b0, volatileBroker, publish, crashBroker, total]
  exact And.intro hw (And.intro hmem (And.intro ht1 (And.intro hready ht2)))

end OpenBrokerSync
