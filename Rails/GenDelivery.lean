import Init

namespace GenDelivery
inductive Event where
  | retry
  | deliver
  | ack
structure State where
  sent : Bool
  received : Bool
  acked : Bool
def init : State := ⟨false, false, false⟩
inductive Step : State → Event → State → Prop where
  | retry (s : State) : Step s .retry { s with sent := true }
  | deliverNew (s : State) : s.sent = true → s.received = false →
      Step s .deliver { s with received := true }
  | deliverDup (s : State) : s.sent = true → s.received = true →
      Step s .deliver s
  | ack (s : State) : s.received = true →
      Step s .ack { s with acked := true }
def freshlyAccepted (s : State) (e : Event) : Bool :=
  match e with
  | .deliver => s.sent && !s.received
  | _ => false
inductive Run : State → List Event → State → Nat → Prop where
  | nil (s : State) : Run s [] s 0
  | cons {s t u : State} {e : Event} {es : List Event} {n : Nat} :
      Step s e t → Run t es u n →
      Run s (e :: es) u (n + (if freshlyAccepted s e then 1 else 0))
theorem step_count {s t : State} {e : Event} (h : Step s e t) :
    (if freshlyAccepted s e then 1 else 0) + (if s.received then 1 else 0) =
      (if t.received then 1 else 0) := by
  cases h with
  | retry => simp [freshlyAccepted]
  | deliverNew hs hr => simp [freshlyAccepted, hs, hr]
  | deliverDup hs hr => simp [freshlyAccepted, hr]
  | ack hr => simp [freshlyAccepted, hr]
theorem run_inv {s t : State} {es : List Event} {n : Nat} (h : Run s es t n) :
    n + (if s.received then 1 else 0) = (if t.received then 1 else 0) := by
  induction h with
  | nil s => simp
  | cons step tail ih =>
      rw [Nat.add_assoc, step_count step, ih]
theorem step_safe {s t : State} {e : Event} (hs : s.acked = true → s.received = true)
    (h : Step s e t) : t.acked = true → t.received = true := by
  cases h with
  | retry => intro h; exact hs h
  | deliverNew _ _ => intro _; rfl
  | deliverDup _ _ => intro h; exact hs h
  | ack hr => intro _; exact hr
theorem run_safe {s t : State} {es : List Event} {n : Nat} (h : Run s es t n) :
    (s.acked = true → s.received = true) → (t.acked = true → t.received = true) := by
  induction h with
  | nil s => intro hs; exact hs
  | cons step tail ih => intro hs; exact ih (step_safe hs step)
theorem at_most_once {es : List Event} {t : State} {n : Nat}
    (h : Run init es t n) : n ≤ 1 := by
  have hi := run_inv h
  simp [init] at hi
  cases hr : t.received <;> simp [hr] at hi <;> omega
theorem exactly_once_after_ack {es : List Event} {t : State} {n : Nat}
    (h : Run init es t n) (ha : t.acked = true) : n = 1 := by
  have hr : t.received = true := run_safe h (by intro hx; simp [init] at hx) ha
  have hi := run_inv h
  simp [init, hr] at hi
  omega

end GenDelivery
