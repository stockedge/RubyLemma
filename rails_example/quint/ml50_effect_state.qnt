// ML50 Effect/State IR Quint model (issue #97).
//
// This model is the abstract transaction/effect boundary consumed by the ML50
// ITF replay fixture. It has no Rails, SQL, HTTP, clock, or queue
// implementation: those are handler boundaries. `quint verify` checks the
// bounded safety invariants; a real Quint run is required before the evidence
// can report `passed`.
module ml50_effect_state {
  type Phase = Outside | Inside | Committed | RolledBack | Unknown

  var phase: Phase
  var txWrites: int
  var published: int
  var attempts: int

  action init = all {
    phase' = Outside,
    txWrites' = 0,
    published' = 0,
    attempts' = 0,
  }

  action begin_tx = all {
    phase == Outside,
    phase' = Inside,
    txWrites' = 0,
    published' = published,
    attempts' = attempts + 1,
  }

  action read_effect = all {
    phase == Inside,
    phase' = Inside,
    txWrites' = txWrites,
    published' = published,
    attempts' = attempts,
  }

  action write_effect = all {
    phase == Inside,
    phase' = Inside,
    txWrites' = txWrites + 1,
    published' = published,
    attempts' = attempts,
  }

  action commit = all {
    phase == Inside,
    phase' = Committed,
    txWrites' = 0,
    published' = 1,
    attempts' = attempts,
  }

  action rollback = all {
    phase == Inside,
    phase' = RolledBack,
    txWrites' = 0,
    published' = 0,
    attempts' = attempts,
  }

  action lose_acknowledgement = all {
    phase == Inside,
    phase' = Unknown,
    txWrites' = 0,
    published' = 0,
    attempts' = attempts,
  }

  action retry = all {
    phase == RolledBack,
    phase' = Outside,
    txWrites' = 0,
    published' = published,
    attempts' = attempts,
  }

  val no_write_outside_transaction =
    (phase == Outside) implies txWrites == 0

  val no_partial_commit =
    (phase == Committed) implies published == 1

  val unknown_is_not_committed =
    (phase == Unknown) implies published == 0

  action step = any {
    begin_tx,
    read_effect,
    write_effect,
    commit,
    rollback,
    lose_acknowledgement,
    retry,
  }
}
