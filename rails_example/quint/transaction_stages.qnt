// Neutral multi-stage transaction fixture for issue #17.
//
// The model has no Rails, ActiveRecord, SQL, or customer-specific names.  It
// describes a two-stage write followed by commit, rollback, and retry.  The
// invariant `no_partial_commit` says that a final published state is never
// observed after a failed or unknown acknowledgement.  A real Quint run is
// required to check it; the repository records `blocked_external` when the
// Quint CLI is unavailable.
module transaction_stages {
  type Stage = Fresh | Stage1 | Committed | RolledBack | Unknown

  var stage: Stage
  var published: int
  var attempts: int

  action init = all {
    stage' = Fresh,
    published' = 0,
    attempts' = 0,
  }

  action stage1 = all {
    stage == Fresh,
    stage' = Stage1,
    published' = published,
    attempts' = attempts + 1,
  }

  action commit_stage2 = all {
    stage == Stage1,
    stage' = Committed,
    published' = 1,
    attempts' = attempts,
  }

  action rollback = all {
    stage == Stage1,
    stage' = RolledBack,
    published' = 0,
    attempts' = attempts,
  }

  action lose_acknowledgement = all {
    stage == Stage1,
    stage' = Unknown,
    published' = 0,
    attempts' = attempts,
  }

  action retry = all {
    stage == RolledBack,
    stage' = Fresh,
    published' = published,
    attempts' = attempts,
  }

  // A committed state publishes exactly one stage; a rolled-back or unknown
  // state publishes nothing.  There is no constructor for a partial commit.
  val no_partial_commit =
    (stage == Committed) implies published == 1

  val unknown_is_not_committed =
    (stage == Unknown) implies published == 0

  // Apalache (`quint verify`) needs one step action that combines the
  // transitions.  The step action introduces no new state or bypass; every
  // transition remains an explicit action above.
  action step = any {
    stage1,
    commit_stage2,
    rollback,
    lose_acknowledgement,
    retry,
  }
}
