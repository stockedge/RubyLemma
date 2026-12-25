module updr_reachable_violation {
  // The same transition system as updr_strengthening, with a property that is
  // intentionally false on a reachable state (`commit` sets committed). Veil's
  // model checker must report a reachable violation, not a mere CTI.
  var active: bool
  var committed: bool
  var aborted: bool

  action init = all {
    active' = false,
    committed' = false,
    aborted' = false
  }

  action start = if (not(active) and not(committed) and not(aborted)) {
    all { active' = true, committed' = committed, aborted' = aborted }
  } else {
    all { active' = active, committed' = committed, aborted' = aborted }
  }

  action commit = if (active and not(committed) and not(aborted)) {
    all { active' = active, committed' = true, aborted' = aborted }
  } else {
    all { active' = active, committed' = committed, aborted' = aborted }
  }

  action abort = if (not(active) and not(aborted)) {
    all { active' = active, committed' = committed, aborted' = true }
  } else {
    all { active' = active, committed' = committed, aborted' = aborted }
  }

  action step = any { start, commit, abort }

  invariant never_committed = not(committed)
}
