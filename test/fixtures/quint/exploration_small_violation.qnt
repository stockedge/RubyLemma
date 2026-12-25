module exploration_small_violation {
  // Mutated copy of exploration_small.qnt: `commit` lost its pre-state guard.
  // The same safety property is reachable-violated, so a report must not turn
  // this model into `safe`.
  var active: bool
  var committed: bool

  action init = all {
    active' = false,
    committed' = false
  }

  action start = if (not(active) and not(committed)) {
    all { active' = true, committed' = committed }
  } else {
    all { active' = active, committed' = committed }
  }

  action commit = all {
    active' = active,
    committed' = true
  }

  action reset = if (committed) {
    all { active' = false, committed' = false }
  } else {
    all { active' = active, committed' = committed }
  }

  action step = any { start, commit, reset }

  invariant committed_implies_active = not(committed) or active
}
