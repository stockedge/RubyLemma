module exploration_small {
  // Neutral finite model for #66. TLC can enumerate the complete reachable
  // state graph, so `safe` is an exhaustive claim about these three states.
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

  action commit = if (active and not(committed)) {
    all { active' = active, committed' = true }
  } else {
    all { active' = active, committed' = committed }
  }

  action reset = if (committed) {
    all { active' = false, committed' = false }
  } else {
    all { active' = active, committed' = committed }
  }

  action step = any { start, commit, reset }

  invariant committed_implies_active = not(committed) or active
}
