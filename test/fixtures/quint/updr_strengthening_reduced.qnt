module updr_strengthening_reduced {
  // Reduced model: `cleanup` is erased because it only resets active/committed
  // after a commit and cannot make committed and aborted true together. The
  // target safety property is unchanged and must still be proved by Veil.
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

  invariant mutually_exclusive = not(committed and aborted)
}
