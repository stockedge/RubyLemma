module updr_strengthening_reduced_refined {
  // Reduced model for #31 R1/R2/R4. The full model's `active` state variable is
  // erased by the abstraction: every full action that only changes `active`
  // (start) is a stutter on the abstract state. `cleanup` is kept because it
  // changes `committed`, which the target property observes.
  var committed: bool
  var aborted: bool

  action init = all {
    committed' = false,
    aborted' = false
  }

  action commit = if (not(committed) and not(aborted)) {
    all { committed' = true, aborted' = aborted }
  } else {
    all { committed' = committed, aborted' = aborted }
  }

  action cleanup = if (committed and not(aborted)) {
    all { committed' = false, aborted' = aborted }
  } else {
    all { committed' = committed, aborted' = aborted }
  }

  action abort = if (not(committed) and not(aborted)) {
    all { committed' = committed, aborted' = true }
  } else {
    all { committed' = committed, aborted' = aborted }
  }

  action step = any { commit, cleanup, abort }

  invariant mutually_exclusive = not(committed and aborted)
}
