module neutral_leave {
  // Neutral finite leave-approval model. The cap is deliberately small so TLC
  // can enumerate the complete reachable state graph.
  var used: int
  var submitted: bool
  var approved: bool

  action init = all {
    used' = 0,
    submitted' = false,
    approved' = false
  }

  action submit = if (not(submitted)) {
    all {
      used' = used,
      submitted' = true,
      approved' = approved
    }
  } else {
    all {
      used' = used,
      submitted' = submitted,
      approved' = approved
    }
  }

  action approve = if (submitted and not(approved) and used + 1 <= 2) {
    all {
      used' = used + 1,
      submitted' = true,
      approved' = true
    }
  } else {
    all {
      used' = used,
      submitted' = submitted,
      approved' = approved
    }
  }

  action step = any { submit, approve }

  invariant balance_safe = used <= 2
  invariant approved_requires_submitted = not(approved) or submitted
}
