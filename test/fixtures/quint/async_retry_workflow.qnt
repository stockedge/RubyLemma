module async_retry_workflow {
  // Neutral asynchronous job/queue/retry/recovery abstraction. Logical steps
  // only: no wall-clock, no unbounded queue, and at most one queued job.
  var status: str
  var retries: int
  var recoveryEnabled: bool

  action init = all {
    status' = "idle",
    retries' = 0,
    recoveryEnabled' = true
  }

  action enqueue = if (status == "idle") {
    all { status' = "queued", retries' = retries, recoveryEnabled' = recoveryEnabled }
  } else {
    all { status' = status, retries' = retries, recoveryEnabled' = recoveryEnabled }
  }

  action start = if (status == "queued") {
    all { status' = "processing", retries' = retries, recoveryEnabled' = recoveryEnabled }
  } else {
    all { status' = status, retries' = retries, recoveryEnabled' = recoveryEnabled }
  }

  action transientFail = if (status == "processing") {
    all { status' = "queued", retries' = retries + 1, recoveryEnabled' = recoveryEnabled }
  } else {
    all { status' = status, retries' = retries, recoveryEnabled' = recoveryEnabled }
  }

  action succeed = if (status == "processing") {
    all { status' = "done", retries' = retries, recoveryEnabled' = recoveryEnabled }
  } else {
    all { status' = status, retries' = retries, recoveryEnabled' = recoveryEnabled }
  }

  action giveUp = if (status == "queued" and retries >= 3) {
    all { status' = "dead", retries' = retries, recoveryEnabled' = false }
  } else {
    all { status' = status, retries' = retries, recoveryEnabled' = recoveryEnabled }
  }

  action recover = if (status == "dead") {
    all { status' = "queued", retries' = 0, recoveryEnabled' = true }
  } else {
    all { status' = status, retries' = retries, recoveryEnabled' = recoveryEnabled }
  }

  action step = any { enqueue, start, transientFail, succeed, giveUp, recover }

  // The same property as the Ruby fixture: three failures must not be hidden.
  // This is deliberately too strong for the retry policy and is expected to
  // produce a reachable counterexample.
  invariant retry_bound = retries <= 2

  // Safety and liveness are separate scopes. This invariant can hold while a
  // queued job still never reaches done under an unfair failure schedule.
  invariant recovery_dead_needs_observer = status != "dead" or recoveryEnabled == false
}
