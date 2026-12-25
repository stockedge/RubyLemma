module delivery {
  // Faults: none, second write, HTTP 503, queue rejection.
  type Snapshot = { phase: str, durable: int, pending: int, http: int, queued: int, fault: int, atomic: bool }
  var s: Snapshot

  pure def start(transactional: bool, failure: int): Snapshot = {
    phase: "start", durable: 0, pending: 0, http: 0, queued: 0,
    fault: failure, atomic: transactional
  }

  action init = any {
    s' = start(true, 0), s' = start(true, 1),
    s' = start(true, 2), s' = start(true, 3)
  }
  action buggy = s' = start(false, 1)
  action outage = s' = start(true, 2)

  pure def advance(r: Snapshot): Snapshot =
    if (r.phase == "start") { ...r, phase: "clock" }
    else if (r.phase == "clock") { ...r, phase: "read" }
    else if (r.phase == "read")
      { ...r, phase: "first", durable: if (r.atomic) 0 else 1, pending: if (r.atomic) 1 else 0 }
    else if (r.phase == "first")
      if (r.fault == 1)
        { ...r, phase: if (r.atomic) "rollback" else "partial", pending: 0 }
      else { ...r, phase: "commit", durable: 2, pending: 0 }
    else if (r.phase == "commit")
      if (r.fault == 2) { ...r, phase: "http_failed", http: 503 }
      else { ...r, phase: "sent", http: 200 }
    else if (r.phase == "sent")
      if (r.fault == 3) { ...r, phase: "queue_failed" }
      else { ...r, phase: "queued", queued: 1 }
    else r

  action step = s' = advance(s)
  val safe = all {
    s.durable != 1,
    (s.http != 0) implies (s.durable == 2),
    (s.queued == 1) implies (s.http == 200),
    (s.phase == "rollback") implies (s.durable == 0 and s.pending == 0)
  }
  val no_partial_terminal = s.phase != "partial"
  val delivery_never_fails = s.phase != "http_failed"
}
