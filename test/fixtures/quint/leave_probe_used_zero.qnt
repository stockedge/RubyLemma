module leave_approval {
  type Employee = owner | manager | peer
  type Request = first | second
  pure val Employees = Set(owner, manager, peer)
  pure val Requests = Set(first, second)

  pure val total = 4
  pure val requestDays = 2

  var used: int
  var lastStatus: int
  var approved: Set[Request]
  var approverFirst: Employee
  var approverSecond: Employee
  var trace: List[Request]
  var actorTrace: List[Employee]
  var dayTrace: List[int]
  var statusHistory: List[int]
  var usedHistory: List[int]
  var actorHistory: List[Employee]
  var requestHistory: List[Request]

  var transactionDepth: int
  var requestRows: Set[Request]
  var requestKeyFirst: str
  var requestKeySecond: str
  var effectTrace: List[str]
  var operationHistory: List[str]
  var operationRequestHistory: List[Request]
  var operationActorHistory: List[Employee]
  var operationDayHistory: List[int]

  action init = all { used' = 0, lastStatus' = 200, approved' = Set(), approverFirst' = owner, approverSecond' = owner, trace' = List(), actorTrace' = List(), dayTrace' = List(), statusHistory' = List(), usedHistory' = List(), actorHistory' = List(), requestHistory' = List(), transactionDepth' = 0, requestRows' = Set(), requestKeyFirst' = "", requestKeySecond' = "", effectTrace' = List(), operationHistory' = List(), operationRequestHistory' = List(), operationActorHistory' = List(), operationDayHistory' = List() }

  action approve(actor: Employee, request: Request): bool = all {
    actor != owner, actor == manager, request.in(requestRows),
    if (request.in(approved)) {
      all { used' = used, lastStatus' = 200, approved' = approved, approverFirst' = approverFirst, approverSecond' = approverSecond, trace' = trace.append(request), actorTrace' = actorTrace.append(actor), dayTrace' = dayTrace.append(requestDays), statusHistory' = statusHistory.append(200), usedHistory' = usedHistory.append(used), actorHistory' = actorHistory.append(actor), requestHistory' = requestHistory.append(request), requestRows' = requestRows, requestKeyFirst' = requestKeyFirst, requestKeySecond' = requestKeySecond, transactionDepth' = transactionDepth, effectTrace' = effectTrace.append("request_read").append("employee_read").append("transaction_begin").append("employee_read").append("request_read").append("transaction_commit"), operationHistory' = operationHistory.append("approve"), operationRequestHistory' = operationRequestHistory.append(request), operationActorHistory' = operationActorHistory.append(actor), operationDayHistory' = operationDayHistory.append(requestDays) }
    } else {
      all { not(request.in(approved)), used + requestDays <= total, used' = used + requestDays, lastStatus' = 200, approved' = approved.union(Set(request)), approverFirst' = if (request == first) { actor } else { approverFirst }, approverSecond' = if (request == second) { actor } else { approverSecond }, trace' = trace.append(request), actorTrace' = actorTrace.append(actor), dayTrace' = dayTrace.append(requestDays), statusHistory' = statusHistory.append(200), usedHistory' = usedHistory.append(used + requestDays), actorHistory' = actorHistory.append(actor), requestHistory' = requestHistory.append(request), requestRows' = requestRows, requestKeyFirst' = requestKeyFirst, requestKeySecond' = requestKeySecond, transactionDepth' = transactionDepth, effectTrace' = effectTrace.append("request_read").append("employee_read").append("transaction_begin").append("employee_read").append("request_read").append("employee_update").append("request_update").append("audit_insert").append("transaction_commit"), operationHistory' = operationHistory.append("approve"), operationRequestHistory' = operationRequestHistory.append(request), operationActorHistory' = operationActorHistory.append(actor), operationDayHistory' = operationDayHistory.append(requestDays) }
    },
  }

  action reject(actor: Employee, request: Request): bool = all {
    actor != owner, actor == manager, request.in(requestRows), not(request.in(approved)), used + requestDays > total,
    used' = used, lastStatus' = 422, approved' = approved, approverFirst' = approverFirst, approverSecond' = approverSecond, trace' = trace.append(request), actorTrace' = actorTrace.append(actor), dayTrace' = dayTrace.append(requestDays), statusHistory' = statusHistory.append(422), usedHistory' = usedHistory.append(used), actorHistory' = actorHistory.append(actor), requestHistory' = requestHistory.append(request), requestRows' = requestRows, requestKeyFirst' = requestKeyFirst, requestKeySecond' = requestKeySecond, transactionDepth' = transactionDepth, effectTrace' = effectTrace.append("request_read").append("employee_read").append("transaction_begin").append("employee_read").append("request_read").append("audit_insert").append("transaction_commit"), operationHistory' = operationHistory.append("approve"), operationRequestHistory' = operationRequestHistory.append(request), operationActorHistory' = operationActorHistory.append(actor), operationDayHistory' = operationDayHistory.append(requestDays)
  }

  action retryApprove(actor: Employee, request: Request): bool = all {
    actor != owner, actor == manager, request.in(requestRows), request.in(approved),
    used' = used, lastStatus' = 200, approved' = approved, approverFirst' = approverFirst, approverSecond' = approverSecond, trace' = trace.append(request), actorTrace' = actorTrace.append(actor), dayTrace' = dayTrace.append(requestDays), statusHistory' = statusHistory.append(200), usedHistory' = usedHistory.append(used), actorHistory' = actorHistory.append(actor), requestHistory' = requestHistory.append(request), requestRows' = requestRows, requestKeyFirst' = requestKeyFirst, requestKeySecond' = requestKeySecond, transactionDepth' = transactionDepth, effectTrace' = effectTrace.append("request_read").append("employee_read").append("transaction_begin").append("employee_read").append("request_read").append("transaction_commit"), operationHistory' = operationHistory.append("approve"), operationRequestHistory' = operationRequestHistory.append(request), operationActorHistory' = operationActorHistory.append(actor), operationDayHistory' = operationDayHistory.append(requestDays)
  }

  action denyApproval(actor: Employee, request: Request): bool = all {
    actor == peer, request.in(requestRows), used' = used, lastStatus' = 403, approved' = approved, approverFirst' = approverFirst, approverSecond' = approverSecond, trace' = trace.append(request), actorTrace' = actorTrace.append(actor), dayTrace' = dayTrace.append(requestDays), statusHistory' = statusHistory.append(403), usedHistory' = usedHistory.append(used), actorHistory' = actorHistory.append(actor), requestHistory' = requestHistory.append(request), requestRows' = requestRows, requestKeyFirst' = requestKeyFirst, requestKeySecond' = requestKeySecond, transactionDepth' = transactionDepth, effectTrace' = effectTrace.append("request_read").append("employee_read"), operationHistory' = operationHistory.append("approve"), operationRequestHistory' = operationRequestHistory.append(request), operationActorHistory' = operationActorHistory.append(actor), operationDayHistory' = operationDayHistory.append(requestDays)
  }

  action createRequest(request: Request, actor: Employee, key: str): bool = all {
    actor == owner,
    if (request.in(requestRows)) {
      all { if (request == first) { requestKeyFirst == key } else { requestKeySecond == key }, used' = used, lastStatus' = 200, approved' = approved, approverFirst' = approverFirst, approverSecond' = approverSecond, trace' = trace, actorTrace' = actorTrace, dayTrace' = dayTrace, statusHistory' = statusHistory.append(200), usedHistory' = usedHistory.append(used), actorHistory' = actorHistory, requestHistory' = requestHistory, requestRows' = requestRows, requestKeyFirst' = requestKeyFirst, requestKeySecond' = requestKeySecond, transactionDepth' = transactionDepth, effectTrace' = effectTrace.append("employee_read").append("transaction_begin").append("employee_read").append("request_read").append("transaction_commit"), operationHistory' = operationHistory.append("create_request"), operationRequestHistory' = operationRequestHistory.append(request), operationActorHistory' = operationActorHistory.append(actor), operationDayHistory' = operationDayHistory.append(requestDays) }
    } else {
      all { request.in(approved) == false, used + requestDays <= total, used' = used, lastStatus' = 201, approved' = approved, approverFirst' = approverFirst, approverSecond' = approverSecond, trace' = trace, actorTrace' = actorTrace, dayTrace' = dayTrace, statusHistory' = statusHistory.append(201), usedHistory' = usedHistory.append(used), actorHistory' = actorHistory, requestHistory' = requestHistory, transactionDepth' = transactionDepth, requestRows' = requestRows.union(Set(request)), requestKeyFirst' = if (request == first) { key } else { requestKeyFirst }, requestKeySecond' = if (request == second) { key } else { requestKeySecond }, effectTrace' = effectTrace.append("employee_read").append("transaction_begin").append("employee_read").append("request_read").append("request_insert").append("audit_insert").append("transaction_commit"), operationHistory' = operationHistory.append("create_request"), operationRequestHistory' = operationRequestHistory.append(request), operationActorHistory' = operationActorHistory.append(actor), operationDayHistory' = operationDayHistory.append(requestDays) }
    }
  }

  action seedRequest(request: Request, actor: Employee, key: str): bool = all {
    actor == owner, not(request.in(requestRows)), request.in(approved) == false,
    used' = used, lastStatus' = 201, approved' = approved, approverFirst' = approverFirst, approverSecond' = approverSecond, trace' = trace, actorTrace' = actorTrace, dayTrace' = dayTrace, statusHistory' = statusHistory.append(201), usedHistory' = usedHistory.append(used), actorHistory' = actorHistory, requestHistory' = requestHistory, requestRows' = requestRows.union(Set(request)), requestKeyFirst' = if (request == first) { key } else { requestKeyFirst }, requestKeySecond' = if (request == second) { key } else { requestKeySecond }, transactionDepth' = transactionDepth, effectTrace' = effectTrace.append("employee_read").append("transaction_begin").append("employee_read").append("request_read").append("request_insert").append("audit_insert").append("transaction_commit"), operationHistory' = operationHistory.append("create_request"), operationRequestHistory' = operationRequestHistory.append(request), operationActorHistory' = operationActorHistory.append(actor), operationDayHistory' = operationDayHistory.append(requestDays)
  }

  action rejectCreate(request: Request, actor: Employee): bool = all {
    actor == owner, not(request.in(requestRows)), used + requestDays > total,
    used' = used, lastStatus' = 422, approved' = approved, approverFirst' = approverFirst, approverSecond' = approverSecond, trace' = trace, actorTrace' = actorTrace, dayTrace' = dayTrace, statusHistory' = statusHistory.append(422), usedHistory' = usedHistory.append(used), actorHistory' = actorHistory, requestHistory' = requestHistory, requestRows' = requestRows, requestKeyFirst' = requestKeyFirst, requestKeySecond' = requestKeySecond, transactionDepth' = transactionDepth, effectTrace' = effectTrace.append("employee_read").append("transaction_begin").append("employee_read").append("request_read").append("transaction_commit"), operationHistory' = operationHistory.append("create_request"), operationRequestHistory' = operationRequestHistory.append(request), operationActorHistory' = operationActorHistory.append(actor), operationDayHistory' = operationDayHistory.append(requestDays)
  }

  action extractedCreateRequest(request: Request, actor: Employee, key: str): bool = if (request.in(requestRows)) { createRequest(request, actor, key) } else { if (used + requestDays <= total) { createRequest(request, actor, key) } else { rejectCreate(request, actor) } }

  action step = any {
    approve(manager, first), reject(manager, first), retryApprove(manager, first), denyApproval(peer, first),
    approve(manager, second), reject(manager, second), retryApprove(manager, second), denyApproval(peer, second),
    extractedCreateRequest(first, owner, "model-key-first"), extractedCreateRequest(second, owner, "model-key-second")
  }
  invariant no_self_approval = (not(first.in(approved)) or approverFirst != owner) and (not(second.in(approved)) or approverSecond != owner)
  invariant within_balance = used <= total
  invariant approvals_match_usage = used == approved.size() * requestDays
  invariant transactions_closed = transactionDepth == 0
  invariant approved_has_request_row = approved.subseteq(requestRows)
  invariant observation_histories_aligned = statusHistory.length() == usedHistory.length() and statusHistory.length() == operationHistory.length() and operationHistory.length() == operationRequestHistory.length() and operationHistory.length() == operationActorHistory.length() and operationHistory.length() == operationDayHistory.length() and trace.length() == actorTrace.length() and trace.length() == dayTrace.length() and trace.length() == actorHistory.length() and trace.length() == requestHistory.length() and trace.length() <= operationHistory.length()
  action extractedApprove(actor: Employee, request: Request): bool = if (actor == peer) { denyApproval(actor, request) } else { if (request.in(approved)) { retryApprove(actor, request) } else { if (used + requestDays <= total) { approve(actor, request) } else { reject(actor, request) } } }
  // Source scenario: creates once approves once and replays without consuming again
  run extractedScenario1Test = ((((init).then(extractedCreateRequest(first, owner, "retry-1"))).then(extractedApprove(manager, first))).then(extractedApprove(manager, first))).expect(statusHistory.nth(0) == 201 and statusHistory.nth(1) == 200 and usedHistory.nth(1) == 2 and statusHistory.nth(2) == 200 and usedHistory.nth(2) == 2 and statusHistory.length() == 3 and effectTrace == List("employee_read", "transaction_begin", "employee_read", "request_read", "request_insert", "audit_insert", "transaction_commit", "request_read", "employee_read", "transaction_begin", "employee_read", "request_read", "employee_update", "request_update", "audit_insert", "transaction_commit", "request_read", "employee_read", "transaction_begin", "employee_read", "request_read", "transaction_commit"))

}
