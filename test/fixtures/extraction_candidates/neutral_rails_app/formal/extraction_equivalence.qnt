module extraction_equivalence {
  // W-RF03.3 finite-domain observation model for the neutral extraction
  // candidates. Lean proves the full-domain equivalence/counts; this Quint
  // model records sampled executions and is replayed against real CRuby.

  pure val authRoles: Set[str] = Set("manager", "member", "admin", "other")
  pure val authActorDepartments: Set[str] = Set("sales", "ops", "other")
  pure val authOwnerDepartments: Set[str] = Set("sales", "ops", "other")
  pure val feeDomain: Set[int] = Set(0, 1, 10, 249, 250, 251, 374, 375, 750, 751)
  pure val balanceUsed: Set[int] = Set(0, 1, 4, 5)
  pure val balanceRequested: Set[int] = Set(0, 1, 5, 6)
  pure val balanceTotals: Set[int] = Set(0, 5, 10)
  pure val approvalIds: Set[int] = Set(0, 1, 7)

  pure def sourceAuthorize(actorRole: str, actorDepartment: str, ownerDepartment: str): bool =
    actorRole == "manager" and actorDepartment == ownerDepartment

  pure def extractedAuthorize(actorRole: str, actorDepartment: str, ownerDepartment: str): bool =
    actorRole == "manager" and actorDepartment == ownerDepartment

  pure def oracleAuthorize(actorRole: str, actorDepartment: str, ownerDepartment: str): bool =
    if (actorRole == "manager") actorDepartment == ownerDepartment else false

  pure def sourceFeeWithinLimit(amount: int): bool = amount <= 250
  pure def extractedFeeWithinLimit(amount: int): bool = amount <= 250
  pure def oracleFeeWithinLimit(amount: int): bool = 250 >= amount

  pure def sourceBalanceSufficient(used: int, requestedDays: int, total: int): bool =
    used + requestedDays <= total

  pure def extractedBalanceSufficient(used: int, requestedDays: int, total: int): bool =
    used + requestedDays <= total

  pure def oracleBalanceSufficient(used: int, requestedDays: int, total: int): bool =
    total >= used + requestedDays

  pure def sourceApprovalOpen(approvedById: int): bool = approvedById == 0
  pure def extractedApprovalOpen(approvedById: int): bool = approvedById == 0
  pure def oracleApprovalOpen(approvedById: int): bool = approvedById == 0

  var ruleHistory: List[str]
  var s1History: List[str]
  var s2History: List[str]
  var s3History: List[str]
  var n1History: List[int]
  var n2History: List[int]
  var n3History: List[int]
  var sourceHistory: List[bool]
  var extractedHistory: List[bool]
  var oracleHistory: List[bool]

  action init = all {
    ruleHistory' = List(),
    s1History' = List(),
    s2History' = List(),
    s3History' = List(),
    n1History' = List(),
    n2History' = List(),
    n3History' = List(),
    sourceHistory' = List(),
    extractedHistory' = List(),
    oracleHistory' = List()
  }

  action leave_authorized_step = {
    nondet role = authRoles.oneOf()
    nondet actorDepartment = authActorDepartments.oneOf()
    nondet ownerDepartment = authOwnerDepartments.oneOf()
    all {
      ruleHistory' = ruleHistory.append("leave_authorized"),
      s1History' = s1History.append(role),
      s2History' = s2History.append(actorDepartment),
      s3History' = s3History.append(ownerDepartment),
      n1History' = n1History.append(0),
      n2History' = n2History.append(0),
      n3History' = n3History.append(0),
      sourceHistory' = sourceHistory.append(sourceAuthorize(role, actorDepartment, ownerDepartment)),
      extractedHistory' = extractedHistory.append(extractedAuthorize(role, actorDepartment, ownerDepartment)),
      oracleHistory' = oracleHistory.append(oracleAuthorize(role, actorDepartment, ownerDepartment))
    }
  }

  action fee_within_limit_step = {
    nondet amount = feeDomain.oneOf()
    all {
      ruleHistory' = ruleHistory.append("fee_within_limit"),
      s1History' = s1History.append(""),
      s2History' = s2History.append(""),
      s3History' = s3History.append(""),
      n1History' = n1History.append(amount),
      n2History' = n2History.append(0),
      n3History' = n3History.append(0),
      sourceHistory' = sourceHistory.append(sourceFeeWithinLimit(amount)),
      extractedHistory' = extractedHistory.append(extractedFeeWithinLimit(amount)),
      oracleHistory' = oracleHistory.append(oracleFeeWithinLimit(amount))
    }
  }

  action balance_sufficient_step = {
    nondet used = balanceUsed.oneOf()
    nondet requestedDays = balanceRequested.oneOf()
    nondet total = balanceTotals.oneOf()
    all {
      ruleHistory' = ruleHistory.append("balance_sufficient"),
      s1History' = s1History.append(""),
      s2History' = s2History.append(""),
      s3History' = s3History.append(""),
      n1History' = n1History.append(used),
      n2History' = n2History.append(requestedDays),
      n3History' = n3History.append(total),
      sourceHistory' = sourceHistory.append(sourceBalanceSufficient(used, requestedDays, total)),
      extractedHistory' = extractedHistory.append(extractedBalanceSufficient(used, requestedDays, total)),
      oracleHistory' = oracleHistory.append(oracleBalanceSufficient(used, requestedDays, total))
    }
  }

  action approval_open_step = {
    nondet approvedById = approvalIds.oneOf()
    all {
      ruleHistory' = ruleHistory.append("approval_open"),
      s1History' = s1History.append(""),
      s2History' = s2History.append(""),
      s3History' = s3History.append(""),
      n1History' = n1History.append(approvedById),
      n2History' = n2History.append(0),
      n3History' = n3History.append(0),
      sourceHistory' = sourceHistory.append(sourceApprovalOpen(approvedById)),
      extractedHistory' = extractedHistory.append(extractedApprovalOpen(approvedById)),
      oracleHistory' = oracleHistory.append(oracleApprovalOpen(approvedById))
    }
  }

  action step = any {
    leave_authorized_step,
    fee_within_limit_step,
    balance_sufficient_step,
    approval_open_step
  }

  invariant results_match = sourceHistory == extractedHistory and extractedHistory == oracleHistory
}
