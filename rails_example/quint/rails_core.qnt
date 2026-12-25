module rails_core {
  pure val total = 4
  pure val requestDays = 2

  assume nonnegative_total = total >= 0
  assume positive_request = requestDays > 0

  var used: int
  var approvedCount: int
  var created: bool
  var transactionOpen: bool
  var lastStatus: int

  action init = all {
    used' = 0,
    approvedCount' = 0,
    created' = false,
    transactionOpen' = false,
    lastStatus' = 200
  }

  action create = if (created) {
    all {
      used' = used,
      approvedCount' = approvedCount,
      created' = created,
      transactionOpen' = false,
      lastStatus' = 200
    }
  } else if (used + requestDays <= total) {
    all {
      used' = used,
      approvedCount' = approvedCount,
      created' = true,
      transactionOpen' = false,
      lastStatus' = 201
    }
  } else {
    all {
      used' = used,
      approvedCount' = approvedCount,
      created' = created,
      transactionOpen' = false,
      lastStatus' = 422
    }
  }

  action approve = if (created and approvedCount == 0 and used + requestDays <= total) {
    all {
      used' = used + requestDays,
      approvedCount' = 1,
      created' = created,
      transactionOpen' = false,
      lastStatus' = 200
    }
  } else if (approvedCount > 0) {
    all {
      used' = used,
      approvedCount' = approvedCount,
      created' = created,
      transactionOpen' = false,
      lastStatus' = 200
    }
  } else {
    all {
      used' = used,
      approvedCount' = approvedCount,
      created' = created,
      transactionOpen' = false,
      lastStatus' = 422
    }
  }

  action deny = all {
    used' = used,
    approvedCount' = approvedCount,
    created' = created,
    transactionOpen' = transactionOpen,
    lastStatus' = 403
  }

  action step = any { create, approve, deny }

  invariant within_balance = used <= total
  invariant approvals_match_usage = used == approvedCount * requestDays
  invariant transactions_closed = not(transactionOpen)
  invariant approved_has_request_row = approvedCount == 0 or created
}
