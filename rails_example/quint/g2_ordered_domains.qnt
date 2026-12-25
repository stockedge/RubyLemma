module g2_ordered_domains {
  // Finite acceptance examples for the five G2 domains. These are a bounded
  // model of the contract, not a formal refinement proof of Rails or SQL.
  pure val Prices = Set(100, 101, 200)
  pure val Rates = Set(0, 10, 20)

  pure def totalRoundedNet(price: int, rate: int): int = price * (100 - rate) / 100
  pure def separatelyRoundedNet(price: int, rate: int): int = price - (price * rate / 100)
  pure def floorCalculationHolds(price: int, rate: int): bool =
    totalRoundedNet(price, rate) * 100 <= price * (100 - rate) and
      (totalRoundedNet(price, rate) + 1) * 100 > price * (100 - rate)

  invariant pure_calculation_valid =
    Prices.forall(price => Rates.forall(rate => floorCalculationHolds(price, rate))) and
      totalRoundedNet(101, 10) == 90 and separatelyRoundedNet(101, 10) == 91

  type Role = admin | member
  type Tenant = tenant_a | tenant_b
  pure val Roles = Set(admin, member)
  pure val Tenants = Set(tenant_a, tenant_b)
  pure def authorized(role: Role, actorTenant: Tenant, resourceTenant: Tenant): bool =
    role == admin and actorTenant == resourceTenant
  pure def tenantCheckMutant(role: Role, actorTenant: Tenant, resourceTenant: Tenant): bool =
    role == admin

  invariant auth_tenant_valid =
    Roles.forall(role => Tenants.forall(actor => Tenants.forall(resource =>
      authorized(role, actor, resource) == (role == admin and actor == resource)))) and
      not(authorized(admin, tenant_a, tenant_b)) and
      tenantCheckMutant(admin, tenant_a, tenant_b)

  type Account = accA | accB
  type ForeignKey = refA | refB | nullKey
  pure val invoiceForeignKeys = List(refA, refA, refB, nullKey)
  pure val distinctAccountIds = Set(accA, accA, accB)
  pure def accountARow(fk: ForeignKey): int = if (fk == refA) 1 else 0
  pure def accountBRow(fk: ForeignKey): int = if (fk == refB) 1 else 0
  pure def nonNullRow(fk: ForeignKey): int = if (fk == nullKey) 0 else 1
  pure val accountAJoinRows =
    accountARow(invoiceForeignKeys.nth(0)) + accountARow(invoiceForeignKeys.nth(1)) +
      accountARow(invoiceForeignKeys.nth(2)) + accountARow(invoiceForeignKeys.nth(3))
  pure val accountBJoinRows =
    accountBRow(invoiceForeignKeys.nth(0)) + accountBRow(invoiceForeignKeys.nth(1)) +
      accountBRow(invoiceForeignKeys.nth(2)) + accountBRow(invoiceForeignKeys.nth(3))
  pure val nonNullJoinRows =
    nonNullRow(invoiceForeignKeys.nth(0)) + nonNullRow(invoiceForeignKeys.nth(1)) +
      nonNullRow(invoiceForeignKeys.nth(2)) + nonNullRow(invoiceForeignKeys.nth(3))

  invariant join_duplicate_null_valid =
    invoiceForeignKeys.length() == 4 and accountAJoinRows == 2 and accountBJoinRows == 1 and
      nonNullJoinRows == 3 and distinctAccountIds.size() == 2

  var transactionOpen: bool
  var updateCount: int
  var transactionStartCount: int
  var rollbackSeen: bool
  var commitSeen: bool
  var commitStartCount: int
  var jobApplied: bool
  var jobEffectCount: int
  var idempotencyKeys: Set[str]

  action init = all {
    transactionOpen' = false,
    updateCount' = 0,
    transactionStartCount' = 0,
    rollbackSeen' = false,
    commitSeen' = false,
    commitStartCount' = 0,
    jobApplied' = false,
    jobEffectCount' = 0,
    idempotencyKeys' = Set()
  }

  action unchanged = all {
    transactionOpen' = transactionOpen,
    updateCount' = updateCount,
    transactionStartCount' = transactionStartCount,
    rollbackSeen' = rollbackSeen,
    commitSeen' = commitSeen,
    commitStartCount' = commitStartCount,
    jobApplied' = jobApplied,
    jobEffectCount' = jobEffectCount,
    idempotencyKeys' = idempotencyKeys
  }

  action beginUpdate = if (not(transactionOpen)) {
    all {
      transactionOpen' = true,
      updateCount' = updateCount,
      transactionStartCount' = updateCount,
      rollbackSeen' = false,
      commitSeen' = false,
      commitStartCount' = commitStartCount,
      jobApplied' = jobApplied,
      jobEffectCount' = jobEffectCount,
      idempotencyKeys' = idempotencyKeys
    }
  } else { unchanged }

  action commitUpdate = if (transactionOpen) {
    all {
      transactionOpen' = false,
      updateCount' = updateCount + 1,
      transactionStartCount' = transactionStartCount,
      rollbackSeen' = rollbackSeen,
      commitSeen' = true,
      commitStartCount' = transactionStartCount,
      jobApplied' = jobApplied,
      jobEffectCount' = jobEffectCount,
      idempotencyKeys' = idempotencyKeys
    }
  } else { unchanged }

  action rollbackUpdate = if (transactionOpen) {
    all {
      transactionOpen' = false,
      updateCount' = updateCount,
      transactionStartCount' = transactionStartCount,
      rollbackSeen' = true,
      commitSeen' = false,
      commitStartCount' = commitStartCount,
      jobApplied' = jobApplied,
      jobEffectCount' = jobEffectCount,
      idempotencyKeys' = idempotencyKeys
    }
  } else { unchanged }

  action performJob = if (not(jobApplied)) {
    all {
      transactionOpen' = transactionOpen,
      updateCount' = updateCount,
      transactionStartCount' = transactionStartCount,
      rollbackSeen' = rollbackSeen,
      commitSeen' = commitSeen,
      commitStartCount' = commitStartCount,
      jobApplied' = true,
      jobEffectCount' = jobEffectCount + 1,
      idempotencyKeys' = idempotencyKeys.union(Set("job-1"))
    }
  } else { unchanged }

  action step = any { beginUpdate, commitUpdate, rollbackUpdate, performJob }

  invariant update_rollback_valid =
    (not(rollbackSeen) or updateCount == transactionStartCount) and
      (not(commitSeen) or updateCount == commitStartCount + 1)
  invariant job_retry_valid =
    jobEffectCount <= 1 and idempotencyKeys.size() == jobEffectCount and
      jobApplied == (jobEffectCount == 1)
}
