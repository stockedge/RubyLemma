module leave_policy {
  // The adapter encodes a noninteger numeric argument with integers = false.
  pure def decideLeave(role: str, actorTenant: str, requestTenant: str,
                       integers: bool, actor: int, requester: int,
                       total: int, used: int, requested: int): str =
    if (not(integers) or used < 0 or used > total or requested <= 0) "invalid"
    else if (role == "manager" and actorTenant == requestTenant and
             actor != requester and used + requested <= total) "allow"
    else "deny"

  var outcomes: List[str]
  action init = outcomes' = [/* inputs */]
  action step = outcomes' = outcomes
}
