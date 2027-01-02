module approval {
  pure def decide(role: str, dept: bool, owner: bool, balance: int, days: int): List[int] = {
    val denied = owner or (role != "admin" and (role != "manager" or not(dept)))
    if (denied) [0, balance, 0]
    else if (days <= 0 or days > balance) [1, balance, 0]
    else [2, balance - days, 1]
  }

  var outcomes: List[List[int]]
  action init = outcomes' = [/* inputs */]
  action step = outcomes' = outcomes
  val nonnegative = outcomes.indices().forall(i => outcomes[i][1] >= 0)
}
