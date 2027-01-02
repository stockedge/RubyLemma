module transactions {
  // State starts with response code and three observable database values.
  // Tenant versions are ordered foreign, local. A foreign write is forbidden.
  pure def tenant(s: List[int], record: int): List[int] =
    if (record == 1) [0, s[1], s[2], 0]
    else [1, s[1], s[2] + 1, 0]

  // Balance, approved rows, approval audits. Already approved is a replay.
  pure def approve(s: List[int]): List[int] =
    if (s[2] > 0) [3, s[1], s[2], s[3]]
    else [2, s[1] - 2, 1, s[3] + 1]

  // Requests and audits commit together or neither does.
  pure def writePair(s: List[int], inject: bool): List[int] =
    if (inject) [4, s[1], s[2], 0]
    else [1, s[1] + 1, s[2] + 1, 0]

  // Slots 4..6 remember row IDs for three distinct (tenant, key) pairs.
  pure def submit(s: List[int], slot: int): List[int] =
    if (s[slot] > 0) [3, s[1], s[2], s[slot], s[4], s[5], s[6]]
    else [5, s[1]+1, s[2]+1, s[1]+1, s[4], s[5], s[6]].replaceAt(slot, s[1]+1)

  // Each worker reads once, then commits once. Recheck the live balance.
  pure def readBalance(s: List[int], worker: int): List[int] = {
    val result = if (s[1] > 0) 6 else 7
    [result, s[1], s[2], s[3], s[4], s[5]].replaceAt(4+worker, s[1])
  }
  pure def commit(s: List[int], worker: int): List[int] =
    if (s[4+worker] <= 0) [8, s[1], s[2], s[3], s[4], s[5]]
    else if (s[1] <= 0) [7, s[1], s[2], s[3], s[4], s[5]]
    else [2, s[1]-1, s[2]+1, s[3]+1, s[4], s[5]]

  var outcomes: List[List[int]]
  action init = outcomes' = [/* traces */]
  action step = outcomes' = outcomes
  val valid = outcomes.length() > 0 and outcomes.indices().forall(i =>
    outcomes[i][1] >= 0 and outcomes[i][2] >= 0 and outcomes[i][3] >= 0)
}
