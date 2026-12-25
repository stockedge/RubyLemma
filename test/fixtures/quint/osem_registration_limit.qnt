module osem_registration_limit {
  pure val limit = 1

  var count: int

  action init = {
    count' = 0
  }

  action register = if (count < limit) {
    count' = count + 1
  } else {
    count' = count
  }

  action step = register

  invariant limit_not_exceeded = count <= limit
}
