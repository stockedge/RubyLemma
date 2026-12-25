module counterexample_minimizer {
  var counter: int

  action init = counter' = 0
  action increment = counter' = counter + 1
  action step = increment

  invariant below_three = counter < 3
}
