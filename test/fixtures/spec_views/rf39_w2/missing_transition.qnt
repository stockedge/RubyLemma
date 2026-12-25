module neutral_missing_transition {
  var stage: int

  action init = all {
    stage' = 0
  }

  action advance = if (stage == 0) {
    all { stage' = 1 }
  }
}
