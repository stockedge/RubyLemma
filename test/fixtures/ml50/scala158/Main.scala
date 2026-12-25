object Main {
  given standard: Policy = Policy(10)
  def rows: String = {
    val ns = Array(Int.MinValue, Int.MinValue + 1, -10, -1, 0, 1, 9, 10, 11, Int.MaxValue)
    val result = new StringBuilder
    for (x <- ns; y <- ns) {
      val options = List(None, Some(User(false, x, Add)),
        Some(User(true, x, Add)), Some(User(true, x, Sub)))
      for (user <- options) {
        result.append(Auth.decide(user, y)).append("\n")
        result.append(Auth.decide(user, y)(using Policy(-1))).append("\n")
      }
    }
    result.toString
  }
  def main(args: Array[String]): Unit = print(rows)
}
