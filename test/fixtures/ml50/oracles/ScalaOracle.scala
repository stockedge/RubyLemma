object ScalaOracle {
  def probe(a: Int, b: Int, divisor: Int, maximum: Int, missing: String, left: Boolean): Unit = {
    var calls = 0
    def touch(): Boolean = { calls += 1; true }
    val zero = try (a / divisor).toString catch { case _: ArithmeticException => "div_by_zero" }
    val short = left && touch()
    val count = calls
    require(!left && touch() && calls == 1)
    println(s"""{"neg_lhs":${a / b},"neg_rhs":${-a / -b},"zero":"$zero","max_plus_one":${maximum + 1},"null":$missing,"short_circuit":[$short,$count],"unicode":"猫🙂"}""")
  }

  def main(args: Array[String]): Unit = probe(-3, 2, 0, Int.MaxValue, null, false)
}
