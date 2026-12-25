private fun probe(a: Int, b: Int, divisor: Int, max: Int, missing: Int?, left: Boolean) {
    var calls = 0
    fun touch(): Boolean { calls++; return true }
    val zero = try { (a / divisor).toString() } catch (_: ArithmeticException) { "div_by_zero" }
    val short = left && touch()
    val count = calls
    check(!left && touch() && calls == 1)
    println("""{"neg_lhs":${a / b},"neg_rhs":${-a / -b},"zero":"$zero","max_plus_one":${max + 1},"null":$missing,"short_circuit":[$short,$count],"unicode":"猫🙂"}""")
}

fun main() = probe(-3, 2, 0, Int.MAX_VALUE, null, false)
