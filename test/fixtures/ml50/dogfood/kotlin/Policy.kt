// This policy includes 751. The separate W191.1 ABI rejects that amount.
fun decision(role: Int, amount: Int): List<Int>? {
    if (role !in 0..3 || amount !in 0..751) return null
    val allowed = role in 1..2 && amount in 1..750
    val approved = when (role) {
        1 -> allowed && amount <= 250
        2 -> allowed
        else -> false
    }
    val fee = amount / 10 + (if (amount >= 375) 3 else 5)
    val net = if (approved) amount + fee else 0
    return listOf(role, amount, if (allowed) 1 else 0, if (approved) 1 else 0, fee, net)
}
