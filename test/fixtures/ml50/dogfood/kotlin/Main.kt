import kotlin.system.exitProcess

private fun parse(line: String): List<Int>? {
    val role = line.substringBefore(' ').toIntOrNull() ?: return null
    val amount = line.substringAfter(' ').toIntOrNull() ?: return null
    if (line != "$role $amount") return null
    return decision(role, amount)
}

private fun reject(): Nothing {
    System.err.println("expected role 0..3 and amount 0..751")
    exitProcess(2)
}

fun main() {
    val rows = generateSequence(::readLine).map { parse(it) ?: reject() }.toList()
    if (rows.isEmpty()) reject()
    rows.forEach { println(it) }
}
