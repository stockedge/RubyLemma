fun main() {
    generateSequence(::readLine).forEach { line ->
        val fields = line.split(' ')
        require(fields.size == 2)
        val role = when (fields[0]) {
            "null" -> null
            "off" -> Reader(false)
            "on" -> Reader(true)
            "admin" -> Admin
            "guest" -> Guest
            else -> error("unknown role")
        }
        println(decide(role, fields[1].toInt()))
    }
}
