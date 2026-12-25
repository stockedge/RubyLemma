sealed class Role {
    abstract fun score(base: Int): Int
}
class Reader(val enabled: Boolean) : Role() {
    override fun score(base: Int): Int = base + 1
}
object Admin : Role() {
    override fun score(base: Int): Int = base + 10
}
object Guest : Role() {
    override fun score(base: Int): Int = base - 1
}

fun decide(role: Role?, base: Int): String {
    val value = role?.score(base) ?: return "missing"
    val allowed = when (role) {
        is Reader -> role.enabled && value >= 0
        Admin -> true
        Guest -> false
    }
    return "$value $allowed"
}
