sealed trait Rule {
  def adjust(x: Int, y: Int): Int
}
case object Add extends Rule {
  override def adjust(x: Int, y: Int): Int = x + y
}
case object Sub extends Rule {
  override def adjust(x: Int, y: Int): Int = x - y
}
case class User(enabled: Boolean, balance: Int, rule: Rule)
case class Policy(minimum: Int)

object Auth {
  def decide(user: Option[User], delta: Int)(using policy: Policy): String =
    user match {
      case None => "missing"
      case Some(User(false, _, _)) => "disabled"
      case Some(User(true, balance, rule)) =>
        val value = rule.adjust(balance, delta)
        if (value >= policy.minimum) "allow" else "deny"
    }
}
