import ML50.ExtendedIR

namespace ML50.ExtendedIR.Scala

inductive Rule where
  | add | sub
  deriving DecidableEq, Repr

structure User where
  enabled : Bool
  balance : Int32
  rule : Rule

inductive Verdict where
  | missing | disabled | allow | deny
  deriving DecidableEq, Repr

def dispatch : Rule → Int32 → Int32 → Int32
  | .add => fun x y => x + y
  | .sub => fun x y => x - y

def decideUser (minimum delta : Int32) : Option User → Verdict
  | none => .missing
  | some ⟨false,_,_⟩ => .disabled
  | some ⟨true,x,r⟩ => if dispatch r x delta ≥ minimum then .allow else .deny

def wrap (v : Int) : Int := v.bmod (2^32)

theorem machine (r : Rule) (x y : Int32) :
    (dispatch r x y).toInt =
      wrap (if r = .add then x.toInt + y.toInt else x.toInt - y.toInt) := by
  cases r <;> simp [dispatch,Int32.toInt_add,Int32.toInt_sub,wrap]

theorem permission (p d x : Int32) (r : Rule) :
    decideUser p d (some ⟨true,x,r⟩) = .allow ↔
      p.toInt ≤ wrap (if r = .add then x.toInt + d.toInt else x.toInt - d.toInt) := by
  rw [← machine]
  simp [decideUser,Int32.le_iff_toInt_le]

theorem disabled (p d x : Int32) (r : Rule) :
    decideUser p d (some ⟨false,x,r⟩) = .disabled := rfl

theorem missing (p d : Int32) : decideUser p d none = .missing := rfl

theorem givenMatters :
    let u := some (User.mk true 0 .add)
    decideUser 10 0 u ≠ decideUser (-1) 0 u := by decide

theorem wrapped :
    decideUser 10 1 (some ⟨true,Int32.maxValue,.add⟩) = .deny := by decide

def emit : String := String.intercalate "\n" [
  "sealed trait Rule {",
  "  def adjust(x: Int, y: Int): Int",
  "}",
  "case object Add extends Rule {",
  "  override def adjust(x: Int, y: Int): Int = x + y",
  "}",
  "case object Sub extends Rule {",
  "  override def adjust(x: Int, y: Int): Int = x - y",
  "}",
  "case class User(enabled: Boolean, balance: Int, rule: Rule)",
  "case class Policy(minimum: Int)",
  "",
  "object Auth {",
  "  def decide(user: Option[User], delta: Int)(using policy: Policy): String =",
  "    user match {",
  "      case None => \"missing\"",
  "      case Some(User(false, _, _)) => \"disabled\"",
  "      case Some(User(true, balance, rule)) =>",
  "        val value = rule.adjust(balance, delta)",
  "        if (policy.minimum <= value) \"allow\" else \"deny\"",
  "    }",
  "}"]

end ML50.ExtendedIR.Scala
