import ML50.ExtendedIR

namespace ML50.ExtendedIR.Kotlin

inductive Role where
  | reader (enabled : Bool)
  | admin
  | guest
  deriving DecidableEq, Repr

structure Plan where
  reader : Int
  admin : Int
  guest : Int
  deriving DecidableEq

def checked : Plan := ⟨1, 10, -1⟩

def wrap (n : Int) : Int := (n + 2147483648) % 4294967296 - 2147483648

def score (p : Plan) (r : Role) (base : Int) : Int :=
  wrap (base + match r with
    | .reader _ => p.reader
    | .admin => p.admin
    | .guest => p.guest)

def decideRole (p : Plan) (role : Option Role) (base : Int) : Option (Int × Bool) := do
  let r ← role
  let v := score p r base
  let allowed := match r with
    | .reader enabled => enabled && v ≥ 0
    | .admin => true
    | .guest => false
  return (v, allowed)

theorem null_short_circuit (p : Plan) (x : Int) : decideRole p none x = none := rfl

theorem only_null (p : Plan) (r : Option Role) (x : Int) :
    decideRole p r x = none ↔ r = none := by
  cases r <;> simp [decideRole]

theorem int_range (n : Int) : -2147483648 ≤ wrap n ∧ wrap n ≤ 2147483647 := by
  unfold wrap
  omega

theorem admin_access (x : Int) :
    decideRole checked (some .admin) x = some (wrap (x+10), true) := rfl

theorem guest_denied (x : Int) :
    decideRole checked (some .guest) x = some (wrap (x-1), false) := by
  simp [decideRole, score, checked, Int.sub_eq_add_neg]

theorem reader_policy (e : Bool) (x : Int) :
    decideRole checked (some (.reader e)) x =
      some (wrap (x+1), e && decide (wrap (x+1) ≥ 0)) := rfl

theorem reader_access (x : Int) (lo : -2147483648 ≤ x) (hi : x ≤ 2147483647) :
    (decideRole checked (some (.reader true)) x).map Prod.snd = some true ↔
      -1 ≤ x ∧ x < 2147483647 := by
  simp [reader_policy, wrap]
  omega

theorem admin_wrap (x : Int) (lo : -2147483648 ≤ x) (hi : x ≤ 2147483647) :
    score checked .admin x = if x > 2147483637 then x - 4294967286 else x + 10 := by
  simp [score, checked, wrap]
  split <;> omega

theorem guest_wrap : score checked .guest (-2147483648) = 2147483647 := by decide

theorem reorder_reader (x : Int) (e : Bool) :
    (decide (x ≥ 0) && e) = (e && decide (x ≥ 0)) := Bool.and_comm _ _

def emit (p : Plan) (_ : p = checked) : String :=
  "sealed class Role {\n" ++
  "    abstract fun score(base: Int): Int\n" ++
  "}\n" ++
  "class Reader(val enabled: Boolean) : Role() {\n" ++
  "    override fun score(base: Int): Int = base + " ++ toString p.reader ++ "\n" ++
  "}\n" ++
  "object Admin : Role() {\n" ++
  "    override fun score(base: Int): Int = base + " ++ toString p.admin ++ "\n" ++
  "}\n" ++
  "object Guest : Role() {\n" ++
  "    override fun score(base: Int): Int = base - " ++ toString (-p.guest) ++ "\n" ++
  "}\n" ++
  "\n" ++
  "fun decide(role: Role?, base: Int): String {\n" ++
  "    val value = role?.score(base) ?: return \"missing\"\n" ++
  "    val allowed = when (role) {\n" ++
  "        is Reader -> value >= 0 && role.enabled\n" ++
  "        Admin -> true\n" ++
  "        Guest -> false\n" ++
  "    }\n" ++
  "    return \"$value $allowed\"\n" ++
  "}\n"

end ML50.ExtendedIR.Kotlin
