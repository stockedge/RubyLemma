import ML50.ExtendedIR

namespace ML50.ExtendedIR.Pascal

inductive Level where | suspended | regular | premium deriving DecidableEq, Inhabited
structure Plan where
  eligible : List Level
  discount : Int
  charge : Int
  deriving DecidableEq

def checked : Plan := ⟨[.regular, .premium], 5, 9⟩

structure Invoice where
  tier : Level
  amount : Int
  parts : Int

inductive Outcome where
  | absent | blocked | overflow | zero | range | paid (share residue : Int)
  deriving DecidableEq

def fits64 (x : Int) : Prop := -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807
instance (x : Int) : Decidable (fits64 x) := by unfold fits64; infer_instance

def splitNet (net parts : Int) : Outcome :=
  if parts = 0 then .zero
  else if net = -9223372036854775808 ∧ parts = -1 then .overflow
  else if -32768 ≤ net.tdiv parts ∧ net.tdiv parts ≤ 32767 then
    .paid (net.tdiv parts) (net.tmod parts)
  else .range

def settle (p : Plan) : Option Invoice → Outcome
  | none => .absent
  | some i =>
    if i.tier ∈ p.eligible then
      let net := if i.tier = .premium then i.amount - p.discount else i.amount + p.charge
      if fits64 net then splitNet net i.parts else .overflow
    else .blocked

theorem nil_first (p : Plan) : settle p none = .absent := rfl

theorem set_membership (t : Level) : t ∈ checked.eligible ↔ t ≠ .suspended := by
  cases t <;> decide

theorem blocked_first (a d : Int) :
    settle checked (some ⟨.suspended, a, d⟩) = .blocked := rfl

theorem charge_bounds (a : Int) :
    fits64 (a + checked.charge) ↔ -9223372036854775817 ≤ a ∧ a ≤ 9223372036854775798 := by
  simp [fits64, checked]
  omega

theorem discount_bounds (a : Int) :
    fits64 (a - checked.discount) ↔ -9223372036854775803 ≤ a ∧ a ≤ 9223372036854775812 := by
  simp [fits64, checked]
  omega

theorem quotient_range (n d : Int) (nz : d ≠ 0)
    (safe : ¬ (n = -9223372036854775808 ∧ d = -1)) :
    splitNet n d = .range ↔ n.tdiv d < -32768 ∨ n.tdiv d > 32767 := by
  simp [splitNet, nz, safe]
  omega

theorem paid_iff (n d q r : Int) :
    splitNet n d = .paid q r ↔ d ≠ 0 ∧ ¬ (n = -9223372036854775808 ∧ d = -1) ∧
    -32768 ≤ q ∧ q ≤ 32767 ∧ q = n.tdiv d ∧ r = n.tmod d := by
  unfold splitNet
  split
  · simp_all
  split
  · simp_all
  split
  · simp_all [eq_comm]
    <;> grind
  · simp_all
    <;> grind

theorem reconstruct (n d q r : Int) (h : splitNet n d = .paid q r) :
    d * q + r = n := by
  obtain ⟨_, _, _, _, rfl, rfl⟩ := (paid_iff n d q r).mp h
  exact Int.mul_tdiv_add_tmod n d

def emit (p : Plan) (_ : p = checked) : String :=
  "function Valid(a,b,c:Int64):Boolean; begin Result:=(a>=0) and (a<=1) and (b>=0) and (b<=2) and (c>=-32768) and (c<=32767) end;\n" ++
  "function Settle(P:PInvoice):string; var N:Int64; Q:SmallInt; begin\n" ++
  "if P=nil then Exit('nil'); case P^.Tier of\n" ++
  "Regular: N:=P^.Amount+" ++ toString p.charge ++ ";\n" ++
  "Premium: N:=P^.Amount-" ++ toString p.discount ++ "; else Exit('blocked') end;\n" ++
  "if P^.Parts=0 then Exit('zero'); if (N=Low(Int64)) and (P^.Parts=-1) then Exit('overflow');\n" ++
  "Q:=N div P^.Parts; Result:=IntToStr(Q)+' '+IntToStr(N mod P^.Parts) end;\n"

end ML50.ExtendedIR.Pascal
