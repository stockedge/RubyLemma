import ML50.ExtendedIR

namespace ML50.ExtendedIR.GoFee

inductive Width where | w32 | w64
inductive Actor where | absent | typedNil | guest | inactive | active deriving DecidableEq, Inhabited
structure Plan where
  extra : Int
  left : Nat
  right : Nat
  deriving DecidableEq

def checked : Plan := ⟨7, 1, 1⟩
def half : Width → Int
  | .w32 => 2147483648
  | .w64 => 9223372036854775808

def wrap (w : Width) (x : Int) : Int :=
  (x + half w) % (2 * half w) - half w

theorem wrap_range (w : Width) (x : Int) :
    -half w ≤ wrap w x ∧ wrap w x < half w := by
  have h : 2 * half w > 0 := by cases w <;> decide
  have lo := Int.emod_nonneg (x + half w) (show 2 * half w ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos (x + half w) h
  unfold wrap
  omega

theorem wrap_identity (w : Width) (x : Int) (lo : -half w ≤ x) (hi : x < half w) :
    wrap w x = x := by
  unfold wrap
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem min_div_neg_one (w : Width) : wrap w ((-half w).tdiv (-1)) = -half w := by
  cases w <;> decide

def alias (w : Width) (p : Plan) (base : Int) : Int :=
  let ledger := [0,base,0]
  let next := ledger.set p.left (wrap w (ledger[p.left]?.getD 0 + p.extra))
  next[p.right]?.getD 0

theorem shared_cell (w : Width) (p : Plan) (hp : p = checked) (base : Int) :
    alias w p base = wrap w (base + 7) := by subst p; rfl

def quoteFee (w : Width) (p : Plan) (a : Actor) (base parts : Int) : String :=
  match a with
  | .absent => "absent 0 0 0"
  | .typedNil | .guest => "invalid 0 0 0"
  | .inactive => "denied 0 0 0"
  | .active =>
    let n := alias w p base
    if parts = 0 then "panic-divzero"
    else s!"paid {wrap w (n.tdiv parts)} {n.tmod parts} {n}"

theorem nil_distinct (w : Width) (p : Plan) (b d : Int) :
    quoteFee w p .absent b d ≠ quoteFee w p .typedNil b d := by
  simp [quoteFee]

theorem panic_zero (w : Width) (p : Plan) (b : Int) (a : Actor) :
    quoteFee w p a b 0 = "panic-divzero" ↔ a = .active := by
  cases a <;> simp [quoteFee]

theorem signed_division (w : Width) (n d : Int)
    (lo : -half w ≤ n.tdiv d) (hi : n.tdiv d < half w) :
    d * wrap w (n.tdiv d) + n.tmod d = n := by
  rw [wrap_identity w _ lo hi, Int.mul_tdiv_add_tmod]

theorem policy_amount (w : Width) (a : Int) (lo : 1 ≤ a) (hi : a ≤ 1000) :
    alias w checked (a-7) = a := by
  rw [shared_cell w checked rfl, Int.sub_add_cancel]
  apply wrap_identity <;> cases w <;> simp [half] <;> omega

def emit (p : Plan) (_ : p = checked) : String :=
  "package main\n\ntype Account struct{ Active bool }\n" ++
  "func Valid(k int, b,d int64) bool {return k>=0 && k<=4 && int64(int(b))==b && int64(int(d))==d}\n" ++
  "func Authorize(x any, b,d int) (string,int,int,int) {\n" ++
  "if x==nil {return \"absent\",0,0,0}\n" ++
  "a,ok:=x.(*Account); if !ok || a==nil {return \"invalid\",0,0,0}\n" ++
  "if !a.Active {return \"denied\",0,0,0}\n" ++
  "n:=b+" ++ toString p.extra ++ ";return \"paid\",n/d,n%d,n\n}\n"

end ML50.ExtendedIR.GoFee
