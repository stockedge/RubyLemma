import ML50.ExtendedIR

namespace ML50.ExtendedIR.RustFee

structure Plan where
  missing : Nat
  zero : Nat
  product : Nat
  extra : Nat
  total : Nat
  deriving DecidableEq

def checked : Plan := ⟨1, 2, 3, 7, 4⟩

structure Order where
  units : Option Nat
  price : Nat

inductive State where | owned | shared | moved deriving DecidableEq
inductive Action where | borrow | release | consume deriving DecidableEq

def step : State → Action → Option State
  | .owned, .borrow => some .shared
  | .shared, .release => some .owned
  | .owned, .consume => some .moved
  | _, _ => none

theorem no_reuse (a : Action) : step .moved a = none := by cases a <;> rfl
theorem shared_blocks_move : step .shared .consume = none := rfl
theorem borrow_scope :
    ((step .owned .borrow).bind (step · .release)).bind (step · .consume) = some .moved := rfl

def narrow (v : Nat) : Option Nat := if v < 65536 then some v else none

def subtotal (p : Plan) (o : Order) : Except Nat Nat :=
  match o.units with
  | none => .error p.missing
  | some 0 => .error p.zero
  | some (n+1) => match narrow ((n+1)*o.price) with
    | none => .error p.product
    | some v => .ok v

def fee (p : Plan) (o : Order) : Except Nat Nat :=
  match subtotal p o with
  | .error e => .error e
  | .ok v => match narrow (v+p.extra) with
    | none => .error p.total
    | some w => .ok w

def spec (o : Order) : Except Nat Nat :=
  match o.units with
  | none => .error 1
  | some n =>
    if n = 0 then .error 2
    else if n*o.price > 65535 then .error 3
    else if n*o.price > 65528 then .error 4
    else .ok (n*o.price + 7)

theorem fee_correct (p : Plan) (h : p = checked) (o : Order) : fee p o = spec o := by
  subst p
  rcases o with ⟨_ | (_ | n), price⟩
  · rfl
  · rfl
  · by_cases big : 65535 < (n+1)*price
    · have out : ¬ (n+1)*price < 65536 := by omega
      simp [fee, subtotal, checked, narrow, spec, big, out]
    · have fits : (n+1)*price < 65536 := by omega
      by_cases high : 65528 < (n+1)*price
      · have out : ¬ (n+1)*price + 7 < 65536 := by omega
        simp [fee, subtotal, checked, narrow, spec, big, fits, high, out]
      · have ok : (n+1)*price + 7 < 65536 := by omega
        simp [fee, subtotal, checked, narrow, spec, big, fits, high, ok]

def debugProbe (x y : Nat) : Option Nat :=
  (narrow (x*y)).bind fun v => narrow (v+7)

theorem panic_iff (x y : Nat) : debugProbe x y = none ↔ x*y > 65528 := by
  by_cases fits : x*y < 65536
  · simp [debugProbe, narrow, fits]
    omega
  · simp [debugProbe, narrow, fits]
    omega

def releaseProbe (x y : Nat) := (x*y % 65536 + 7) % 65536

theorem wrapping (x y : Nat) : releaseProbe x y = (x*y + 7) % 65536 := by
  simp [releaseProbe, Nat.mod_add_mod]

def emit (p : Plan) (_ : p = checked) : String :=
  "pub struct Order { pub units: Option<u16>, pub price: u16 }\n" ++
  "pub fn decode(a: &str,b: &str)->Option<Order> { Some(Order { units: if a == \"_\" { None } else { Some(a.parse().ok()?) }, price: b.parse().ok()? }) }\n" ++
  "pub fn fee(o: Order) -> Result<u16,u8> { let view = &o; match view.units {\n" ++
  "None => Err(" ++ toString p.missing ++ "), Some(0) => Err(" ++ toString p.zero ++ "),\n" ++
  "Some(n) => match n.checked_mul(view.price) { None => Err(" ++ toString p.product ++ "),\n" ++
  "Some(v) => v.checked_add(" ++ toString p.extra ++ ").ok_or(" ++ toString p.total ++ ") } } }\n" ++
  "pub fn probe(a:u16,b:u16)->u16 { (a*b)+" ++ toString p.extra ++ " }\n"

end ML50.ExtendedIR.RustFee
