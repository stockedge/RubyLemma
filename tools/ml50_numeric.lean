import ML50.Numeric
open ML50.Numeric

#print axioms reject_real
#print axioms exact_bits
#print axioms ulp_bound
#print axioms exact_cents
#print axioms half_cent_bound
#print axioms even_tie
#print axioms normalized_bound
#print axioms offset_bound
#print axioms zero_axis

#check reject_real
#check exact_bits
#check ulp_bound
#check exact_cents
#check half_cent_bound
#check even_tie
#check normalized_bound
#check offset_bound
#check zero_axis

def shapes : Nat → List Shape
  | 0 => [[]]
  | n + 1 => [0,1,2,3].flatMap fun d => (shapes n).map (d :: ·)

def indices : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => [-4,-3,-2,-1,0,1,2,3].flatMap fun i => (indices n).map (i :: ·)

def fp (name : String) (x : Float) : IO Unit := do
  let bits := x.toBits
  let value := match classify bits with
    | .nan => "nan"
    | .infinity neg => if neg then "-inf" else "+inf"
    | .zero neg => if neg then "-zero" else "+zero"
    | .finite => toString bits.toNat
  IO.println s!"fp {name} {value}"

def main : IO Unit := do
  let inf := Float.ofBits 0x7ff0000000000000
  let tiny := Float.ofBits 1
  let largest := Float.ofBits 0x7fefffffffffffff
  let half := Float.ofBits 0x3ca0000000000000
  fp "invalid" (inf - inf)
  fp "positive_zero" (1.0 / inf)
  fp "negative_zero" (-1.0 / inf)
  fp "positive_inf" (1.0 / 0.0)
  fp "negative_inf" (1.0 / (-0.0))
  fp "overflow" (largest * 2.0)
  fp "negative_underflow" (-tiny / 2.0)
  fp "subnormal" (tiny + tiny)
  fp "tie_down" (1.0 + half)
  fp "tie_up" (Float.ofBits 0x3ff0000000000001 + half)
  fp "inexact_sum" (0.1 + 0.2)
  for a in [0, 1, 0x8000000000000000, 0x3ff0000000000000, 0x3ff0000000000001,
            0x3ff0000000000002, 0xbff0000000000000, 0x7ff0000000000000, 0x7ff8000000000000] do
    for b in [0, 1, 0x8000000000000000, 0x3ff0000000000000, 0x3ff0000000000001,
              0x3ff0000000000002, 0xbff0000000000000, 0x7ff0000000000000, 0x7ff8000000000000] do
      IO.println s!"cmp {a.toNat} {b.toNat} {accepts .exactBits a b} {accepts (.bounded 1) a b} {accepts .unconditionalReal a b}"
  for i in [:4001] do
    let x := (i : Int) - 2000
    IO.println s!"decimal {x} {cents x} {decide (x < 0)}"
  let domain := (List.range 4).flatMap shapes
  for a in domain do
    for b in domain do
      IO.println ("broadcast " ++ toString (a, b) ++ " " ++ ((broadcast a b).map toString).getD "error")
  for a in (List.range 3).flatMap shapes do
    for idx in indices a.length do
      IO.println ("index " ++ toString (a, idx) ++ " " ++ ((offset a idx).map toString).getD "error")
  IO.println ("rank " ++ toString (offset [2,3] [0]).isNone ++ " " ++ toString (offset [2] [0,0]).isNone)
