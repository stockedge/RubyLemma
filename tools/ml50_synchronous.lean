import ML50.Synchronous
open ML50.Synchronous

#print axioms reset_priority
#print axioms disabled_holds
#print axioms pipeline
#print axioms late_ignored
#print axioms initial_valid
#print axioms output_held
#print axioms invariant
#print axioms scan_tick
#print axioms trace_valid
#print axioms closed
#print axioms reachable_subset

#check reset_priority
#check disabled_holds
#check pipeline
#check late_ignored
#check initial_valid
#check output_held
#check invariant
#check scan_tick
#check trace_valid
#check closed
#check reachable_subset

def decode (x : Nat) : Input := ⟨decide (x ≥ 4), x / 2 % 2 == 1, x % 2 == 1⟩

def pack (s : State) : Nat :=
  16 * s.first.toNat + 8 * s.second.toNat + 2 * s.age + s.lamp.toNat

def main : IO Unit := do
  for seq in [:4096] do
    let mut s : State := {}
    for idx in [:4] do
      let x := seq / (8 ^ idx) % 8
      let cycle := scan s (decode x) (decode (7-x))
      let ns := 6 * (seq * 5 + idx + 2)
      IO.println (String.intercalate " " ([seq,idx,ns,x,7-x,pack s,pack cycle.work,
        pack cycle.published].map toString))
      s := cycle.published
