import ML50.Concurrency
open ML50.Concurrency

#print axioms progress_rank
#print axioms opposite_cycle
#print axioms lost_update
#print axioms conflict_before_finish
#print axioms sc_increment
#print axioms atomic_safe
#print axioms ordered_safe

#check progress_rank
#check opposite_cycle
#check lost_update
#check conflict_before_finish
#check sc_increment
#check atomic_safe
#check ordered_safe

def array (xs : List String) := "[" ++ String.intercalate "," xs ++ "]"
def idOf (t : Bool) : String := if t then "1" else "0"

def snapshot (m : Mode) (s : Machine) : String :=
  let owner := fun k => ((s.owner k).map idOf).getD "null"
  array [toString (s.todo false).length, toString (s.todo true).length, toString s.counter,
    toString (s.localVal false), toString (s.localVal true), owner false, owner true,
    toString (race m s), toString (deadlocked s)]

def main : IO Unit := do
  for m in [Mode.plain, .splitSC, .fetchAddSC, .ordered, .inverted] do
    let start := initial m
    for schedule in schedules start (remaining start) do
      let mut s := start
      let mut states := [snapshot m s]
      for t in schedule do
        let some next := step s t | throw (IO.userError "disabled step")
        s := next
        states := snapshot m s :: states
      IO.println (array ["\"" ++ reprStr m ++ "\"", array (schedule.map idOf), array states.reverse])
