import ML50.Memory
open ML50.Memory

#print axioms failed_read
#print axioms failed_write
#print axioms uninitialized_read
#print axioms freed_alias
#print axioms fresh_id
#print axioms other_block
#print axioms shared_no_write
#print axioms free_invalidates
#print axioms outside
#print axioms alias_read_after_write

#check failed_read
#check failed_write
#check uninitialized_read
#check freed_alias
#check fresh_id
#check other_block
#check shared_no_write
#check free_invalidates
#check outside
#check alias_read_after_write

def showResult (x : Except Fault Int) : String :=
  match x with
  | .ok v => toString v
  | .error e => reprStr e

def cCase (step : Nat) : Except Fault Int := do
  let (h, p) := alloc {} .c 2
  let aliasPtr := { p with offset := 1 }
  if step = 0 then return ← read h p
  if step = 1 then return ← read h { p with offset := -1 }
  if step = 2 then
    let _ ← write h { p with offset := 2 } 4
    return 0
  if step = 3 then
    let _ ← free h aliasPtr
    return 0
  if step = 4 then
    let _ ← borrow h p true
    return 0
  let h ← write h aliasPtr 37
  if step = 5 then return ← read h { p with offset := 1 }
  if step = 6 then return ← read h p
  let h ← free h p
  if step = 7 then
    let _ ← free h p
    return 0
  let (h, q) := alloc h .c 2
  let h ← write h q 91
  if step = 8 then return ← read h aliasPtr
  if step = 9 then
    let _ ← write h p 17
    return 0
  if step = 10 then return ← read h q
  if step = 11 then return ← read h { id := h.next }
  let (h, z) := alloc h .c 0
  return ← read h z

def rustCase (step : Nat) : Except Fault Int := do
  let (h, p) := alloc {} .rust 1
  let h ← write h p 11
  let (h, s) ← borrow h p false
  let (h, t) ← borrow h p false
  if step = 0 then
    let _ ← write h s 4
    return 0
  if step = 1 then
    let _ ← free h p
    return 0
  let h ← release h s
  if step = 2 then return ← read h t
  if step = 3 then
    let _ ← borrow h p true
    return 0
  if step = 4 then
    let _ ← write h p 0
    return 0
  if step = 5 then
    let _ ← release h s
    return 0
  let h ← release h t
  let (h, u) ← borrow h p true
  if step = 6 then return ← read h p
  if step = 7 then
    let _ ← borrow h p false
    return 0
  if step = 8 then
    let _ ← free h u
    return 0
  let h ← write h u 42
  if step = 9 then return ← read h u
  let h ← release h u
  if step = 10 then return ← read h u
  if step = 11 then return ← read h p
  let h ← free h p
  return ← read h p

def main : IO Unit := do
  for i in [:13] do
    IO.println (showResult (cCase i))
  for i in [:13] do
    IO.println (showResult (rustCase i))
