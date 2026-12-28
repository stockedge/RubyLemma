inductive InitCmp where
  | lt | le | gt | ge | eq | neq

def InitCmp.test : InitCmp → Int → Int → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)
  | .eq, a, b => decide (a = b)
  | .neq, a, b => decide (a ≠ b)

inductive InitFlow where
  | emit (op : InitOp)
  | jump (dest : Nat)
  | branch (cmp : InitCmp) (polarity : Bool) (dest offset : Nat)
  | test (cmp : InitCmp) (offset : Nat)
  | take (polarity : Bool) (dest : Nat)
  | pop | neg

-- Only replay the prefix already visited by route. Each earlier division
-- has passed its zero check. The pair is returned in stack order.
def operands (arity : Nat) (args : Nat → Int) (rev : List InitOp) : Option (Int × Int) := do
  let [(0,b),(1,a)] ← runInitAux true (initFrame arity args) rev.reverse [] [] | none
  pure (a,b)

def comparePrefix (arity : Nat) (args : Nat → Int) (rev : List InitOp) (cmp : InitCmp) :
    Option Bool := do
  -- Comparisons require exactly two operands. Extra stack items invalidate leave.
  let (_,a) :: (_,b) :: _ ← runInitAux true (initFrame arity args)
    (rev.reverse ++ [.store 1,.dup,.store 0,.leave]) [] [] | none
  pure (cmp.test a b)

abbrev InitTrace := List (Nat × Bool)

def route (arity : Nat) (args : Nat → Int) (code : List InitFlow) :
    Nat → Nat → List InitOp → List Bool → InitTrace → Option (Except String (InitTrace × List InitOp))
  | 0, _, _, _, _ => none
  | fuel+1, pc, rev, stack, trace =>
    match code[pc]?, stack with
    | some (.emit .leave), [] => some (.ok (trace.reverse, (InitOp.leave :: rev).reverse))
    | some (.emit .floorDiv), [] => do
      let (_,b) ← operands arity args rev
      if b = 0 then some (.error "ZeroDivisionError")
      else route arity args code fuel (pc+1) (.floorDiv :: rev) [] trace
    | some (.emit .floorMod), [] => do
      let (_,b) ← operands arity args rev
      if b = 0 then some (.error "ZeroDivisionError")
      else route arity args code fuel (pc+1) (.floorMod :: rev) [] trace
    | some (.emit op), [] => route arity args code fuel (pc+1) (op :: rev) [] trace
    | some (.emit .dup), b :: tail => route arity args code fuel (pc+1) rev (b :: b :: tail) trace
    | some .pop, _ :: tail => route arity args code fuel (pc+1) rev tail trace
    | some .neg, b :: tail => route arity args code fuel (pc+1) rev ((!b) :: tail) trace
    | some (.jump dest), _ => route arity args code fuel dest rev stack trace
    | some (.take polarity dest), b :: tail =>
      route arity args code fuel (if b == polarity then dest else pc+1) rev tail trace
    | some (.test cmp offset), [] => do
      let b ← comparePrefix arity args rev cmp
      let next := InitOp.dropPair :: rev
      if b then route arity args code fuel (pc+1) next [true] ((offset,true) :: trace)
      else route arity args code fuel (pc+1) next [false] ((offset,false) :: trace)
    | some (.branch cmp polarity dest offset), [] => do
      let b ← comparePrefix arity args rev cmp
      let next := InitOp.dropPair :: rev
      if b then route arity args code fuel (if polarity then dest else pc+1) next [] ((offset,true) :: trace)
      else route arity args code fuel (if polarity then pc+1 else dest) next [] ((offset,false) :: trace)
    | _, _ => none
