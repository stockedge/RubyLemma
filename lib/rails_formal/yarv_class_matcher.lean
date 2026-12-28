inductive FieldExpr where
  | arg (index : Nat)
  | const (value : Int)
  | add (left right : FieldExpr)
  | sub (left right : FieldExpr)
  | mul (left right : FieldExpr)
  | floorDiv (left right : FieldExpr)
  | floorMod (left right : FieldExpr)

def FieldExpr.value (args : Nat → Int) : FieldExpr → Int
  | .arg i => args i
  | .const v => v
  | .add a b => value args a + value args b
  | .sub a b => value args a - value args b
  | .mul a b => value args a * value args b
  -- Only materialized after every divisor in evaluation order has been checked.
  | .floorDiv a b => Int.fdiv (value args a) (value args b)
  | .floorMod a b => Int.fmod (value args a) (value args b)

inductive InitOp where
  | load (slot : Nat)
  | assign (slot : Nat)
  | push (value : Int)
  | read (field : Nat)
  | add | sub | mul | floorDiv | floorMod
  | dropPair | dup
  | store (field : Nat)
  | leave

abbrev Fields := List (Nat × FieldExpr)

abbrev InitLocals (α : Type) := Nat → Option α

def initFrame {α : Type} (arity : Nat) (input : Nat → α) : InitLocals α :=
  fun slot =>
    let index := initSlots + 2 - slot
    if 3 ≤ slot ∧ slot ≤ initSlots + 2 ∧ index < arity then some (input index) else none

def assignLocal {α : Type} (frame : InitLocals α) (slot : Nat) (value : α) : InitLocals α :=
  fun i => if i = slot then some value else frame i

theorem readAfterAssign {α : Type} (frame : InitLocals α) (slot : Nat) (value : α) :
    assignLocal frame slot value slot = some value := by simp [assignLocal]

theorem otherLocalUnchanged {α : Type} (frame : InitLocals α) (slot i : Nat) (value : α)
    (h : i ≠ slot) : assignLocal frame slot value i = frame i := by simp [assignLocal,h]

def constructAux (frame : InitLocals FieldExpr) : List InitOp → List FieldExpr → Fields → Option Fields
  | .load slot :: rest, stack, fields => do
    let x ← frame slot
    constructAux frame rest (x :: stack) fields
  | .assign slot :: rest, x :: stack, fields =>
    if 3 ≤ slot ∧ slot ≤ initSlots + 2 then
      constructAux (assignLocal frame slot x) rest stack fields
    else none
  | .read field :: rest, stack, fields => do
    let x ← fields.lookup field
    constructAux frame rest (x :: stack) fields
  | .push n :: rest, stack, fields => constructAux frame rest (.const n :: stack) fields
  | .add :: rest, b :: a :: stack, fields => constructAux frame rest (.add a b :: stack) fields
  | .sub :: rest, b :: a :: stack, fields => constructAux frame rest (.sub a b :: stack) fields
  | .mul :: rest, b :: a :: stack, fields => constructAux frame rest (.mul a b :: stack) fields
  | .floorDiv :: rest, b :: a :: stack, fields => constructAux frame rest (.floorDiv a b :: stack) fields
  | .floorMod :: rest, b :: a :: stack, fields => constructAux frame rest (.floorMod a b :: stack) fields
  | .dropPair :: rest, [_,_], fields => constructAux frame rest [] fields
  | .dup :: rest, x :: stack, fields => constructAux frame rest (x :: x :: stack) fields
  | .store field :: rest, x :: stack, fields =>
    constructAux frame rest stack ((field,x) :: fields)
  | [.leave], [_], fields => some fields
  | [], [], [] => some []
  | _, _, _ => none

def construct (arity : Nat) := constructAux (initFrame arity FieldExpr.arg)

-- Concrete integer execution, independent of symbolic expansion at reads.
def runInitAux (replay : Bool) (frame : InitLocals Int) :
    List InitOp → List Int → List (Nat × Int) → Option (List (Nat × Int))
  | .load slot :: rest, stack, fields => do
    let x ← frame slot
    runInitAux replay frame rest (x :: stack) fields
  | .assign slot :: rest, x :: stack, fields =>
    if 3 ≤ slot ∧ slot ≤ initSlots + 2 then
      runInitAux replay (assignLocal frame slot x) rest stack fields
    else none
  | .read field :: rest, stack, fields => do
    let x ← fields.lookup field
    runInitAux replay frame rest (x :: stack) fields
  | .push n :: rest, stack, fields => runInitAux replay frame rest (n :: stack) fields
  | .add :: rest, b :: a :: stack, fields => runInitAux replay frame rest ((a+b) :: stack) fields
  | .sub :: rest, b :: a :: stack, fields => runInitAux replay frame rest ((a-b) :: stack) fields
  | .mul :: rest, b :: a :: stack, fields => runInitAux replay frame rest ((a*b) :: stack) fields
  | .floorDiv :: rest, b :: a :: stack, fields =>
    if replay then runInitAux replay frame rest (Int.fdiv a b :: stack) fields
    else if b = 0 then none else runInitAux replay frame rest (Int.fdiv a b :: stack) fields
  | .floorMod :: rest, b :: a :: stack, fields =>
    if replay then runInitAux replay frame rest (Int.fmod a b :: stack) fields
    else if b = 0 then none else runInitAux replay frame rest (Int.fmod a b :: stack) fields
  | .dropPair :: rest, [_,_], fields => runInitAux replay frame rest [] fields
  | .dup :: rest, x :: stack, fields => runInitAux replay frame rest (x :: x :: stack) fields
  | .store field :: rest, x :: stack, fields => runInitAux replay frame rest stack ((field,x) :: fields)
  | [.leave], [_], fields => some fields
  | [], b :: a :: _, _ => if replay then some [(0,b),(1,a)] else none
  | [], [], [] => some []
  | _, _, _ => none

def runInit (arity : Nat) (args : Nat → Int) := runInitAux false (initFrame arity args)

def FieldExpr.code (arity : Nat) : FieldExpr → List ProcInsn
  | .arg i => [.getlocal_WC_1 (arity + 2 - i)]
  | .const v => [.plain (.putobject (.int v))]
  | .add a b => code arity a ++ code arity b ++ [.plain (.send "opt_plus" [("+",16,1)])]
  | .sub a b => code arity a ++ code arity b ++ [.plain (.send "opt_minus" [("-",16,1)])]
  | .mul a b => code arity a ++ code arity b ++ [.plain (.send "opt_mult" [("*",16,1)])]
  | .floorDiv a b => code arity a ++ code arity b ++ [.plain (.send "opt_div" [("/",16,1)])]
  | .floorMod a b => code arity a ++ code arity b ++ [.plain (.send "opt_mod" [("%",16,1)])]

def resolveField (arity : Nat) (fields : Fields) : Sum Nat ProcInsn → Option (List ProcInsn)
  | .inr op => some [op]
  | .inl field => (fields.lookup field).map (FieldExpr.code arity)

def decodeMethod (arity locals : Nat) (init : List InitOp)
    (method : List (Sum Nat ProcInsn)) : Option (List YarvInstr) := do
  let fields ← construct arity init [] []
  let body ← method.mapM (resolveField arity fields)
  decodeClosure arity locals body.flatten
