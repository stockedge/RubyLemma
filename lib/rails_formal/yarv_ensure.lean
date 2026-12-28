namespace Rails.CrubyYarvSemantics

inductive ScriptExpr where
  | bytes (data : List Nat)
  | plus (left right : ScriptExpr)

namespace ScriptExpr

def value : ScriptExpr → List Nat
  | .bytes xs => xs
  | .plus a b => a.value ++ b.value

-- A literal pushes its bytes, and none is the binary string addition opcode.
def code : ScriptExpr → List (Option (List Nat))
  | .bytes xs => [some xs]
  | .plus a b => a.code ++ b.code ++ [none]

def run : List (Option (List Nat)) → List (List Nat) → Option (List (List Nat))
  | [], stack => some stack
  | some xs :: rest, stack => run rest (xs :: stack)
  | none :: rest, right :: left :: stack => run rest ((left ++ right) :: stack)
  | none :: _, _ => none

theorem compile_correct (e : ScriptExpr) (rest : List (Option (List Nat))) (stack : List (List Nat)) :
    run (e.code ++ rest) stack = run rest (e.value :: stack) := by
  induction e generalizing rest stack with
  | bytes => rfl
  | plus a b ha hb =>
    simp only [code, List.append_assoc, ha, hb, value]
    rfl

end ScriptExpr

inductive EvalFrame where
  | implicitFrame | current | parenthesized

-- Ruby validates the adjacent putself / binding sends. The arity and
-- binding flags below are checked independently against the source AST.
def decodeEvalFrame : Nat × Option Nat → Option EvalFrame
  | (1,none) => some .implicitFrame
  | (2,some 28) => some .current
  | (2,some 20) => some .parenthesized
  | _ => none

-- Apply copies in declaration order. Copying a binding shares its original owner.
def bindingOwners (copies : List (Nat × Nat)) : Nat → Nat :=
  copies.foldl (fun owners edge j =>
    if j = edge.1 then owners edge.2 else owners j) id

theorem binding_copy_owner (copies : List (Nat × Nat)) (dst src : Nat) :
    bindingOwners (copies ++ [(dst,src)]) dst = bindingOwners copies src := by
  simp [bindingOwners, List.foldl_append]

def checkEvalSlots (saved : List (Nat × Nat)) :
    List (Option Nat) → List (Nat × Option Nat) → Bool
  | [], [] => true
  | none :: slots, _ :: calls => checkEvalSlots saved slots calls
  | some slot :: slots, (2,some flag) :: calls =>
    saved.lookup slot == some flag && checkEvalSlots saved slots calls
  | _, _ => false

theorem restore_binding_slot (base prior : Nat → YarvVal) (dst src : Nat) :
    updateLocal base dst (prior src) dst = prior src ∧
    ∀ j, j ≠ dst → updateLocal base dst (prior src) j = base j := by
  simp [updateLocal]
  intro j h
  simp [h]

theorem outer_binding_separate (inner parentSlot localSlot : Nat)
    (lo : 3 ≤ parentSlot) (hi : localSlot ≤ inner + 2) :
    localSlot ≠ inner + parentSlot := by omega

theorem saved_binding_origin (saved : List (Nat × Nat)) (slot flag : Nat)
    (slots : List (Option Nat)) (calls : List (Nat × Option Nat))
    (checked : checkEvalSlots saved (some slot :: slots) ((2,some flag) :: calls) = true) :
    saved.lookup slot = some flag ∧ checkEvalSlots saved slots calls = true := by
  simpa [checkEvalSlots] using checked

theorem explicit_eval_frame (argc flag : Nat) :
    (decodeEvalFrame (argc,some flag)).isSome = true ↔
      argc = 2 ∧ (flag = 28 ∨ flag = 20) := by
  unfold decodeEvalFrame
  split <;> simp_all <;> omega

-- The handler has a checked, straight-line prefix followed by a load
-- of the pending exception and throw 0. A new fault replaces that exception.
def runCleanup (pending : String) :
    List YarvInstr → List YarvVal → (Nat → YarvVal) → YarvOutcome × (Nat → YarvVal)
  | [], [], env => (.raised pending,env)
  | [], _ :: _, env => (.invalidPc,env)
  | op :: rest, stack, env =>
    match evalYarvStep op 0 stack env with
    | .inl result => (result,env)
    | .inr (1,s,l) => runCleanup pending rest s l
    | _ => (.invalidPc,env)

-- The discarded result of an assignment in eval leaves no extra stack
-- entry for the remainder of the exceptional cleanup.
theorem cleanup_eval_write (pending : String) (i : Nat) (v : YarvVal)
    (rest : List YarvInstr) (stack : List YarvVal) (env : Nat → YarvVal) :
    runCleanup pending (.dup :: .setlocal i :: .pop :: rest) (v :: stack) env =
      runCleanup pending rest stack (updateLocal env i v) := by
  rfl

theorem cleanup_eval_fault (pending error : String) (op : YarvInstr)
    (rest : List YarvInstr) (stack : List YarvVal) (env : Nat → YarvVal)
    (fault : evalYarvStep op 0 stack env = .inl (.raised error)) :
    runCleanup pending (op :: rest) stack env = (.raised error,env) := by
  rw [runCleanup,fault]

structure EnsureEntry where
  start : Nat
  stop : Nat
  handler : List YarvInstr

def EnsureEntry.finish (e : EnsureEntry) (pc : Nat) (env : Nat → YarvVal)
    (out : YarvOutcome) : YarvOutcome × (Nat → YarvVal) :=
  match out with
  | .raised err =>
    if e.start ≤ pc ∧ pc < e.stop then runCleanup err e.handler [] env else (out,env)
  | _ => (out,env)

theorem EnsureEntry.outside (e : EnsureEntry) (pc : Nat) (env : Nat → YarvVal)
    (out : YarvOutcome) (h : pc < e.start ∨ e.stop ≤ pc) :
    e.finish pc env out = (out,env) := by
  have hn : ¬ (e.start ≤ pc ∧ pc < e.stop) := by omega
  cases out <;> simp [finish,hn]

def runWithEnsure (code : List YarvInstr) (entry : EnsureEntry) :
    Nat → Nat → List YarvVal → (Nat → YarvVal) → YarvOutcome × (Nat → YarvVal)
  | 0, _, _, env => (.outOfFuel,env)
  | fuel+1, pc, stack, env =>
    match code[pc]? with
    | none => (.invalidPc,env)
    | some op =>
      match evalYarvStep op pc stack env with
      | .inl result => entry.finish pc env result
      | .inr (next,s,l) => runWithEnsure code entry fuel next s l

theorem runWithEnsure_raised_more (code : List YarvInstr) (entry : EnsureEntry) (fuel pc : Nat)
    (stack : List YarvVal) (env final : Nat → YarvVal) (error : String)
    (h : runWithEnsure code entry fuel pc stack env = (.raised error,final)) (extra : Nat) :
    runWithEnsure code entry (fuel + extra) pc stack env = (.raised error,final) := by
  induction fuel generalizing pc stack env with
  | zero => simp [runWithEnsure] at h
  | succ fuel ih =>
    rw [Nat.succ_add]
    cases op : code[pc]? with
    | none => simp [runWithEnsure,op] at h
    | some instr =>
      cases step : evalYarvStep instr pc stack env with
      | inl result => simpa only [runWithEnsure,op,step] using h
      | inr state =>
        obtain ⟨rest,s,l⟩ := state
        simp only [runWithEnsure,op,step] at h ⊢
        exact ih rest s l h

structure RescueEntry where
  stop : Nat
  resume : Nat
  handler : List YarvInstr

-- CRuby's rescue continuation follows a nop, removed by decodeProc.
-- The matched child returns one value. A failed child bypasses rescue.
def dispatchRescue (entry : EnsureEntry) (rescue : RescueEntry) (pc : Nat)
    (env : Nat → YarvVal) (out : YarvOutcome) :
    (YarvOutcome × (Nat → YarvVal)) ⊕ (Nat × List YarvVal × (Nat → YarvVal)) :=
  match out with
  | .raised "ZeroDivisionError" =>
    if entry.start ≤ pc ∧ pc < rescue.stop then
      let child := runWithLocals rescue.handler rescue.handler.length 0 [] env
      match child.1 with
      | .returned v => .inr (rescue.resume,[v],child.2)
      | .raised err => .inl (runCleanup err entry.handler [] child.2)
      | _ => .inl child
    else .inl (entry.finish pc env out)
  | _ => .inl (entry.finish pc env out)

theorem rescue_else_fault (entry : EnsureEntry) (rescue : RescueEntry) (pc : Nat)
    (env : Nat → YarvVal) (outside : rescue.stop ≤ pc) :
    dispatchRescue entry rescue pc env (.raised "ZeroDivisionError") =
      .inl (entry.finish pc env (.raised "ZeroDivisionError")) := by
  simp [dispatchRescue, Nat.not_lt.mpr outside]

theorem rescue_child_return (entry : EnsureEntry) (rescue : RescueEntry) (pc : Nat)
    (env final : Nat → YarvVal) (v : YarvVal)
    (inside : entry.start ≤ pc ∧ pc < rescue.stop)
    (returned : runWithLocals rescue.handler rescue.handler.length 0 [] env = (.returned v,final)) :
    dispatchRescue entry rescue pc env (.raised "ZeroDivisionError") =
      .inr (rescue.resume,[v],final) := by
  simp [dispatchRescue,inside,returned]

theorem rescue_child_fault (entry : EnsureEntry) (rescue : RescueEntry) (pc : Nat)
    (env final : Nat → YarvVal) (err : String)
    (inside : entry.start ≤ pc ∧ pc < rescue.stop)
    (failed : runWithLocals rescue.handler rescue.handler.length 0 [] env = (.raised err,final)) :
    dispatchRescue entry rescue pc env (.raised "ZeroDivisionError") =
      .inl (runCleanup err entry.handler [] final) := by
  simp [dispatchRescue,inside,failed]

theorem rescue_without_cleanup (entry : EnsureEntry) (rescue : RescueEntry) (pc : Nat)
    (env final : Nat → YarvVal) (err : String)
    (empty : entry.handler = [])
    (inside : entry.start ≤ pc ∧ pc < rescue.stop)
    (failed : runWithLocals rescue.handler rescue.handler.length 0 [] env = (.raised err,final)) :
    dispatchRescue entry rescue pc env (.raised "ZeroDivisionError") =
      .inl (.raised err,final) := by
  rw [rescue_child_fault entry rescue pc env final err inside failed, empty]
  rfl

def rescueStep (code : List YarvInstr) (entry : EnsureEntry) (rescue : RescueEntry)
    (pc : Nat) (stack : List YarvVal) (env : Nat → YarvVal) :
    (YarvOutcome × (Nat → YarvVal)) ⊕ (Nat × List YarvVal × (Nat → YarvVal)) :=
  match code[pc]? with
  | none => .inl (.invalidPc,env)
  | some op => match evalYarvStep op pc stack env with
    | .inl result => dispatchRescue entry rescue pc env result
    | .inr state => .inr state

def runWithRescue (code : List YarvInstr) (entry : EnsureEntry) (rescue : RescueEntry) :
    Nat → Nat → List YarvVal → (Nat → YarvVal) → YarvOutcome × (Nat → YarvVal)
  | 0, _, _, env => (.outOfFuel,env)
  | fuel+1, pc, stack, env =>
    match rescueStep code entry rescue pc stack env with
    | .inl result => result
    | .inr (next,s,l) => runWithRescue code entry rescue fuel next s l

theorem runWithRescue_raised_more (code : List YarvInstr) (entry : EnsureEntry) (rescue : RescueEntry)
    (fuel pc : Nat) (stack : List YarvVal) (env final : Nat → YarvVal) (error : String)
    (h : runWithRescue code entry rescue fuel pc stack env = (.raised error,final)) (extra : Nat) :
    runWithRescue code entry rescue (fuel + extra) pc stack env = (.raised error,final) := by
  induction fuel generalizing pc stack env with
  | zero => simp [runWithRescue] at h
  | succ fuel ih =>
    rw [Nat.succ_add]
    cases hs : rescueStep code entry rescue pc stack env with
    | inl result => simpa only [runWithRescue,hs] using h
    | inr state =>
      obtain ⟨next,s,l⟩ := state
      simp only [runWithRescue,hs] at h ⊢
      exact ih next s l h

end Rails.CrubyYarvSemantics
