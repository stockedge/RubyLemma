import LeanRuby.CoreToRuby.Proofs
import RubyCore.Syntax
import RubyCore.Heap
import RubyCore.Machine
import RubyCore.Interp
import RubyCore.Booted
import RubyCore.Builtins.Numerics

/-!
# Expanded Semantic Preservation Bridge (Booleans, Comparisons, Branches, and Local Bindings)

Connects `LeanRuby.CoreToRuby.evalCore`, `LeanRuby.CoreToRuby.evalRuby`, and
`RubyCore.Interp.run` on `RubyCore.Booted.heap` across a typed pure expression
fragment with:

- integer literals, unary `-@`, `+`, `-`, `*`, positive `/` and `%`
- integer comparisons `<`, `<=`, `>`, `>=`, `==` (and derived `!=`)
- boolean literals, `!`, `==` (and derived `!=`), and short-circuiting `&&` / `||`
- conditional expressions (`if cond then t else f` for both `Int` and `Bool`)
- lexically scoped local variable bindings (`let x = rhs in body` ↔
  `RubyCore.Expr.seq [.vasgn .lvar x rhs, body]`) with explicit outer-scope
  non-clobbering (`noOuterClobber`)

Explicit unmodeled boundary: heap-allocating values (`String`, `Array`, `Hash`,
user classes), function recursion (`call`), `unreach`, and monkey-patched
`Integer` / `Object` builtins lie outside this `Booted.heap`-preserving proof
and are rejected by `embedPureCore?`.
-/

namespace RubyLeanBridge.ScalarBool

open LeanRuby.CoreToRuby
open RubyCore

/-! ## Small-step CESK execution helpers -/

theorem run_next {fuel : Nat} {m m' : RubyCore.Machine}
    (hstep : RubyCore.Interp.stepFn m = .next m') :
    RubyCore.Interp.run (fuel + 1) m = RubyCore.Interp.run fuel m' := by
  simp [RubyCore.Interp.run, hstep]

theorem run_outOfFuel_append {fuel extra : Nat} {m state : RubyCore.Machine}
    (h : RubyCore.Interp.run fuel m = .outOfFuel state) :
    RubyCore.Interp.run (fuel + extra) m = RubyCore.Interp.run extra state := by
  induction fuel generalizing m state with
  | zero =>
      simp only [RubyCore.Interp.run] at h
      cases h
      simp
  | succ fuel ih =>
      cases hstep : RubyCore.Interp.stepFn m with
      | next nextMachine =>
          have hrec : RubyCore.Interp.run fuel nextMachine = .outOfFuel state := by
            simpa [RubyCore.Interp.run, hstep] using h
          have hsum : fuel + 1 + extra = (fuel + extra) + 1 := by omega
          rw [hsum, run_next hstep]
          exact ih hrec
      | done _ _ => simp [RubyCore.Interp.run, hstep] at h
      | uncaught _ _ => simp [RubyCore.Interp.run, hstep] at h
      | unsupported _ => simp [RubyCore.Interp.run, hstep] at h
      | stuck _ => simp [RubyCore.Interp.run, hstep] at h

theorem run_value_mono {fuel fuel' : Nat} {m m' : RubyCore.Machine} {v : RubyCore.Value}
    (hle : fuel ≤ fuel') (h : RubyCore.Interp.run fuel m = .value v m') :
    RubyCore.Interp.run fuel' m = .value v m' := by
  induction fuel generalizing fuel' m with
  | zero =>
      simp [RubyCore.Interp.run] at h
  | succ fuel ih =>
      obtain ⟨k, rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
      cases hstep : RubyCore.Interp.stepFn m with
      | done _ _ =>
          simp only [RubyCore.Interp.run, hstep] at h ⊢
          exact h
      | next nm =>
          simp only [RubyCore.Interp.run, hstep] at h ⊢
          exact ih (by omega) h
      | uncaught _ _ => simp [RubyCore.Interp.run, hstep] at h
      | unsupported _ => simp [RubyCore.Interp.run, hstep] at h
      | stuck _ => simp [RubyCore.Interp.run, hstep] at h

/-! ## Machine well-formedness & local-variable frame invariance -/

structure MachineWF (m : RubyCore.Machine) : Prop where
  heap_eq : m.heap = RubyCore.Booted.heap
  stack_eq : m.stack = [0]
  frames_size : m.frames.size = 1
  self_eq : (m.frames.getD 0 default).self = .ref RubyCore.Boot.mainId
  localAlias_none : (m.frames.getD 0 default).localAlias = none
  captured_none : (m.frames.getD 0 default).captured = none

theorem machineWF_currentFrame_self {m : RubyCore.Machine} (hwf : MachineWF m) :
    (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId := by
  unfold RubyCore.Machine.currentFrame
  rw [hwf.stack_eq]
  simpa [List.headD, Array.getD] using hwf.self_eq

theorem initOn_machineWF (e : RubyCore.Expr) :
    MachineWF (RubyCore.Machine.initOn RubyCore.Booted.heap e) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem machineWF_withFields {m : RubyCore.Machine} (hwf : MachineWF m)
    (c : RubyCore.Ctl) (k : List RubyCore.Kont) :
    MachineWF { m with ctl := c, kont := k } :=
  ⟨hwf.heap_eq, hwf.stack_eq, hwf.frames_size, hwf.self_eq,
    hwf.localAlias_none, hwf.captured_none⟩

private theorem array_set_getD_zero (a : Array RubyCore.Frame) (f : RubyCore.Frame)
    (hsize : a.size = 1) :
    (a.set! 0 f).getD 0 default = f := by
  have hlt : 0 < a.size := by omega
  simp [Array.set!, Array.setIfInBounds, Array.getD, hlt]

private theorem machineWF_localFrameId_zero {m : RubyCore.Machine} (hwf : MachineWF m) :
    m.localFrameId 0 = 0 := by
  unfold RubyCore.Machine.localFrameId
  rw [hwf.frames_size]
  unfold RubyCore.Machine.localFrameId.go
  rw [hwf.localAlias_none]

private theorem machineWF_setLocal_eq {m : RubyCore.Machine} (hwf : MachineWF m)
    (x : String) (v : RubyCore.Value) :
    m.setLocal x v =
      let f0 := m.frames.getD 0 default
      let f' : RubyCore.Frame := { f0 with locals := (x, v) :: f0.locals.filter (·.1 != x) }
      { m with frames := m.frames.set! 0 f' } := by
  unfold RubyCore.Machine.setLocal
  have hstart : m.localFrameId (m.stack.headD 0) = 0 := by
    rw [hwf.stack_eq]; exact machineWF_localFrameId_zero hwf
  rw [hstart]
  have howner : RubyCore.Machine.setLocal.owner m x 0 0 (m.frames.size + 1) = 0 := by
    rw [hwf.frames_size]
    unfold RubyCore.Machine.setLocal.owner
    rw [machineWF_localFrameId_zero hwf]
    dsimp only
    split
    · rfl
    · rw [hwf.captured_none]
  dsimp only
  rw [howner]

theorem setLocal_machineWF {m : RubyCore.Machine} (hwf : MachineWF m)
    (x : String) (v : RubyCore.Value) :
    MachineWF (m.setLocal x v) := by
  rw [machineWF_setLocal_eq hwf x v]
  refine ⟨hwf.heap_eq, hwf.stack_eq, ?_, ?_, ?_, ?_⟩
  · simp [hwf.frames_size]
  · rw [array_set_getD_zero _ _ hwf.frames_size]; exact hwf.self_eq
  · rw [array_set_getD_zero _ _ hwf.frames_size]; exact hwf.localAlias_none
  · rw [array_set_getD_zero _ _ hwf.frames_size]; exact hwf.captured_none

private theorem setLocal_withFields_comm {m : RubyCore.Machine} (hwf : MachineWF m)
    (c : RubyCore.Ctl) (k : List RubyCore.Kont) (x : String) (v : RubyCore.Value) :
    ({ m with ctl := c, kont := k }.setLocal x v) =
      { m.setLocal x v with ctl := c, kont := k } := by
  rw [machineWF_setLocal_eq (machineWF_withFields hwf c k) x v, machineWF_setLocal_eq hwf x v]

private theorem find?_cons_eq_of_filter (x y : String) (v : RubyCore.Value)
    (xs : List (String × RubyCore.Value)) :
    ((x, v) :: xs.filter (·.1 != x)).find? (·.1 == y) =
      if y == x then some (x, v) else xs.find? (·.1 == y) := by
  by_cases hyx : y = x
  · subst hyx
    simp [List.find?]
  · have hyxB : (y == x) = false := beq_eq_false_iff_ne.mpr hyx
    have hxyB : (x == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm hyx)
    simp only [List.find?, hxyB, hyxB]
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
        rcases hd with ⟨k, kv⟩
        by_cases hkx : k = x
        · subst hkx
          simp [List.find?, hxyB, ih]
        · have hkxB : (k != x) = true := bne_iff_ne.mpr hkx
          simp only [List.filter_cons, hkxB, ↓reduceIte, List.find?]
          by_cases hky : (k == y) = true <;> simp [hky, ih]

private theorem machineWF_getLocal_eq {n : RubyCore.Machine} (hn : MachineWF n) (y : String) :
    n.getLocal y =
      (((n.frames.getD 0 default).locals.find? (·.1 == y)).map (·.2)).getD .nil := by
  unfold RubyCore.Machine.getLocal
  rw [hn.stack_eq, hn.frames_size]
  unfold RubyCore.Machine.getLocal.go
  have hhead : ([0] : List Nat).headD 0 = 0 := rfl
  rw [hhead, machineWF_localFrameId_zero hn]
  dsimp only
  cases hlu : ((n.frames.getD 0 default).locals.find? (·.1 == y)) with
  | none =>
      dsimp only
      rw [hn.captured_none]
      rfl
  | some p =>
      rcases p with ⟨k, v⟩
      rfl

theorem getLocal_setLocal {m : RubyCore.Machine} (hwf : MachineWF m)
    (x : String) (rv : RubyCore.Value) (y : String) :
    (m.setLocal x rv).getLocal y =
      if y == x then rv else m.getLocal y := by
  have hwf' := setLocal_machineWF hwf x rv
  rw [machineWF_getLocal_eq hwf' y, machineWF_getLocal_eq hwf y]
  rw [machineWF_setLocal_eq hwf x rv]
  dsimp only
  rw [array_set_getD_zero _ _ hwf.frames_size]
  rw [find?_cons_eq_of_filter]
  by_cases hyx : (y == x) = true <;> simp [hyx]

/-! ## Booted-heap dispatch facts for arithmetic, comparisons, and Booleans -/

private theorem visible_machine_irrel (m n : RubyCore.Machine) (md : RubyCore.MethodDef)
    (v : RubyCore.Value) (name : String)
    (hheap : n.heap = m.heap)
    (hself : (RubyCore.Machine.currentFrame n).self = (RubyCore.Machine.currentFrame m).self)
    (hvisible : RubyCore.Interp.visError? m v .explicit md name = none) :
    RubyCore.Interp.visError? n v .explicit md name = none := by
  cases hv : md.visibility
  · simp [RubyCore.Interp.visError?, hv]
  · simp [RubyCore.Interp.visError?, hv] at hvisible
  · have hallowed : RubyCore.isA m.heap (RubyCore.Machine.currentFrame m).self md.owner = true := by
      simpa [RubyCore.Interp.visError?, hv] using hvisible
    simpa [RubyCore.Interp.visError?, hv, hheap, hself] using hallowed

def bootedIntMethodReady (op bid : String) (args : List RubyCore.Value) : Bool :=
  let heap := RubyCore.Booted.heap
  let machine := RubyCore.Machine.initOn heap .nil
  match RubyCore.lookup heap (.int 0) op with
  | none => false
  | some (owner, md) =>
      owner == RubyCore.Boot.integerId &&
      md.builtin == some bid &&
      !md.undefined &&
      (RubyCore.Interp.crubyResolvedShadow heap
        (if md.fromPrelude then [] else
          (RubyCore.ancestors heap (RubyCore.classOf heap (.int 0))).takeWhile
            (· != RubyCore.Boot.integerId)) op md).isNone &&
      (RubyCore.Interp.visError? machine (.int 0) .explicit md op).isNone &&
      (RubyCore.Builtins.deferTwin? heap bid (.int 0) args).isNone

def bootedBoolMethodReady (b : Bool) (op bid : String) (args : List RubyCore.Value) : Bool :=
  let heap := RubyCore.Booted.heap
  let machine := RubyCore.Machine.initOn heap .nil
  let recv := RubyCore.Value.bool b
  match RubyCore.lookup heap recv op with
  | none => false
  | some (owner, md) =>
      owner == RubyCore.Boot.objectId &&
      md.builtin == some bid &&
      !md.undefined &&
      (RubyCore.Interp.crubyResolvedShadow heap
        (if md.fromPrelude then [] else
          (RubyCore.ancestors heap (RubyCore.classOf heap recv)).takeWhile
            (· != owner)) op md).isNone &&
      (RubyCore.Interp.visError? machine recv .explicit md op).isNone &&
      (RubyCore.Builtins.deferTwin? heap bid recv args).isNone

theorem booted_int_neg_ready : bootedIntMethodReady "-@" "Integer#-@" [] = true := by decide
theorem booted_int_add_ready : bootedIntMethodReady "+" "Integer#+" [.int 0] = true := by decide
theorem booted_int_sub_ready : bootedIntMethodReady "-" "Integer#-" [.int 0] = true := by decide
theorem booted_int_mul_ready : bootedIntMethodReady "*" "Integer#*" [.int 0] = true := by decide
theorem booted_int_div_ready : bootedIntMethodReady "/" "Integer#/" [.int 0] = true := by decide
theorem booted_int_mod_ready : bootedIntMethodReady "%" "Integer#%" [.int 0] = true := by decide
theorem booted_int_lt_ready : bootedIntMethodReady "<" "Integer#<" [.int 0] = true := by decide
theorem booted_int_le_ready : bootedIntMethodReady "<=" "Integer#<=" [.int 0] = true := by decide
theorem booted_int_gt_ready : bootedIntMethodReady ">" "Integer#>" [.int 0] = true := by decide
theorem booted_int_ge_ready : bootedIntMethodReady ">=" "Integer#>=" [.int 0] = true := by decide
theorem booted_int_eq_ready : bootedIntMethodReady "==" "Integer#==" [.int 0] = true := by decide

theorem booted_bool_true_not_ready : bootedBoolMethodReady true "!" "Object#!" [] = true := by decide
theorem booted_bool_false_not_ready : bootedBoolMethodReady false "!" "Object#!" [] = true := by decide
theorem booted_bool_true_eq_ready : bootedBoolMethodReady true "==" "Object#==" [.bool false] = true := by decide
theorem booted_bool_false_eq_ready : bootedBoolMethodReady false "==" "Object#==" [.bool true] = true := by decide

private theorem booted_int_dispatch_facts_for (op bid : String) (sampleArgs : List RubyCore.Value)
    (hready : bootedIntMethodReady op bid sampleArgs = true)
    (m : RubyCore.Machine) (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (x : Int) :
    ∃ md : RubyCore.MethodDef,
      RubyCore.lookup m.heap (.int x) op = some (RubyCore.Boot.integerId, md) ∧
      md.builtin = some bid ∧ md.undefined = false ∧
      RubyCore.Interp.crubyResolvedShadow m.heap
        (if md.fromPrelude then [] else
          (RubyCore.ancestors m.heap (RubyCore.classOf m.heap (.int x))).takeWhile
            (· != RubyCore.Boot.integerId)) op md = none ∧
      RubyCore.Interp.visError? m (.int x) .explicit md op = none := by
  unfold bootedIntMethodReady at hready
  cases hlookup : RubyCore.lookup RubyCore.Booted.heap (.int 0) op with
  | none => simp [hlookup] at hready
  | some pair =>
      rcases pair with ⟨owner, md⟩
      simp only [hlookup, Bool.and_eq_true] at hready
      rcases hready with ⟨⟨⟨⟨⟨howner, hbuiltin⟩, hdefined⟩, hshadow⟩, hvisible⟩, _hdefer⟩
      have howner' : owner = RubyCore.Boot.integerId := by simpa using howner
      have hbuiltin' : md.builtin = some bid := by simpa using hbuiltin
      have hdefined' : md.undefined = false := by simpa using hdefined
      have hshadow' : RubyCore.Interp.crubyResolvedShadow RubyCore.Booted.heap
          (if md.fromPrelude then [] else
            (RubyCore.ancestors RubyCore.Booted.heap
              (RubyCore.classOf RubyCore.Booted.heap (.int 0))).takeWhile
              (· != RubyCore.Boot.integerId)) op md = none := by
        simpa using hshadow
      have hvisible' : RubyCore.Interp.visError?
          (RubyCore.Machine.initOn RubyCore.Booted.heap .nil) (.int 0) .explicit md op = none := by
        simpa using hvisible
      have hlookupX : RubyCore.lookup m.heap (.int x) op = some (RubyCore.Boot.integerId, md) := by
        have hirrel : RubyCore.lookup m.heap (.int x) op = RubyCore.lookup m.heap (.int 0) op := by
          rw [hheap]; rfl
        rw [hirrel, hheap, hlookup, howner']
      have hshadowX : RubyCore.Interp.crubyResolvedShadow m.heap
          (if md.fromPrelude then [] else
            (RubyCore.ancestors m.heap (RubyCore.classOf m.heap (.int x))).takeWhile
              (· != RubyCore.Boot.integerId)) op md = none := by
        have hanc : RubyCore.ancestors m.heap (RubyCore.classOf m.heap (.int x)) =
            RubyCore.ancestors m.heap (RubyCore.classOf m.heap (.int 0)) := by
          rw [hheap]; rfl
        rw [hanc, hheap]; exact hshadow'
      have hvisX := visible_machine_irrel (RubyCore.Machine.initOn RubyCore.Booted.heap .nil) m md
        (.int 0) op (by simpa [RubyCore.Machine.initOn] using hheap)
        (by simpa [RubyCore.Machine.currentFrame, RubyCore.Machine.initOn] using hself) hvisible'
      have hvisX' : RubyCore.Interp.visError? m (.int x) .explicit md op = none := by
        cases hv : md.visibility <;> simp [RubyCore.Interp.visError?, hv] at hvisX ⊢
        simpa using hvisX
      exact ⟨md, hlookupX, hbuiltin', hdefined', hshadowX, hvisX'⟩

private theorem booted_bool_dispatch_facts_for (b : Bool) (op bid : String)
    (sampleArgs : List RubyCore.Value)
    (hready : bootedBoolMethodReady b op bid sampleArgs = true)
    (m : RubyCore.Machine) (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId) :
    ∃ md : RubyCore.MethodDef,
      RubyCore.lookup m.heap (.bool b) op = some (RubyCore.Boot.objectId, md) ∧
      md.builtin = some bid ∧ md.undefined = false ∧
      RubyCore.Interp.crubyResolvedShadow m.heap
        (if md.fromPrelude then [] else
          (RubyCore.ancestors m.heap (RubyCore.classOf m.heap (.bool b))).takeWhile
            (· != RubyCore.Boot.objectId)) op md = none ∧
      RubyCore.Interp.visError? m (.bool b) .explicit md op = none := by
  unfold bootedBoolMethodReady at hready
  cases hlookup : RubyCore.lookup RubyCore.Booted.heap (.bool b) op with
  | none => simp [hlookup] at hready
  | some pair =>
      rcases pair with ⟨owner, md⟩
      simp only [hlookup, Bool.and_eq_true] at hready
      rcases hready with ⟨⟨⟨⟨⟨howner, hbuiltin⟩, hdefined⟩, hshadow⟩, hvisible⟩, _hdefer⟩
      have howner' : owner = RubyCore.Boot.objectId := by simpa using howner
      have hbuiltin' : md.builtin = some bid := by simpa using hbuiltin
      have hdefined' : md.undefined = false := by simpa using hdefined
      have hshadow' : RubyCore.Interp.crubyResolvedShadow RubyCore.Booted.heap
          (if md.fromPrelude then [] else
            (RubyCore.ancestors RubyCore.Booted.heap
              (RubyCore.classOf RubyCore.Booted.heap (.bool b))).takeWhile
              (· != owner)) op md = none := by
        simpa using hshadow
      have hvisible' : RubyCore.Interp.visError?
          (RubyCore.Machine.initOn RubyCore.Booted.heap .nil) (.bool b) .explicit md op = none := by
        simpa using hvisible
      have hvisM := visible_machine_irrel (RubyCore.Machine.initOn RubyCore.Booted.heap .nil) m md
        (.bool b) op (by simpa [RubyCore.Machine.initOn] using hheap)
        (by simpa [RubyCore.Machine.currentFrame, RubyCore.Machine.initOn] using hself) hvisible'
      refine ⟨md, ?_, hbuiltin', hdefined', ?_, hvisM⟩
      · rw [hheap, hlookup, howner']
      · rw [hheap, ← howner']; exact hshadow'

private theorem valueEq_int_int (h : RubyCore.Heap) (x y : Int) :
    RubyCore.valueEq h (.int x) (.int y) = decide (x = y) := by
  have h1 : RubyCore.valueEq h (.int x) (.int y) =
      RubyCore.valueEqFuel (9999 + 1) h (.int x) (.int y) := rfl
  rw [h1]
  unfold RubyCore.valueEqFuel
  have hc1 : RubyCore.complexPayload? h (.int x) = none := rfl
  have hc2 : RubyCore.complexPayload? h (.int y) = none := rfl
  have hr1 : RubyCore.rationalPayload? h (.int x) = none := rfl
  have hr2 : RubyCore.rationalPayload? h (.int y) = none := rfl
  rw [hc1, hc2, hr1, hr2]
  dsimp only [RubyCore.Value.identEq]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]

private theorem hasProgramEq_booted_int (h : RubyCore.Heap) (hh : h = RubyCore.Booted.heap) (y : Int) :
    RubyCore.Builtins.hasProgramEq h (.int y) = false := by
  rw [hh]
  change RubyCore.Builtins.hasProgramEq RubyCore.Booted.heap (.int 0) = false
  decide

private theorem unrepByte_int (h : RubyCore.Heap) (x : Int) :
    RubyCore.Builtins.unrepresentableByteStr h (.int x) = false := rfl

private theorem unrepByte_bool (h : RubyCore.Heap) (b : Bool) :
    RubyCore.Builtins.unrepresentableByteStr h (.bool b) = false := by
  cases b <;> rfl

private theorem cplxImpure_int (h : RubyCore.Heap) (x : Int) :
    RubyCore.Builtins.complexEqualityImpure h 100 (.int x) = false := by
  have h1 : RubyCore.Builtins.complexEqualityImpure h 100 (.int x) =
      RubyCore.Builtins.complexEqualityImpure h (99 + 1) (.int x) := rfl
  rw [h1]; unfold RubyCore.Builtins.complexEqualityImpure
  rfl

private theorem cplxImpure_bool (h : RubyCore.Heap) (b : Bool) :
    RubyCore.Builtins.complexEqualityImpure h 100 (.bool b) = false := by
  have h1 : RubyCore.Builtins.complexEqualityImpure h 100 (.bool b) =
      RubyCore.Builtins.complexEqualityImpure h (99 + 1) (.bool b) := rfl
  rw [h1]; unfold RubyCore.Builtins.complexEqualityImpure
  cases b <;> rfl

private theorem builtins_run_preamble (bid : String) (recv : RubyCore.Value)
    (args : List RubyCore.Value) (m : RubyCore.Machine)
    (hbyte : (recv :: args).any (RubyCore.Builtins.unrepresentableByteStr m.heap) = false)
    (hcplx : (recv :: args).any (RubyCore.Builtins.complexEqualityImpure m.heap 100) = false)
    (hzero : RubyCore.Builtins.zeroArgBids.contains bid = false ∨ args = [])
    (hdup : (RubyCore.Builtins.dupBids.contains bid || RubyCore.Builtins.cloneBids.contains bid) = false) :
    RubyCore.Builtins.run bid recv args m = RubyCore.Builtins.runObjects bid recv args m := by
  unfold RubyCore.Builtins.run
  dsimp only
  have h1 : ((recv :: args).any (RubyCore.Builtins.unrepresentableByteStr m.heap) &&
      !RubyCore.Builtins.byteStrAwareBids.contains bid &&
      !RubyCore.Builtins.dupBids.contains bid &&
      !RubyCore.Builtins.cloneBids.contains bid) = false := by
    simp [hbyte]
  have h2 : (bid != "Complex#eql?" && (bid.endsWith "#==" || bid.endsWith "#eql?" ||
      bid.endsWith "#!=" || RubyCore.Builtins.pureEqualityBids.contains bid) &&
      (recv :: args).any (RubyCore.Builtins.complexEqualityImpure m.heap 100)) = false := by
    simp [hcplx]
  have h3 : (RubyCore.Builtins.zeroArgBids.contains bid && !args.isEmpty) = false := by
    rcases hzero with hzero | hzero
    · rw [hzero]; rfl
    · subst hzero; simp
  have h4 : (RubyCore.Builtins.dupBids.contains bid || RubyCore.Builtins.cloneBids.contains bid) = false := hdup
  rw [h1, h2, h3, h4]
  rfl

private theorem int_cmp_bool_lt (x y : Int) :
    (compare x y == .lt) = decide (x < y) := by
  rw [Bool.eq_iff_iff]
  unfold compare instOrdInt compareOfLessAndEq
  dsimp only
  split
  · simp_all
  · split <;> simp_all <;> try omega

private theorem int_cmp_bool_le (x y : Int) :
    (compare x y != .gt) = decide (x ≤ y) := by
  rw [Bool.eq_iff_iff]
  unfold compare instOrdInt compareOfLessAndEq
  dsimp only
  split
  · simp_all; try omega
  · split <;> simp_all <;> try omega

private theorem int_cmp_bool_gt (x y : Int) :
    (compare x y == .gt) = decide (y < x) := by
  rw [Bool.eq_iff_iff]
  unfold compare instOrdInt compareOfLessAndEq
  dsimp only
  split
  · simp_all; try omega
  · split <;> simp_all <;> try omega

private theorem int_cmp_bool_ge (x y : Int) :
    (compare x y != .lt) = decide (y ≤ x) := by
  rw [Bool.eq_iff_iff]
  unfold compare instOrdInt compareOfLessAndEq
  dsimp only
  split
  · simp_all; try omega
  · split <;> simp_all <;> try omega

private theorem booted_int_un_neg_invoke (m : RubyCore.Machine)
    (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (x : Int) :
    RubyCore.Interp.invoke m (.int x) .explicit "-@" [] none =
      .next (RubyCore.Interp.withCtl m (.value (.int (-x)))) := by
  obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
    booted_int_dispatch_facts_for "-@" "Integer#-@" [] booted_int_neg_ready m hheap hself x
  have hdefer : RubyCore.Builtins.deferTwin? m.heap "Integer#-@" (.int x) [] = none := by
    simp [RubyCore.Builtins.deferTwin?, RubyCore.Builtins.reprDefer?,
      RubyCore.Builtins.coerceDefer?, RubyCore.Builtins.toAryDefer?,
      RubyCore.Builtins.strCmpDefer?, RubyCore.Builtins.strCmpTwin?]
  have hrun : RubyCore.Builtins.run "Integer#-@" (.int x) [] m = .ok (.int (-x)) m := by
    rw [builtins_run_preamble "Integer#-@" (.int x) [] m
      (by simp [unrepByte_int]) (by simp [cplxImpure_int]) (Or.inr rfl) (by decide)]
    have hdisp : RubyCore.Builtins.runObjects "Integer#-@" (.int x) [] m =
        RubyCore.Builtins.runNumerics "Integer#-@" (.int x) [] m := rfl
    rw [hdisp]
    simp [RubyCore.Builtins.runNumerics]
  simp [RubyCore.Interp.invoke, RubyCore.Interp.invoke.invokeDispatch,
    hlookup, hbuiltin, hdefined, hshadow, hvisible, hdefer, hrun,
    RubyCore.Interp.nativeDupBid, RubyCore.Interp.nativeCloneBid,
    RubyCore.Interp.requireBid, RubyCore.Interp.enumBid,
    RubyCore.Interp.nativeIteratorBid, RubyCore.Interp.procCallBid,
    RubyCore.Interp.arrayMapBid, RubyCore.Interp.appendKwHash,
    RubyCore.Builtins.dupBids, RubyCore.Builtins.cloneBids]

private theorem booted_int_add_invoke (m : RubyCore.Machine)
    (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (x y : Int) :
    RubyCore.Interp.invoke m (.int x) .explicit "+" [.int y] none =
      .next (RubyCore.Interp.withCtl m (.value (.int (x + y)))) := by
  obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
    booted_int_dispatch_facts_for "+" "Integer#+" [.int 0] booted_int_add_ready m hheap hself x
  have hdefer : RubyCore.Builtins.deferTwin? m.heap "Integer#+" (.int x) [.int y] = none := by
    cases y <;> simp [RubyCore.Builtins.deferTwin?, RubyCore.Builtins.reprDefer?,
      RubyCore.Builtins.coerceDefer?, RubyCore.Builtins.toAryDefer?,
      RubyCore.Builtins.strCmpDefer?, RubyCore.Builtins.strCmpTwin?,
      RubyCore.Builtins.num?, RubyCore.nativeReal, RubyCore.rationalPayload?,
      RubyCore.complexPayload?]
  have hrun : RubyCore.Builtins.run "Integer#+" (.int x) [.int y] m = .ok (.int (x + y)) m := by
    rw [builtins_run_preamble "Integer#+" (.int x) [.int y] m
      (by simp [unrepByte_int]) (by simp [cplxImpure_int]) (Or.inl (by decide)) (by decide)]
    have hdisp : RubyCore.Builtins.runObjects "Integer#+" (.int x) [.int y] m =
        RubyCore.Builtins.runNumerics "Integer#+" (.int x) [.int y] m := rfl
    rw [hdisp]
    simp [RubyCore.Builtins.runNumerics, RubyCore.Builtins.binArg,
      RubyCore.Builtins.numBin, RubyCore.Builtins.num?]
  simp [RubyCore.Interp.invoke, RubyCore.Interp.invoke.invokeDispatch,
    hlookup, hbuiltin, hdefined, hshadow, hvisible, hdefer, hrun,
    RubyCore.Interp.nativeDupBid, RubyCore.Interp.nativeCloneBid,
    RubyCore.Interp.requireBid, RubyCore.Interp.enumBid,
    RubyCore.Interp.nativeIteratorBid, RubyCore.Interp.procCallBid,
    RubyCore.Interp.arrayMapBid, RubyCore.Interp.appendKwHash,
    RubyCore.Builtins.dupBids, RubyCore.Builtins.cloneBids]

private theorem booted_int_sub_invoke (m : RubyCore.Machine)
    (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (x y : Int) :
    RubyCore.Interp.invoke m (.int x) .explicit "-" [.int y] none =
      .next (RubyCore.Interp.withCtl m (.value (.int (x - y)))) := by
  obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
    booted_int_dispatch_facts_for "-" "Integer#-" [.int 0] booted_int_sub_ready m hheap hself x
  have hdefer : RubyCore.Builtins.deferTwin? m.heap "Integer#-" (.int x) [.int y] = none := by
    cases y <;> simp [RubyCore.Builtins.deferTwin?, RubyCore.Builtins.reprDefer?,
      RubyCore.Builtins.coerceDefer?, RubyCore.Builtins.toAryDefer?,
      RubyCore.Builtins.strCmpDefer?, RubyCore.Builtins.strCmpTwin?,
      RubyCore.Builtins.num?, RubyCore.nativeReal, RubyCore.rationalPayload?,
      RubyCore.complexPayload?]
  have hrun : RubyCore.Builtins.run "Integer#-" (.int x) [.int y] m = .ok (.int (x - y)) m := by
    rw [builtins_run_preamble "Integer#-" (.int x) [.int y] m
      (by simp [unrepByte_int]) (by simp [cplxImpure_int]) (Or.inl (by decide)) (by decide)]
    have hdisp : RubyCore.Builtins.runObjects "Integer#-" (.int x) [.int y] m =
        RubyCore.Builtins.runNumerics "Integer#-" (.int x) [.int y] m := rfl
    rw [hdisp]
    simp [RubyCore.Builtins.runNumerics, RubyCore.Builtins.binArg,
      RubyCore.Builtins.numBin, RubyCore.Builtins.num?]
  simp [RubyCore.Interp.invoke, RubyCore.Interp.invoke.invokeDispatch,
    hlookup, hbuiltin, hdefined, hshadow, hvisible, hdefer, hrun,
    RubyCore.Interp.nativeDupBid, RubyCore.Interp.nativeCloneBid,
    RubyCore.Interp.requireBid, RubyCore.Interp.enumBid,
    RubyCore.Interp.nativeIteratorBid, RubyCore.Interp.procCallBid,
    RubyCore.Interp.arrayMapBid, RubyCore.Interp.appendKwHash,
    RubyCore.Builtins.dupBids, RubyCore.Builtins.cloneBids]

private theorem booted_int_mul_invoke (m : RubyCore.Machine)
    (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (x y : Int) :
    RubyCore.Interp.invoke m (.int x) .explicit "*" [.int y] none =
      .next (RubyCore.Interp.withCtl m (.value (.int (x * y)))) := by
  obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
    booted_int_dispatch_facts_for "*" "Integer#*" [.int 0] booted_int_mul_ready m hheap hself x
  have hdefer : RubyCore.Builtins.deferTwin? m.heap "Integer#*" (.int x) [.int y] = none := by
    cases y <;> simp [RubyCore.Builtins.deferTwin?, RubyCore.Builtins.reprDefer?,
      RubyCore.Builtins.coerceDefer?, RubyCore.Builtins.toAryDefer?,
      RubyCore.Builtins.strCmpDefer?, RubyCore.Builtins.strCmpTwin?,
      RubyCore.Builtins.num?, RubyCore.nativeReal, RubyCore.rationalPayload?,
      RubyCore.complexPayload?]
  have hrun : RubyCore.Builtins.run "Integer#*" (.int x) [.int y] m = .ok (.int (x * y)) m := by
    rw [builtins_run_preamble "Integer#*" (.int x) [.int y] m
      (by simp [unrepByte_int]) (by simp [cplxImpure_int]) (Or.inl (by decide)) (by decide)]
    have hdisp : RubyCore.Builtins.runObjects "Integer#*" (.int x) [.int y] m =
        RubyCore.Builtins.runNumerics "Integer#*" (.int x) [.int y] m := rfl
    rw [hdisp]
    simp [RubyCore.Builtins.runNumerics, RubyCore.Builtins.binArg,
      RubyCore.Builtins.numBin, RubyCore.Builtins.num?]
  simp [RubyCore.Interp.invoke, RubyCore.Interp.invoke.invokeDispatch,
    hlookup, hbuiltin, hdefined, hshadow, hvisible, hdefer, hrun,
    RubyCore.Interp.nativeDupBid, RubyCore.Interp.nativeCloneBid,
    RubyCore.Interp.requireBid, RubyCore.Interp.enumBid,
    RubyCore.Interp.nativeIteratorBid, RubyCore.Interp.procCallBid,
    RubyCore.Interp.arrayMapBid, RubyCore.Interp.appendKwHash,
    RubyCore.Builtins.dupBids, RubyCore.Builtins.cloneBids]

private theorem booted_int_div_invoke (m : RubyCore.Machine)
    (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (x y : Int) (hy : y ≠ 0) :
    RubyCore.Interp.invoke m (.int x) .explicit "/" [.int y] none =
      .next (RubyCore.Interp.withCtl m (.value (.int (Int.fdiv x y)))) := by
  obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
    booted_int_dispatch_facts_for "/" "Integer#/" [.int 0] booted_int_div_ready m hheap hself x
  have hdefer : RubyCore.Builtins.deferTwin? m.heap "Integer#/" (.int x) [.int y] = none := by
    cases y <;> simp [RubyCore.Builtins.deferTwin?, RubyCore.Builtins.reprDefer?,
      RubyCore.Builtins.coerceDefer?, RubyCore.Builtins.toAryDefer?,
      RubyCore.Builtins.strCmpDefer?, RubyCore.Builtins.strCmpTwin?,
      RubyCore.Builtins.num?, RubyCore.nativeReal, RubyCore.rationalPayload?,
      RubyCore.complexPayload?]
  have hrun : RubyCore.Builtins.run "Integer#/" (.int x) [.int y] m = .ok (.int (Int.fdiv x y)) m := by
    rw [builtins_run_preamble "Integer#/" (.int x) [.int y] m
      (by simp [unrepByte_int]) (by simp [cplxImpure_int]) (Or.inl (by decide)) (by decide)]
    have hdisp : RubyCore.Builtins.runObjects "Integer#/" (.int x) [.int y] m =
        RubyCore.Builtins.runNumerics "Integer#/" (.int x) [.int y] m := rfl
    rw [hdisp]
    simp [RubyCore.Builtins.runNumerics, RubyCore.Builtins.binArg,
      RubyCore.Builtins.numBin, RubyCore.Builtins.num?,
      RubyCore.rationalPayload?, hy]
  simp [RubyCore.Interp.invoke, RubyCore.Interp.invoke.invokeDispatch,
    hlookup, hbuiltin, hdefined, hshadow, hvisible, hdefer, hrun,
    RubyCore.Interp.nativeDupBid, RubyCore.Interp.nativeCloneBid,
    RubyCore.Interp.requireBid, RubyCore.Interp.enumBid,
    RubyCore.Interp.nativeIteratorBid, RubyCore.Interp.procCallBid,
    RubyCore.Interp.arrayMapBid, RubyCore.Interp.appendKwHash,
    RubyCore.Builtins.dupBids, RubyCore.Builtins.cloneBids]

private theorem booted_int_mod_invoke (m : RubyCore.Machine)
    (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (x y : Int) (hy : y ≠ 0) :
    RubyCore.Interp.invoke m (.int x) .explicit "%" [.int y] none =
      .next (RubyCore.Interp.withCtl m (.value (.int (Int.fmod x y)))) := by
  obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
    booted_int_dispatch_facts_for "%" "Integer#%" [.int 0] booted_int_mod_ready m hheap hself x
  have hdefer : RubyCore.Builtins.deferTwin? m.heap "Integer#%" (.int x) [.int y] = none := by
    cases y <;> simp [RubyCore.Builtins.deferTwin?, RubyCore.Builtins.reprDefer?,
      RubyCore.Builtins.coerceDefer?, RubyCore.Builtins.toAryDefer?,
      RubyCore.Builtins.strCmpDefer?, RubyCore.Builtins.strCmpTwin?,
      RubyCore.Builtins.num?, RubyCore.nativeReal, RubyCore.rationalPayload?,
      RubyCore.complexPayload?]
  have hrun : RubyCore.Builtins.run "Integer#%" (.int x) [.int y] m = .ok (.int (Int.fmod x y)) m := by
    rw [builtins_run_preamble "Integer#%" (.int x) [.int y] m
      (by simp [unrepByte_int]) (by simp [cplxImpure_int]) (Or.inl (by decide)) (by decide)]
    have hdisp : RubyCore.Builtins.runObjects "Integer#%" (.int x) [.int y] m =
        RubyCore.Builtins.runNumerics "Integer#%" (.int x) [.int y] m := rfl
    rw [hdisp]
    simp [RubyCore.Builtins.runNumerics, RubyCore.Builtins.binArg,
      RubyCore.Builtins.numBin, RubyCore.Builtins.num?, hy]
  simp [RubyCore.Interp.invoke, RubyCore.Interp.invoke.invokeDispatch,
    hlookup, hbuiltin, hdefined, hshadow, hvisible, hdefer, hrun,
    RubyCore.Interp.nativeDupBid, RubyCore.Interp.nativeCloneBid,
    RubyCore.Interp.requireBid, RubyCore.Interp.enumBid,
    RubyCore.Interp.nativeIteratorBid, RubyCore.Interp.procCallBid,
    RubyCore.Interp.arrayMapBid, RubyCore.Interp.appendKwHash,
    RubyCore.Builtins.dupBids, RubyCore.Builtins.cloneBids]

private theorem booted_int_lt_invoke (m : RubyCore.Machine)
    (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (x y : Int) :
    RubyCore.Interp.invoke m (.int x) .explicit "<" [.int y] none =
      .next (RubyCore.Interp.withCtl m (.value (.bool (decide (x < y))))) := by
  obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
    booted_int_dispatch_facts_for "<" "Integer#<" [.int 0] booted_int_lt_ready m hheap hself x
  have hdefer : RubyCore.Builtins.deferTwin? m.heap "Integer#<" (.int x) [.int y] = none := by
    cases y <;> simp [RubyCore.Builtins.deferTwin?, RubyCore.Builtins.reprDefer?,
      RubyCore.Builtins.coerceDefer?, RubyCore.Builtins.toAryDefer?,
      RubyCore.Builtins.strCmpDefer?, RubyCore.Builtins.strCmpTwin?,
      RubyCore.Builtins.num?, RubyCore.nativeReal, RubyCore.rationalPayload?,
      RubyCore.complexPayload?]
  have hrun : RubyCore.Builtins.run "Integer#<" (.int x) [.int y] m =
      .ok (.bool (decide (x < y))) m := by
    rw [builtins_run_preamble "Integer#<" (.int x) [.int y] m
      (by simp [unrepByte_int]) (by simp [cplxImpure_int]) (Or.inl (by decide)) (by decide)]
    have hdisp : RubyCore.Builtins.runObjects "Integer#<" (.int x) [.int y] m =
        RubyCore.Builtins.runNumerics "Integer#<" (.int x) [.int y] m := rfl
    rw [hdisp]
    simp only [RubyCore.Builtins.runNumerics, RubyCore.Builtins.binArg,
      RubyCore.Builtins.numCmp, RubyCore.Builtins.num?]
    exact congrArg (fun b => RubyCore.BRes.ok (.bool b) m) (int_cmp_bool_lt x y)
  simp [RubyCore.Interp.invoke, RubyCore.Interp.invoke.invokeDispatch,
    hlookup, hbuiltin, hdefined, hshadow, hvisible, hdefer, hrun,
    RubyCore.Interp.nativeDupBid, RubyCore.Interp.nativeCloneBid,
    RubyCore.Interp.requireBid, RubyCore.Interp.enumBid,
    RubyCore.Interp.nativeIteratorBid, RubyCore.Interp.procCallBid,
    RubyCore.Interp.arrayMapBid, RubyCore.Interp.appendKwHash,
    RubyCore.Builtins.dupBids, RubyCore.Builtins.cloneBids]

private theorem booted_int_le_invoke (m : RubyCore.Machine)
    (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (x y : Int) :
    RubyCore.Interp.invoke m (.int x) .explicit "<=" [.int y] none =
      .next (RubyCore.Interp.withCtl m (.value (.bool (decide (x ≤ y))))) := by
  obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
    booted_int_dispatch_facts_for "<=" "Integer#<=" [.int 0] booted_int_le_ready m hheap hself x
  have hdefer : RubyCore.Builtins.deferTwin? m.heap "Integer#<=" (.int x) [.int y] = none := by
    cases y <;> simp [RubyCore.Builtins.deferTwin?, RubyCore.Builtins.reprDefer?,
      RubyCore.Builtins.coerceDefer?, RubyCore.Builtins.toAryDefer?,
      RubyCore.Builtins.strCmpDefer?, RubyCore.Builtins.strCmpTwin?,
      RubyCore.Builtins.num?, RubyCore.nativeReal, RubyCore.rationalPayload?,
      RubyCore.complexPayload?]
  have hrun : RubyCore.Builtins.run "Integer#<=" (.int x) [.int y] m =
      .ok (.bool (decide (x ≤ y))) m := by
    rw [builtins_run_preamble "Integer#<=" (.int x) [.int y] m
      (by simp [unrepByte_int]) (by simp [cplxImpure_int]) (Or.inl (by decide)) (by decide)]
    have hdisp : RubyCore.Builtins.runObjects "Integer#<=" (.int x) [.int y] m =
        RubyCore.Builtins.runNumerics "Integer#<=" (.int x) [.int y] m := rfl
    rw [hdisp]
    simp only [RubyCore.Builtins.runNumerics, RubyCore.Builtins.binArg,
      RubyCore.Builtins.numCmp, RubyCore.Builtins.num?]
    exact congrArg (fun b => RubyCore.BRes.ok (.bool b) m) (int_cmp_bool_le x y)
  simp [RubyCore.Interp.invoke, RubyCore.Interp.invoke.invokeDispatch,
    hlookup, hbuiltin, hdefined, hshadow, hvisible, hdefer, hrun,
    RubyCore.Interp.nativeDupBid, RubyCore.Interp.nativeCloneBid,
    RubyCore.Interp.requireBid, RubyCore.Interp.enumBid,
    RubyCore.Interp.nativeIteratorBid, RubyCore.Interp.procCallBid,
    RubyCore.Interp.arrayMapBid, RubyCore.Interp.appendKwHash,
    RubyCore.Builtins.dupBids, RubyCore.Builtins.cloneBids]

private theorem booted_int_gt_invoke (m : RubyCore.Machine)
    (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (x y : Int) :
    RubyCore.Interp.invoke m (.int x) .explicit ">" [.int y] none =
      .next (RubyCore.Interp.withCtl m (.value (.bool (decide (y < x))))) := by
  obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
    booted_int_dispatch_facts_for ">" "Integer#>" [.int 0] booted_int_gt_ready m hheap hself x
  have hdefer : RubyCore.Builtins.deferTwin? m.heap "Integer#>" (.int x) [.int y] = none := by
    cases y <;> simp [RubyCore.Builtins.deferTwin?, RubyCore.Builtins.reprDefer?,
      RubyCore.Builtins.coerceDefer?, RubyCore.Builtins.toAryDefer?,
      RubyCore.Builtins.strCmpDefer?, RubyCore.Builtins.strCmpTwin?,
      RubyCore.Builtins.num?, RubyCore.nativeReal, RubyCore.rationalPayload?,
      RubyCore.complexPayload?]
  have hrun : RubyCore.Builtins.run "Integer#>" (.int x) [.int y] m =
      .ok (.bool (decide (y < x))) m := by
    rw [builtins_run_preamble "Integer#>" (.int x) [.int y] m
      (by simp [unrepByte_int]) (by simp [cplxImpure_int]) (Or.inl (by decide)) (by decide)]
    have hdisp : RubyCore.Builtins.runObjects "Integer#>" (.int x) [.int y] m =
        RubyCore.Builtins.runNumerics "Integer#>" (.int x) [.int y] m := rfl
    rw [hdisp]
    simp only [RubyCore.Builtins.runNumerics, RubyCore.Builtins.binArg,
      RubyCore.Builtins.numCmp, RubyCore.Builtins.num?]
    exact congrArg (fun b => RubyCore.BRes.ok (.bool b) m) (int_cmp_bool_gt x y)
  simp [RubyCore.Interp.invoke, RubyCore.Interp.invoke.invokeDispatch,
    hlookup, hbuiltin, hdefined, hshadow, hvisible, hdefer, hrun,
    RubyCore.Interp.nativeDupBid, RubyCore.Interp.nativeCloneBid,
    RubyCore.Interp.requireBid, RubyCore.Interp.enumBid,
    RubyCore.Interp.nativeIteratorBid, RubyCore.Interp.procCallBid,
    RubyCore.Interp.arrayMapBid, RubyCore.Interp.appendKwHash,
    RubyCore.Builtins.dupBids, RubyCore.Builtins.cloneBids]

private theorem booted_int_ge_invoke (m : RubyCore.Machine)
    (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (x y : Int) :
    RubyCore.Interp.invoke m (.int x) .explicit ">=" [.int y] none =
      .next (RubyCore.Interp.withCtl m (.value (.bool (decide (y ≤ x))))) := by
  obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
    booted_int_dispatch_facts_for ">=" "Integer#>=" [.int 0] booted_int_ge_ready m hheap hself x
  have hdefer : RubyCore.Builtins.deferTwin? m.heap "Integer#>=" (.int x) [.int y] = none := by
    cases y <;> simp [RubyCore.Builtins.deferTwin?, RubyCore.Builtins.reprDefer?,
      RubyCore.Builtins.coerceDefer?, RubyCore.Builtins.toAryDefer?,
      RubyCore.Builtins.strCmpDefer?, RubyCore.Builtins.strCmpTwin?,
      RubyCore.Builtins.num?, RubyCore.nativeReal, RubyCore.rationalPayload?,
      RubyCore.complexPayload?]
  have hrun : RubyCore.Builtins.run "Integer#>=" (.int x) [.int y] m =
      .ok (.bool (decide (y ≤ x))) m := by
    rw [builtins_run_preamble "Integer#>=" (.int x) [.int y] m
      (by simp [unrepByte_int]) (by simp [cplxImpure_int]) (Or.inl (by decide)) (by decide)]
    have hdisp : RubyCore.Builtins.runObjects "Integer#>=" (.int x) [.int y] m =
        RubyCore.Builtins.runNumerics "Integer#>=" (.int x) [.int y] m := rfl
    rw [hdisp]
    simp only [RubyCore.Builtins.runNumerics, RubyCore.Builtins.binArg,
      RubyCore.Builtins.numCmp, RubyCore.Builtins.num?]
    exact congrArg (fun b => RubyCore.BRes.ok (.bool b) m) (int_cmp_bool_ge x y)
  simp [RubyCore.Interp.invoke, RubyCore.Interp.invoke.invokeDispatch,
    hlookup, hbuiltin, hdefined, hshadow, hvisible, hdefer, hrun,
    RubyCore.Interp.nativeDupBid, RubyCore.Interp.nativeCloneBid,
    RubyCore.Interp.requireBid, RubyCore.Interp.enumBid,
    RubyCore.Interp.nativeIteratorBid, RubyCore.Interp.procCallBid,
    RubyCore.Interp.arrayMapBid, RubyCore.Interp.appendKwHash,
    RubyCore.Builtins.dupBids, RubyCore.Builtins.cloneBids]

private theorem booted_int_eq_invoke (m : RubyCore.Machine)
    (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (x y : Int) :
    RubyCore.Interp.invoke m (.int x) .explicit "==" [.int y] none =
      .next (RubyCore.Interp.withCtl m (.value (.bool (decide (x = y))))) := by
  obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
    booted_int_dispatch_facts_for "==" "Integer#==" [.int 0] booted_int_eq_ready m hheap hself x
  have hprogEq : ∀ z : Int, RubyCore.Builtins.hasProgramEq m.heap (.int z) = false :=
    fun z => hasProgramEq_booted_int m.heap hheap z
  have hdefer : RubyCore.Builtins.deferTwin? m.heap "Integer#==" (.int x) [.int y] = none := by
    cases y <;> simp [RubyCore.Builtins.deferTwin?, RubyCore.Builtins.reprDefer?,
      RubyCore.Builtins.coerceDefer?, RubyCore.Builtins.toAryDefer?,
      RubyCore.Builtins.strCmpDefer?, RubyCore.Builtins.strCmpTwin?,
      RubyCore.Builtins.num?, RubyCore.nativeReal, RubyCore.rationalPayload?,
      RubyCore.complexPayload?]
  have hrun : RubyCore.Builtins.run "Integer#==" (.int x) [.int y] m =
      .ok (.bool (decide (x = y))) m := by
    rw [builtins_run_preamble "Integer#==" (.int x) [.int y] m
      (by simp [unrepByte_int]) (by simp [cplxImpure_int]) (Or.inl (by decide)) (by decide)]
    have hdisp : RubyCore.Builtins.runObjects "Integer#==" (.int x) [.int y] m =
        RubyCore.Builtins.runNumerics "Integer#==" (.int x) [.int y] m := rfl
    rw [hdisp]
    simp [RubyCore.Builtins.runNumerics, RubyCore.Builtins.binArg, valueEq_int_int]
  simp [RubyCore.Interp.invoke, RubyCore.Interp.invoke.invokeDispatch,
    hlookup, hbuiltin, hdefined, hshadow, hvisible, hdefer, hrun,
    RubyCore.Interp.nativeDupBid, RubyCore.Interp.nativeCloneBid,
    RubyCore.Interp.requireBid, RubyCore.Interp.enumBid,
    RubyCore.Interp.nativeIteratorBid, RubyCore.Interp.procCallBid,
    RubyCore.Interp.arrayMapBid, RubyCore.Interp.appendKwHash,
    RubyCore.Builtins.dupBids, RubyCore.Builtins.cloneBids]

private theorem booted_bool_not_invoke (m : RubyCore.Machine)
    (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (b : Bool) :
    RubyCore.Interp.invoke m (.bool b) .explicit "!" [] none =
      .next (RubyCore.Interp.withCtl m (.value (.bool (!b)))) := by
  cases b with
  | true =>
      obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
        booted_bool_dispatch_facts_for true "!" "Object#!" []
          booted_bool_true_not_ready m hheap hself
      have hdefer : RubyCore.Builtins.deferTwin? m.heap "Object#!" (.bool true) [] = none := by
        simp [RubyCore.Builtins.deferTwin?, RubyCore.Builtins.reprDefer?,
          RubyCore.Builtins.coerceDefer?, RubyCore.Builtins.toAryDefer?,
          RubyCore.Builtins.strCmpDefer?, RubyCore.Builtins.strCmpTwin?]
      have hrun : RubyCore.Builtins.run "Object#!" (.bool true) [] m = .ok (.bool false) m := by
        rw [builtins_run_preamble "Object#!" (.bool true) [] m
          (by simp [unrepByte_bool]) (by simp [cplxImpure_bool]) (Or.inr rfl) (by decide)]
        rfl
      simp [RubyCore.Interp.invoke, RubyCore.Interp.invoke.invokeDispatch,
        hlookup, hbuiltin, hdefined, hshadow, hvisible, hdefer, hrun,
        RubyCore.Interp.nativeDupBid, RubyCore.Interp.nativeCloneBid,
        RubyCore.Interp.requireBid, RubyCore.Interp.enumBid,
        RubyCore.Interp.nativeIteratorBid, RubyCore.Interp.procCallBid,
        RubyCore.Interp.arrayMapBid, RubyCore.Interp.appendKwHash,
        RubyCore.Builtins.dupBids, RubyCore.Builtins.cloneBids]
  | false =>
      obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
        booted_bool_dispatch_facts_for false "!" "Object#!" []
          booted_bool_false_not_ready m hheap hself
      have hdefer : RubyCore.Builtins.deferTwin? m.heap "Object#!" (.bool false) [] = none := by
        simp [RubyCore.Builtins.deferTwin?, RubyCore.Builtins.reprDefer?,
          RubyCore.Builtins.coerceDefer?, RubyCore.Builtins.toAryDefer?,
          RubyCore.Builtins.strCmpDefer?, RubyCore.Builtins.strCmpTwin?]
      have hrun : RubyCore.Builtins.run "Object#!" (.bool false) [] m = .ok (.bool true) m := by
        rw [builtins_run_preamble "Object#!" (.bool false) [] m
          (by simp [unrepByte_bool]) (by simp [cplxImpure_bool]) (Or.inr rfl) (by decide)]
        rfl
      simp [RubyCore.Interp.invoke, RubyCore.Interp.invoke.invokeDispatch,
        hlookup, hbuiltin, hdefined, hshadow, hvisible, hdefer, hrun,
        RubyCore.Interp.nativeDupBid, RubyCore.Interp.nativeCloneBid,
        RubyCore.Interp.requireBid, RubyCore.Interp.enumBid,
        RubyCore.Interp.nativeIteratorBid, RubyCore.Interp.procCallBid,
        RubyCore.Interp.arrayMapBid, RubyCore.Interp.appendKwHash,
        RubyCore.Builtins.dupBids, RubyCore.Builtins.cloneBids]

private theorem booted_bool_eq_invoke (m : RubyCore.Machine)
    (hheap : m.heap = RubyCore.Booted.heap)
    (hself : (RubyCore.Machine.currentFrame m).self = .ref RubyCore.Boot.mainId)
    (a b : Bool) :
    RubyCore.Interp.invoke m (.bool a) .explicit "==" [.bool b] none =
      .next (RubyCore.Interp.withCtl m (.value (.bool (a == b)))) := by
  cases a with
  | true =>
      obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
        booted_bool_dispatch_facts_for true "==" "Object#==" [.bool false]
          booted_bool_true_eq_ready m hheap hself
      have hdefer : RubyCore.Builtins.deferTwin? m.heap "Object#==" (.bool true) [.bool b] = none := by
        cases b <;> simp [RubyCore.Builtins.deferTwin?, RubyCore.Builtins.reprDefer?,
          RubyCore.Builtins.coerceDefer?, RubyCore.Builtins.toAryDefer?,
          RubyCore.Builtins.strCmpDefer?, RubyCore.Builtins.strCmpTwin?,
          RubyCore.Builtins.coerceTwin?]
      have hrun : RubyCore.Builtins.run "Object#==" (.bool true) [.bool b] m =
          .ok (.bool (true == b)) m := by
        rw [builtins_run_preamble "Object#==" (.bool true) [.bool b] m
          (by cases b <;> simp [unrepByte_bool])
          (by cases b <;> simp [cplxImpure_bool]) (Or.inl (by decide)) (by decide)]
        cases b <;> rfl
      cases b <;>
        simp [RubyCore.Interp.invoke, RubyCore.Interp.invoke.invokeDispatch,
          hlookup, hbuiltin, hdefined, hshadow, hvisible, hdefer, hrun,
          RubyCore.Interp.nativeDupBid, RubyCore.Interp.nativeCloneBid,
          RubyCore.Interp.requireBid, RubyCore.Interp.enumBid,
          RubyCore.Interp.nativeIteratorBid, RubyCore.Interp.procCallBid,
          RubyCore.Interp.arrayMapBid, RubyCore.Interp.appendKwHash,
          RubyCore.Builtins.dupBids, RubyCore.Builtins.cloneBids]
  | false =>
      obtain ⟨md, hlookup, hbuiltin, hdefined, hshadow, hvisible⟩ :=
        booted_bool_dispatch_facts_for false "==" "Object#==" [.bool true]
          booted_bool_false_eq_ready m hheap hself
      have hdefer : RubyCore.Builtins.deferTwin? m.heap "Object#==" (.bool false) [.bool b] = none := by
        cases b <;> simp [RubyCore.Builtins.deferTwin?, RubyCore.Builtins.reprDefer?,
          RubyCore.Builtins.coerceDefer?, RubyCore.Builtins.toAryDefer?,
          RubyCore.Builtins.strCmpDefer?, RubyCore.Builtins.strCmpTwin?,
          RubyCore.Builtins.coerceTwin?]
      have hrun : RubyCore.Builtins.run "Object#==" (.bool false) [.bool b] m =
          .ok (.bool (false == b)) m := by
        rw [builtins_run_preamble "Object#==" (.bool false) [.bool b] m
          (by cases b <;> simp [unrepByte_bool])
          (by cases b <;> simp [cplxImpure_bool]) (Or.inl (by decide)) (by decide)]
        cases b <;> rfl
      cases b <;>
        simp [RubyCore.Interp.invoke, RubyCore.Interp.invoke.invokeDispatch,
          hlookup, hbuiltin, hdefined, hshadow, hvisible, hdefer, hrun,
          RubyCore.Interp.nativeDupBid, RubyCore.Interp.nativeCloneBid,
          RubyCore.Interp.requireBid, RubyCore.Interp.enumBid,
          RubyCore.Interp.nativeIteratorBid, RubyCore.Interp.procCallBid,
          RubyCore.Interp.arrayMapBid, RubyCore.Interp.appendKwHash,
          RubyCore.Builtins.dupBids, RubyCore.Builtins.cloneBids]

/-! ## Typed Pure + Local-Var Bridge IR -/

inductive BridgeTy where
  | int
  | bool
  deriving Repr, DecidableEq

abbrev BridgeTy.denote : BridgeTy → Type
  | .int => Int
  | .bool => Bool

inductive BridgeVal where
  | int (i : Int)
  | bool (b : Bool)
  deriving Repr, DecidableEq

def BridgeVal.ty : BridgeVal → BridgeTy
  | .int _ => .int
  | .bool _ => .bool

def BridgeVal.toCore : BridgeVal → LeanRuby.CoreToRuby.Val
  | .int i => .int i
  | .bool b => .bool b

def BridgeVal.toRubyCore : BridgeVal → RubyCore.Value
  | .int i => .int i
  | .bool b => .bool b

def BridgeVal.ofDenote : (ty : BridgeTy) → ty.denote → BridgeVal
  | .int, i => .int i
  | .bool, b => .bool b

theorem bridgeVal_ofDenote_ty (ty : BridgeTy) (v : ty.denote) :
    (BridgeVal.ofDenote ty v).ty = ty := by
  cases ty <;> rfl

abbrev BridgeEnv := List (String × BridgeVal)

def BridgeEnv.toCore (env : BridgeEnv) : LeanRuby.CoreToRuby.Env :=
  env.map fun (k, v) => (k, v.toCore)

def BridgeEnv.lookup? (env : BridgeEnv) (x : String) : Option BridgeVal :=
  match env with
  | [] => none
  | (k, v) :: rest => if k == x then some v else BridgeEnv.lookup? rest x

inductive BridgeTerm : BridgeTy → Type where
  | intLit (n : Int) : BridgeTerm .int
  | boolLit (b : Bool) : BridgeTerm .bool
  | var (ty : BridgeTy) (name : String) : BridgeTerm ty
  | neg (e : BridgeTerm .int) : BridgeTerm .int
  | add (l r : BridgeTerm .int) : BridgeTerm .int
  | sub (l r : BridgeTerm .int) : BridgeTerm .int
  | mul (l r : BridgeTerm .int) : BridgeTerm .int
  | divPos (l : BridgeTerm .int) (divisorPred : Nat) : BridgeTerm .int
  | modPos (l : BridgeTerm .int) (divisorPred : Nat) : BridgeTerm .int
  | intLt (l r : BridgeTerm .int) : BridgeTerm .bool
  | intLe (l r : BridgeTerm .int) : BridgeTerm .bool
  | intGt (l r : BridgeTerm .int) : BridgeTerm .bool
  | intGe (l r : BridgeTerm .int) : BridgeTerm .bool
  | intEq (l r : BridgeTerm .int) : BridgeTerm .bool
  | boolNot (e : BridgeTerm .bool) : BridgeTerm .bool
  | boolEq (l r : BridgeTerm .bool) : BridgeTerm .bool
  | boolAnd (l r : BridgeTerm .bool) : BridgeTerm .bool
  | boolOr (l r : BridgeTerm .bool) : BridgeTerm .bool
  | ite {ty : BridgeTy} (c : BridgeTerm .bool) (t f : BridgeTerm ty) : BridgeTerm ty
  | letBind {tyR tyB : BridgeTy} (name : String) (rhs : BridgeTerm tyR) (body : BridgeTerm tyB) :
      BridgeTerm tyB

/-- Derived integer inequality via `!(l == r)` so dispatch uses verified native
`Integer#==` + `Object#!`. -/
def BridgeTerm.intNe (l r : BridgeTerm .int) : BridgeTerm .bool :=
  .boolNot (.intEq l r)

/-- Derived boolean inequality via `!(l == r)`. -/
def BridgeTerm.boolNe (l r : BridgeTerm .bool) : BridgeTerm .bool :=
  .boolNot (.boolEq l r)

namespace BridgeTerm

def freeVars : {ty : BridgeTy} → BridgeTerm ty → List (String × BridgeTy)
  | _, .intLit _ | _, .boolLit _ => []
  | ty, .var _ x => [(x, ty)]
  | _, .neg e | _, .boolNot e | _, .divPos e _ | _, .modPos e _ => e.freeVars
  | _, .add l r | _, .sub l r | _, .mul l r
  | _, .intLt l r | _, .intLe l r | _, .intGt l r | _, .intGe l r | _, .intEq l r
  | _, .boolEq l r | _, .boolAnd l r | _, .boolOr l r => l.freeVars ++ r.freeVars
  | _, .ite c t f => c.freeVars ++ t.freeVars ++ f.freeVars
  | _, .letBind x rhs body => rhs.freeVars ++ (body.freeVars.filter (·.1 != x))

def assignedVars : {ty : BridgeTy} → BridgeTerm ty → List String
  | _, .intLit _ | _, .boolLit _ | _, .var _ _ => []
  | _, .neg e | _, .boolNot e | _, .divPos e _ | _, .modPos e _ => e.assignedVars
  | _, .add l r | _, .sub l r | _, .mul l r
  | _, .intLt l r | _, .intLe l r | _, .intGt l r | _, .intGe l r | _, .intEq l r
  | _, .boolEq l r | _, .boolAnd l r | _, .boolOr l r => l.assignedVars ++ r.assignedVars
  | _, .ite c t f => c.assignedVars ++ t.assignedVars ++ f.assignedVars
  | _, .letBind x rhs body => x :: (rhs.assignedVars ++ body.assignedVars)

def noOuterClobber : {ty : BridgeTy} → BridgeTerm ty → Bool
  | _, .intLit _ | _, .boolLit _ | _, .var _ _ => true
  | _, .neg e | _, .boolNot e | _, .divPos e _ | _, .modPos e _ => e.noOuterClobber
  | _, .add l r | _, .sub l r | _, .mul l r
  | _, .intLt l r | _, .intLe l r | _, .intGt l r | _, .intGe l r | _, .intEq l r
  | _, .boolEq l r | _, .boolAnd l r | _, .boolOr l r =>
      l.noOuterClobber && r.noOuterClobber &&
      (r.freeVars.all fun (y, _) => !(l.assignedVars.contains y))
  | _, .ite c t f =>
      c.noOuterClobber && t.noOuterClobber && f.noOuterClobber &&
      (t.freeVars.all fun (y, _) => !(c.assignedVars.contains y)) &&
      (f.freeVars.all fun (y, _) => !(c.assignedVars.contains y))
  | _, @letBind tyR _ x rhs body =>
      rhs.noOuterClobber && body.noOuterClobber &&
      (body.freeVars.all fun (y, tyY) =>
        if y == x then tyY == tyR else !(rhs.assignedVars.contains y))

def envMatches : List (String × BridgeTy) → BridgeEnv → Bool
  | [], _ => true
  | (x, ty) :: rest, env =>
      (match env.lookup? x with | some v => v.ty == ty | none => false) && envMatches rest env

def wf (env : BridgeEnv) {ty : BridgeTy} (t : BridgeTerm ty) : Bool :=
  t.noOuterClobber && envMatches t.freeVars env

def eval (env : BridgeEnv) : {ty : BridgeTy} → BridgeTerm ty → ty.denote
  | _, .intLit n => n
  | _, .boolLit b => b
  | .int, .var _ x =>
      match env.lookup? x with | some (.int n) => n | _ => 0
  | .bool, .var _ x =>
      match env.lookup? x with | some (.bool b) => b | _ => false
  | _, .neg e => -(e.eval env)
  | _, .add l r => l.eval env + r.eval env
  | _, .sub l r => l.eval env - r.eval env
  | _, .mul l r => l.eval env * r.eval env
  | _, .divPos l d => Int.ediv (l.eval env) (Int.ofNat d + 1)
  | _, .modPos l d => Int.emod (l.eval env) (Int.ofNat d + 1)
  | _, .intLt l r => decide (l.eval env < r.eval env)
  | _, .intLe l r => decide (l.eval env ≤ r.eval env)
  | _, .intGt l r => decide (r.eval env < l.eval env)
  | _, .intGe l r => decide (r.eval env ≤ l.eval env)
  | _, .intEq l r => decide (l.eval env = r.eval env)
  | _, .boolNot e => !(e.eval env)
  | _, .boolEq l r => (l.eval env == r.eval env)
  | _, .boolAnd l r => l.eval env && r.eval env
  | _, .boolOr l r => l.eval env || r.eval env
  | _, .ite c t f => if c.eval env then t.eval env else f.eval env
  | _, .letBind x rhs body =>
      let rv := BridgeVal.ofDenote _ (rhs.eval env)
      body.eval ((x, rv) :: env)

def evalVal (env : BridgeEnv) {ty : BridgeTy} (t : BridgeTerm ty) : BridgeVal :=
  BridgeVal.ofDenote ty (t.eval env)

def toStatic : {ty : BridgeTy} → BridgeTerm ty → LeanRuby.CoreToRuby.Expr
  | _, .intLit n => .lit (.int n)
  | _, .boolLit b => .lit (.bool b)
  | _, .var _ x => .var x
  | _, .neg e => .prim .intNeg [e.toStatic]
  | _, .add l r => .prim .intAdd [l.toStatic, r.toStatic]
  | _, .sub l r => .prim .intSub [l.toStatic, r.toStatic]
  | _, .mul l r => .prim .intMul [l.toStatic, r.toStatic]
  | _, .divPos l d => .prim .intEdiv [l.toStatic, .lit (.int (Int.ofNat d + 1))]
  | _, .modPos l d => .prim .intEmod [l.toStatic, .lit (.int (Int.ofNat d + 1))]
  | _, .intLt l r => .prim .intLt [l.toStatic, r.toStatic]
  | _, .intLe l r => .prim .intLe [l.toStatic, r.toStatic]
  | _, .intGt l r => .prim .intLt [r.toStatic, l.toStatic]
  | _, .intGe l r => .prim .intLe [r.toStatic, l.toStatic]
  | _, .intEq l r => .prim .intEq [l.toStatic, r.toStatic]
  | _, .boolNot e => .prim .boolNot [e.toStatic]
  | _, .boolEq l r => .prim .boolEq [l.toStatic, r.toStatic]
  | _, .boolAnd l r => .prim .boolAnd [l.toStatic, r.toStatic]
  | _, .boolOr l r => .prim .boolOr [l.toStatic, r.toStatic]
  | _, .ite c t f =>
      .cases c.toStatic
        [{ ctorName := "Bool.true", binders := [], body := t.toStatic },
         { ctorName := "Bool.false", binders := [], body := f.toStatic }] none
  | _, .letBind x rhs body => .letE x rhs.toStatic body.toStatic

def toRubyCore : {ty : BridgeTy} → BridgeTerm ty → RubyCore.Expr
  | _, .intLit n => .int n
  | _, .boolLit true => .tru
  | _, .boolLit false => .fls
  | _, .var _ x => .var .lvar x
  | _, .neg e => .send (some e.toRubyCore) "-@" [] none
  | _, .add l r => .send (some l.toRubyCore) "+" [r.toRubyCore] none
  | _, .sub l r => .send (some l.toRubyCore) "-" [r.toRubyCore] none
  | _, .mul l r => .send (some l.toRubyCore) "*" [r.toRubyCore] none
  | _, .divPos l d => .send (some l.toRubyCore) "/" [.int (Int.ofNat d + 1)] none
  | _, .modPos l d => .send (some l.toRubyCore) "%" [.int (Int.ofNat d + 1)] none
  | _, .intLt l r => .send (some l.toRubyCore) "<" [r.toRubyCore] none
  | _, .intLe l r => .send (some l.toRubyCore) "<=" [r.toRubyCore] none
  | _, .intGt l r => .send (some l.toRubyCore) ">" [r.toRubyCore] none
  | _, .intGe l r => .send (some l.toRubyCore) ">=" [r.toRubyCore] none
  | _, .intEq l r => .send (some l.toRubyCore) "==" [r.toRubyCore] none
  | _, .boolNot e => .send (some e.toRubyCore) "!" [] none
  | _, .boolEq l r => .send (some l.toRubyCore) "==" [r.toRubyCore] none
  | _, .boolAnd l r => .if' l.toRubyCore r.toRubyCore (some .fls)
  | _, .boolOr l r => .if' l.toRubyCore .tru (some r.toRubyCore)
  | _, .ite c t f => .if' c.toRubyCore t.toRubyCore (some f.toRubyCore)
  | _, .letBind x rhs body => .seq [.vasgn .lvar x rhs.toRubyCore, body.toRubyCore]

def coreHeight : {ty : BridgeTy} → BridgeTerm ty → Nat
  | _, .intLit _ | _, .boolLit _ | _, .var _ _ => 1
  | _, .neg e | _, .boolNot e | _, .divPos e _ | _, .modPos e _ => e.coreHeight + 1
  | _, .add l r | _, .sub l r | _, .mul l r
  | _, .intLt l r | _, .intLe l r | _, .intGt l r | _, .intGe l r | _, .intEq l r
  | _, .boolEq l r | _, .boolAnd l r | _, .boolOr l r => max l.coreHeight r.coreHeight + 1
  | _, .ite c t f => max c.coreHeight (max t.coreHeight f.coreHeight) + 1
  | _, .letBind _ rhs body => max rhs.coreHeight body.coreHeight + 1

theorem coreHeight_pos {ty : BridgeTy} (t : BridgeTerm ty) : 1 ≤ t.coreHeight := by
  cases t <;> simp [coreHeight] <;> omega

def exactSteps (env : BridgeEnv) : {ty : BridgeTy} → BridgeTerm ty → Nat
  | _, .intLit _ | _, .boolLit _ | _, .var _ _ => 1
  | _, .neg e | _, .boolNot e => e.exactSteps env + 2
  | _, .divPos e _ | _, .modPos e _ => e.exactSteps env + 4
  | _, .add l r | _, .sub l r | _, .mul l r
  | _, .intLt l r | _, .intLe l r | _, .intGt l r | _, .intGe l r | _, .intEq l r
  | _, .boolEq l r => l.exactSteps env + r.exactSteps env + 3
  | _, .boolAnd l r =>
      l.exactSteps env + 2 + (if l.eval env then r.exactSteps env else 1)
  | _, .boolOr l r =>
      l.exactSteps env + 2 + (if l.eval env then 1 else r.exactSteps env)
  | _, .ite c t f =>
      c.exactSteps env + 2 + (if c.eval env then t.exactSteps env else f.exactSteps env)
  | _, .letBind x rhs body =>
      rhs.exactSteps env + body.exactSteps ((x, BridgeVal.ofDenote _ (rhs.eval env)) :: env) + 5

def maxSteps : {ty : BridgeTy} → BridgeTerm ty → Nat
  | _, .intLit _ | _, .boolLit _ | _, .var _ _ => 1
  | _, .neg e | _, .boolNot e => e.maxSteps + 2
  | _, .divPos e _ | _, .modPos e _ => e.maxSteps + 4
  | _, .add l r | _, .sub l r | _, .mul l r
  | _, .intLt l r | _, .intLe l r | _, .intGt l r | _, .intGe l r | _, .intEq l r
  | _, .boolEq l r => l.maxSteps + r.maxSteps + 3
  | _, .boolAnd l r | _, .boolOr l r => l.maxSteps + r.maxSteps + 3
  | _, .ite c t f => c.maxSteps + max t.maxSteps f.maxSteps + 2
  | _, .letBind _ rhs body => rhs.maxSteps + body.maxSteps + 5

theorem exactSteps_le_maxSteps (env : BridgeEnv) {ty : BridgeTy} (t : BridgeTerm ty) :
    t.exactSteps env ≤ t.maxSteps := by
  induction t generalizing env with
  | intLit _ | boolLit _ | var _ _ => simp [exactSteps, maxSteps]
  | neg e ih | boolNot e ih | divPos e _ ih | modPos e _ ih =>
      simp only [exactSteps, maxSteps]; have := ih env; omega
  | add l r ihl ihr | sub l r ihl ihr | mul l r ihl ihr
  | intLt l r ihl ihr | intLe l r ihl ihr | intGt l r ihl ihr
  | intGe l r ihl ihr | intEq l r ihl ihr | boolEq l r ihl ihr =>
      simp only [exactSteps, maxSteps]; have := ihl env; have := ihr env; omega
  | boolAnd l r ihl ihr =>
      simp only [exactSteps, maxSteps]
      have hl := ihl env; have hr := ihr env
      cases l.eval env <;> simp <;>
        first | omega | (have : 1 ≤ r.maxSteps := by cases r <;> simp [maxSteps] <;> omega; omega)
  | boolOr l r ihl ihr =>
      simp only [exactSteps, maxSteps]
      have hl := ihl env; have hr := ihr env
      cases l.eval env <;> simp <;>
        first | omega | (have : 1 ≤ r.maxSteps := by cases r <;> simp [maxSteps] <;> omega; omega)
  | ite c t f ihc iht ihf =>
      simp only [exactSteps, maxSteps]
      have hc := ihc env; have ht := iht env; have hf := ihf env
      cases c.eval env <;> simp <;> omega
  | letBind x rhs body ihr ihb =>
      simp only [exactSteps, maxSteps]
      have h1 := ihr env
      have h2 := ihb ((x, BridgeVal.ofDenote _ (rhs.eval env)) :: env)
      omega

theorem toRubyCore_ne_self {ty : BridgeTy} (t : BridgeTerm ty) :
    t.toRubyCore ≠ RubyCore.Expr.self' := by
  cases t with
  | boolLit b => cases b <;> simp [toRubyCore]
  | _ => simp [toRubyCore]

theorem startArgs_single {ty : BridgeTy} (m : RubyCore.Machine)
    (recv : RubyCore.Value) (site : RubyCore.SendSite) (name : String)
    (t : BridgeTerm ty) (pblk : RubyCore.PendingBlk) :
    RubyCore.Interp.startArgs m recv site name [] [t.toRubyCore] pblk =
      .next (RubyCore.Interp.withKont m (.eval t.toRubyCore)
        (.argsK recv site name [] [] pblk)) := by
  cases t with
  | boolLit b => cases b <;> rfl
  | _ => rfl

end BridgeTerm

/-! ## Environment agreement & Core / RubyAST soundness -/

private theorem envMatches_append (xs ys : List (String × BridgeTy)) (env : BridgeEnv) :
    BridgeTerm.envMatches (xs ++ ys) env =
      (BridgeTerm.envMatches xs env && BridgeTerm.envMatches ys env) := by
  induction xs with
  | nil => simp [BridgeTerm.envMatches]
  | cons hd tl ih =>
      rcases hd with ⟨x, ty⟩
      simp [BridgeTerm.envMatches, ih, Bool.and_assoc]

private theorem envMatches_filter_cons (xs : List (String × BridgeTy))
    (x : String) (tyR : BridgeTy) (rv : BridgeVal) (env : BridgeEnv)
    (hrv : rv.ty = tyR)
    (htypes : xs.all (fun (y, tyY) => if y == x then tyY == tyR else true) = true) :
    BridgeTerm.envMatches (xs.filter (·.1 != x)) env = true →
    BridgeTerm.envMatches xs ((x, rv) :: env) = true := by
  intro h
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨y, ty⟩
      simp only [List.all_cons, Bool.and_eq_true] at htypes
      rcases htypes with ⟨ht_hd, ht_tl⟩
      by_cases hyx : y = x
      · subst hyx
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h ht_hd ⊢
        simp only [BridgeTerm.envMatches, BridgeEnv.lookup?, beq_self_eq_true, ↓reduceIte,
          Bool.and_eq_true]
        exact ⟨by simp [hrv, ht_hd], ih ht_tl h⟩
      · have hyxB : (y != x) = true := bne_iff_ne.mpr hyx
        have hxyB : (x == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm hyx)
        simp only [List.filter_cons, hyxB, ↓reduceIte, BridgeTerm.envMatches, Bool.and_eq_true] at h
        simp only [BridgeTerm.envMatches, BridgeEnv.lookup?, hxyB, Bool.and_eq_true]
        exact ⟨h.1, ih ht_tl h.2⟩

private theorem lookupEnv_toCore_of_lookup? (env : BridgeEnv) (x : String) (v : BridgeVal)
    (h : env.lookup? x = some v) :
    lookupEnv env.toCore x = .ok v.toCore := by
  induction env with
  | nil => simp [BridgeEnv.lookup?] at h
  | cons hd tl ih =>
      rcases hd with ⟨k, kv⟩
      simp only [BridgeEnv.lookup?] at h
      by_cases hkx : k = x
      · subst hkx
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp [BridgeEnv.toCore, lookupEnv]
      · have hkxB : (k == x) = false := beq_eq_false_iff_ne.mpr hkx
        simp only [hkxB, Bool.false_eq_true, ↓reduceIte] at h
        simp only [BridgeEnv.toCore, List.map_cons, lookupEnv, hkxB, Bool.false_eq_true, ↓reduceIte]
        exact ih h

theorem bridgeTerm_evalCore_sound (env : BridgeEnv) {ty : BridgeTy} (t : BridgeTerm ty)
    (fuel : Nat) (hwf : t.wf env = true) (hfuel : t.coreHeight ≤ fuel) :
    evalCore {} fuel env.toCore t.toStatic = .ok (t.evalVal env).toCore := by
  induction t generalizing env fuel with
  | intLit n =>
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp [BridgeTerm.coreHeight] at hfuel; omega⟩
      simp [BridgeTerm.toStatic, BridgeTerm.evalVal, BridgeTerm.eval, BridgeVal.ofDenote,
        BridgeVal.toCore, evalCore, coreSemantics, Semantics.eval, evalLit]
  | boolLit b =>
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp [BridgeTerm.coreHeight] at hfuel; omega⟩
      simp [BridgeTerm.toStatic, BridgeTerm.evalVal, BridgeTerm.eval, BridgeVal.ofDenote,
        BridgeVal.toCore, evalCore, coreSemantics, Semantics.eval, evalLit]
  | var ty x =>
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp [BridgeTerm.coreHeight] at hfuel; omega⟩
      simp only [BridgeTerm.wf, BridgeTerm.freeVars, BridgeTerm.envMatches, Bool.and_true,
        Bool.and_eq_true] at hwf
      rcases hwf with ⟨_, hmatch⟩
      cases hlu : env.lookup? x with
      | none => simp [hlu] at hmatch
      | some v =>
          simp only [hlu, beq_iff_eq] at hmatch
          have hcore := lookupEnv_toCore_of_lookup? env x v hlu
          cases ty <;> cases v
          · simp [BridgeTerm.toStatic, BridgeTerm.evalVal, BridgeTerm.eval, hlu,
              BridgeVal.ofDenote, BridgeVal.toCore, evalCore, coreSemantics,
              Semantics.eval, hcore]
          · simp [BridgeVal.ty] at hmatch
          · simp [BridgeVal.ty] at hmatch
          · simp [BridgeTerm.toStatic, BridgeTerm.evalVal, BridgeTerm.eval, hlu,
              BridgeVal.ofDenote, BridgeVal.toCore, evalCore, coreSemantics,
              Semantics.eval, hcore]
  | neg e ih =>
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp [BridgeTerm.coreHeight] at hfuel; omega⟩
      simp only [BridgeTerm.wf, BridgeTerm.noOuterClobber, BridgeTerm.freeVars] at hwf
      simp only [BridgeTerm.coreHeight] at hfuel
      have ihe := ih env k hwf (by omega)
      simp only [BridgeTerm.evalVal, BridgeTerm.eval, BridgeVal.ofDenote, BridgeVal.toCore,
        evalCore, coreSemantics] at ihe ⊢
      simp [BridgeTerm.toStatic, Semantics.eval, Semantics.evalList, ihe,
        evalPrim, bind, Except.bind]
  | boolNot e ih =>
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp [BridgeTerm.coreHeight] at hfuel; omega⟩
      simp only [BridgeTerm.wf, BridgeTerm.noOuterClobber, BridgeTerm.freeVars] at hwf
      simp only [BridgeTerm.coreHeight] at hfuel
      have ihe := ih env k hwf (by omega)
      simp only [BridgeTerm.evalVal, BridgeTerm.eval, BridgeVal.ofDenote, BridgeVal.toCore,
        evalCore, coreSemantics] at ihe ⊢
      simp [BridgeTerm.toStatic, Semantics.eval, Semantics.evalList, ihe,
        evalPrim, bind, Except.bind]
  | divPos e d ih =>
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp [BridgeTerm.coreHeight] at hfuel; omega⟩
      simp only [BridgeTerm.wf, BridgeTerm.noOuterClobber, BridgeTerm.freeVars] at hwf
      simp only [BridgeTerm.coreHeight] at hfuel
      have hpos := BridgeTerm.coreHeight_pos e
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have ihe := ih env (k' + 1) hwf (by omega)
      simp only [BridgeTerm.evalVal, BridgeTerm.eval, BridgeVal.ofDenote, BridgeVal.toCore,
        evalCore, coreSemantics] at ihe ⊢
      simp [BridgeTerm.toStatic, Semantics.eval, Semantics.evalList, ihe,
        evalPrim, evalLit, bind, Except.bind]
  | modPos e d ih =>
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp [BridgeTerm.coreHeight] at hfuel; omega⟩
      simp only [BridgeTerm.wf, BridgeTerm.noOuterClobber, BridgeTerm.freeVars] at hwf
      simp only [BridgeTerm.coreHeight] at hfuel
      have hpos := BridgeTerm.coreHeight_pos e
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have ihe := ih env (k' + 1) hwf (by omega)
      simp only [BridgeTerm.evalVal, BridgeTerm.eval, BridgeVal.ofDenote, BridgeVal.toCore,
        evalCore, coreSemantics] at ihe ⊢
      simp [BridgeTerm.toStatic, Semantics.eval, Semantics.evalList, ihe,
        evalPrim, evalLit, bind, Except.bind]
  | add l r ihl ihr | sub l r ihl ihr | mul l r ihl ihr
  | intLt l r ihl ihr | intLe l r ihl ihr | intEq l r ihl ihr
  | boolEq l r ihl ihr | boolAnd l r ihl ihr | boolOr l r ihl ihr =>
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp [BridgeTerm.coreHeight] at hfuel; omega⟩
      simp only [BridgeTerm.wf, BridgeTerm.noOuterClobber, BridgeTerm.freeVars,
        envMatches_append, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨⟨hcl, hcr⟩, _⟩, ⟨hml, hmr⟩⟩
      simp only [BridgeTerm.coreHeight] at hfuel
      have hl := ihl env k (by simp [BridgeTerm.wf, hcl, hml]) (by omega)
      have hr := ihr env k (by simp [BridgeTerm.wf, hcr, hmr]) (by omega)
      simp only [BridgeTerm.evalVal, BridgeTerm.eval, BridgeVal.ofDenote, BridgeVal.toCore,
        evalCore, coreSemantics] at hl hr ⊢
      simp [BridgeTerm.toStatic, Semantics.eval, Semantics.evalList, hl, hr,
        evalPrim, bind, Except.bind]
  | intGt l r ihl ihr | intGe l r ihl ihr =>
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp [BridgeTerm.coreHeight] at hfuel; omega⟩
      simp only [BridgeTerm.wf, BridgeTerm.noOuterClobber, BridgeTerm.freeVars,
        envMatches_append, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨⟨hcl, hcr⟩, _⟩, ⟨hml, hmr⟩⟩
      simp only [BridgeTerm.coreHeight] at hfuel
      have hl := ihl env k (by simp [BridgeTerm.wf, hcl, hml]) (by omega)
      have hr := ihr env k (by simp [BridgeTerm.wf, hcr, hmr]) (by omega)
      simp only [BridgeTerm.evalVal, BridgeTerm.eval, BridgeVal.ofDenote, BridgeVal.toCore,
        evalCore, coreSemantics] at hl hr ⊢
      simp [BridgeTerm.toStatic, Semantics.eval, Semantics.evalList, hl, hr,
        evalPrim, bind, Except.bind]
  | ite c t f ihc iht ihf =>
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp [BridgeTerm.coreHeight] at hfuel; omega⟩
      simp only [BridgeTerm.wf, BridgeTerm.noOuterClobber, BridgeTerm.freeVars,
        envMatches_append, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨⟨⟨⟨hcc, hct⟩, hcf⟩, _⟩, _⟩, ⟨⟨hmc, hmt⟩, hmf⟩⟩
      simp only [BridgeTerm.coreHeight] at hfuel
      have hc := ihc env k (by simp [BridgeTerm.wf, hcc, hmc]) (by omega)
      have ht := iht env k (by simp [BridgeTerm.wf, hct, hmt]) (by omega)
      have hf := ihf env k (by simp [BridgeTerm.wf, hcf, hmf]) (by omega)
      simp only [BridgeTerm.evalVal, BridgeTerm.eval, BridgeVal.ofDenote, BridgeVal.toCore,
        evalCore, coreSemantics] at hc ht hf ⊢
      cases hcv : c.eval env with
      | true =>
          simp only [hcv] at hc
          simp [BridgeTerm.toStatic, Semantics.eval, Semantics.evalCases,
            ValueView.ctorFields?, Val.view, bindMany,
            bind, Except.bind, hc, ht]
      | false =>
          simp only [hcv] at hc
          simp [BridgeTerm.toStatic, Semantics.eval, Semantics.evalCases,
            ValueView.ctorFields?, Val.view, bindMany,
            bind, Except.bind, hc, hf]
  | @letBind tyR tyB x rhs body ihr ihb =>
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp [BridgeTerm.coreHeight] at hfuel; omega⟩
      simp only [BridgeTerm.wf, BridgeTerm.noOuterClobber, BridgeTerm.freeVars,
        envMatches_append, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨⟨hcr, hcb⟩, htypes⟩, ⟨hmr, hmb⟩⟩
      simp only [BridgeTerm.coreHeight] at hfuel
      have hr := ihr env k (by simp [BridgeTerm.wf, hcr, hmr]) (by omega)
      let rv := BridgeVal.ofDenote tyR (rhs.eval env)
      have htypes' : body.freeVars.all (fun (y, tyY) => if y == x then tyY == tyR else true) = true := by
        rw [List.all_eq_true] at htypes ⊢
        intro ⟨y, tyY⟩ hy
        have h := htypes (y, tyY) hy
        by_cases hyx : (y == x) = true <;> simp [hyx] at h ⊢
        exact h
      have hmb' := envMatches_filter_cons body.freeVars x tyR rv env
        (bridgeVal_ofDenote_ty tyR _) htypes' hmb
      have hb := ihb ((x, rv) :: env) k (by simp [BridgeTerm.wf, hcb, hmb']) (by omega)
      simp only [BridgeTerm.evalVal, BridgeTerm.eval, BridgeVal.ofDenote,
        evalCore, coreSemantics, rv] at hr hb ⊢
      simp only [BridgeTerm.toStatic, Semantics.eval, bind, Except.bind]
      rw [hr]
      simpa [BridgeEnv.toCore] using hb

theorem bridgeTerm_evalRuby_sound (env : BridgeEnv) {ty : BridgeTy} (t : BridgeTerm ty)
    (fuel : Nat) (hwf : t.wf env = true) (hfuel : t.coreHeight ≤ fuel) :
    evalRuby {} fuel (compileEnv env.toCore) (compileExpr t.toStatic) =
      .ok (compileVal (t.evalVal env).toCore) := by
  have hCore := bridgeTerm_evalCore_sound env t fuel hwf hfuel
  have hRuby := compileExpr_sound {} fuel env.toCore t.toStatic (t.evalVal env).toCore hCore
  simpa [compileProg, Program.map] using hRuby

/-! ## Universal CESK simulation on `RubyCore.Booted.heap` -/

def EnvAgreeOn (xs : List (String × BridgeTy)) (env : BridgeEnv) (m : RubyCore.Machine) : Prop :=
  ∀ x ty, (x, ty) ∈ xs →
    ∃ bv : BridgeVal, env.lookup? x = some bv ∧ bv.ty = ty ∧
      m.getLocal x = bv.toRubyCore

private theorem envAgreeOn_append_left {xs ys : List (String × BridgeTy)}
    {env : BridgeEnv} {m : RubyCore.Machine} (h : EnvAgreeOn (xs ++ ys) env m) :
    EnvAgreeOn xs env m :=
  fun x ty hx => h x ty (List.mem_append_left ys hx)

private theorem envAgreeOn_append_right {xs ys : List (String × BridgeTy)}
    {env : BridgeEnv} {m : RubyCore.Machine} (h : EnvAgreeOn (xs ++ ys) env m) :
    EnvAgreeOn ys env m :=
  fun x ty hx => h x ty (List.mem_append_right xs hx)

private theorem envAgreeOn_of_preserved {xs : List (String × BridgeTy)}
    {env : BridgeEnv} {m m' : RubyCore.Machine}
    (hagree : EnvAgreeOn xs env m)
    (hpres : ∀ y tyY, (y, tyY) ∈ xs → m'.getLocal y = m.getLocal y) :
    EnvAgreeOn xs env m' := by
  intro y tyY hy
  obtain ⟨bv, hlu, hty, hget⟩ := hagree y tyY hy
  exact ⟨bv, hlu, hty, (hpres y tyY hy).trans hget⟩

private theorem envAgreeOn_setLocal_cons {xs : List (String × BridgeTy)}
    {x : String} {tyR : BridgeTy} {rv : BridgeVal} {env : BridgeEnv}
    {m1 : RubyCore.Machine} (hwf1 : MachineWF m1) (hrv : rv.ty = tyR)
    (hagree : EnvAgreeOn (xs.filter (·.1 != x)) env m1)
    (htypes : xs.all (fun (y, tyY) => if y == x then tyY == tyR else true) = true) :
    EnvAgreeOn xs ((x, rv) :: env) (m1.setLocal x rv.toRubyCore) := by
  intro y tyY hy
  have hy_all := (List.all_eq_true.mp htypes) (y, tyY) hy
  by_cases hyx : y = x
  · subst hyx
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hy_all
    refine ⟨rv, ?_, hy_all ▸ hrv, ?_⟩
    · simp [BridgeEnv.lookup?]
    · rw [getLocal_setLocal hwf1]; simp
  · have hxyB : (x == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm hyx)
    have hyxB : (y != x) = true := bne_iff_ne.mpr hyx
    have hyxEqB : (y == x) = false := beq_eq_false_iff_ne.mpr hyx
    have hmem : (y, tyY) ∈ xs.filter (·.1 != x) := List.mem_filter.mpr ⟨hy, hyxB⟩
    obtain ⟨bv, hlu, hty, hget⟩ := hagree y tyY hmem
    refine ⟨bv, ?_, hty, ?_⟩
    · simp [BridgeEnv.lookup?, hxyB, hlu]
    · rw [getLocal_setLocal hwf1, hyxEqB]; exact hget

theorem envAgreeOn_of_closed_empty {xs : List (String × BridgeTy)}
    (h : xs = []) (env : BridgeEnv) (m : RubyCore.Machine) :
    EnvAgreeOn xs env m := by
  subst h; intro _ _ hm; cases hm

private theorem fdiv_pos_eq_ediv (x : Int) (d : Nat) :
    Int.fdiv x (Int.ofNat d + 1) = Int.ediv x (Int.ofNat d + 1) := by
  have hpos : (Int.ofNat d + 1 : Int) = Int.ofNat (d + 1) := by
    rw [Int.ofNat_eq_natCast, ← Int.natCast_succ]
    rfl
  rw [hpos]
  cases x with
  | ofNat n =>
      cases n with
      | zero => simp [Int.fdiv, Int.ediv]
      | succ n => simp only [Int.fdiv, Int.ediv]
  | negSucc n =>
      simp only [Int.fdiv, Int.ediv]

private theorem fmod_pos_eq_emod (x : Int) (d : Nat) :
    Int.fmod x (Int.ofNat d + 1) = Int.emod x (Int.ofNat d + 1) := by
  have hpos : (Int.ofNat d + 1 : Int) = Int.ofNat (d + 1) := by
    rw [Int.ofNat_eq_natCast, ← Int.natCast_succ]
    rfl
  rw [hpos]
  have hnat : (Int.ofNat (d + 1)).natAbs = d + 1 := rfl
  cases x with
  | ofNat n =>
      cases n with
      | zero => simp [Int.fmod, Int.emod]
      | succ n => simp only [Int.fmod, Int.emod, hnat]
  | negSucc n =>
      simp only [Int.fmod, Int.emod, hnat]

private theorem cesk_unary_send_step
    (op : String) (e : BridgeTerm tyE) (env : BridgeEnv)
    (eVal : RubyCore.Value) (outVal : RubyCore.Value)
    (ihe : ∀ (m : RubyCore.Machine) (tail : List RubyCore.Kont),
      MachineWF m → EnvAgreeOn e.freeVars env m →
      ∃ m', RubyCore.Interp.run (e.exactSteps env)
          { m with ctl := .eval e.toRubyCore, kont := tail } =
        .outOfFuel { m' with ctl := .value eVal, kont := tail } ∧
        MachineWF m' ∧ (∀ k, k ∉ e.assignedVars → m'.getLocal k = m.getLocal k))
    (hdispatch : ∀ m', MachineWF m' →
      RubyCore.Interp.invoke m' eVal .explicit op [] none =
        .next (RubyCore.Interp.withCtl m' (.value outVal)))
    (m : RubyCore.Machine) (tail : List RubyCore.Kont)
    (hwf : MachineWF m) (hagree : EnvAgreeOn e.freeVars env m) :
    ∃ m', RubyCore.Interp.run (e.exactSteps env + 2)
        { m with ctl := .eval (.send (some e.toRubyCore) op [] none), kont := tail } =
      .outOfFuel { m' with ctl := .value outVal, kont := tail } ∧
      MachineWF m' ∧ (∀ k, k ∉ e.assignedVars → m'.getLocal k = m.getLocal k) := by
  let rk : RubyCore.Kont := .recvK op [] .none .explicit
  let start := { m with ctl := .eval (.send (some e.toRubyCore) op [] none), kont := tail }
  let afterSend := RubyCore.Interp.withKont start (.eval e.toRubyCore) rk
  have hsend : RubyCore.Interp.stepFn start = .next afterSend := by
    simp [start, afterSend, rk, BridgeTerm.toRubyCore_ne_self e,
      RubyCore.Interp.stepFn, RubyCore.Interp.evalExpr, RubyCore.Interp.withKont]
  obtain ⟨m1, hchild, hwf1, hpres1⟩ := ihe m (rk :: tail) hwf hagree
  have hchild' : RubyCore.Interp.run (e.exactSteps env) afterSend =
      .outOfFuel { m1 with ctl := .value eVal, kont := rk :: tail } := by
    simpa [afterSend, start, RubyCore.Interp.withKont] using hchild
  have hmore := run_outOfFuel_append (extra := 1) hchild'
  let mid := { m1 with ctl := .value eVal, kont := rk :: tail }
  let afterOp := RubyCore.Interp.withCtl { m1 with kont := tail } (.value outVal)
  have hop : RubyCore.Interp.stepFn mid = .next afterOp := by
    simp only [mid, rk, RubyCore.Interp.stepFn, RubyCore.Interp.applyKont,
      RubyCore.Interp.startArgs, RubyCore.Interp.finishSend]
    exact hdispatch { m1 with ctl := .value eVal, kont := tail } (machineWF_withFields hwf1 _ _)
  refine ⟨m1, ?_, hwf1, hpres1⟩
  calc
    RubyCore.Interp.run (e.exactSteps env + 2) start =
        RubyCore.Interp.run (e.exactSteps env + 1) afterSend := by
      rw [show e.exactSteps env + 2 = (e.exactSteps env + 1) + 1 by omega]
      exact run_next hsend
    _ = RubyCore.Interp.run 1 mid := hmore
    _ = .outOfFuel { m1 with ctl := .value outVal, kont := tail } := by
      rw [run_next hop]
      simp [RubyCore.Interp.run, afterOp, RubyCore.Interp.withCtl]

private theorem cesk_binary_send_step
    (op : String) (l : BridgeTerm tyL) (r : BridgeTerm tyR) (env : BridgeEnv)
    (lVal rVal outVal : RubyCore.Value)
    (hnoClob : (r.freeVars.all fun (y, _) => !(l.assignedVars.contains y)) = true)
    (ihl : ∀ (m : RubyCore.Machine) (tail : List RubyCore.Kont),
      MachineWF m → EnvAgreeOn l.freeVars env m →
      ∃ m', RubyCore.Interp.run (l.exactSteps env)
          { m with ctl := .eval l.toRubyCore, kont := tail } =
        .outOfFuel { m' with ctl := .value lVal, kont := tail } ∧
        MachineWF m' ∧ (∀ k, k ∉ l.assignedVars → m'.getLocal k = m.getLocal k))
    (ihr : ∀ (m : RubyCore.Machine) (tail : List RubyCore.Kont),
      MachineWF m → EnvAgreeOn r.freeVars env m →
      ∃ m', RubyCore.Interp.run (r.exactSteps env)
          { m with ctl := .eval r.toRubyCore, kont := tail } =
        .outOfFuel { m' with ctl := .value rVal, kont := tail } ∧
        MachineWF m' ∧ (∀ k, k ∉ r.assignedVars → m'.getLocal k = m.getLocal k))
    (hdispatch : ∀ m', MachineWF m' →
      RubyCore.Interp.invoke m' lVal .explicit op [rVal] none =
        .next (RubyCore.Interp.withCtl m' (.value outVal)))
    (m : RubyCore.Machine) (tail : List RubyCore.Kont)
    (hwf : MachineWF m) (hagree : EnvAgreeOn (l.freeVars ++ r.freeVars) env m) :
    ∃ m', RubyCore.Interp.run (l.exactSteps env + r.exactSteps env + 3)
        { m with ctl := .eval (.send (some l.toRubyCore) op [r.toRubyCore] none), kont := tail } =
      .outOfFuel { m' with ctl := .value outVal, kont := tail } ∧
      MachineWF m' ∧
      (∀ k, k ∉ (l.assignedVars ++ r.assignedVars) → m'.getLocal k = m.getLocal k) := by
  let rk : RubyCore.Kont := .recvK op [r.toRubyCore] .none .explicit
  let ak : RubyCore.Kont := .argsK lVal .explicit op [] [] .none
  let start := { m with ctl := .eval (.send (some l.toRubyCore) op [r.toRubyCore] none), kont := tail }
  let afterSend := RubyCore.Interp.withKont start (.eval l.toRubyCore) rk
  have hsend : RubyCore.Interp.stepFn start = .next afterSend := by
    simp [start, afterSend, rk, BridgeTerm.toRubyCore_ne_self l,
      RubyCore.Interp.stepFn, RubyCore.Interp.evalExpr, RubyCore.Interp.withKont]
  obtain ⟨m1, hleft, hwf1, hpres1⟩ := ihl m (rk :: tail) hwf (envAgreeOn_append_left hagree)
  have hleft' : RubyCore.Interp.run (l.exactSteps env) afterSend =
      .outOfFuel { m1 with ctl := .value lVal, kont := rk :: tail } := by
    simpa [afterSend, start, RubyCore.Interp.withKont] using hleft
  have hmoreL := run_outOfFuel_append (extra := r.exactSteps env + 2) hleft'
  let mid1 := { m1 with ctl := .value lVal, kont := rk :: tail }
  let afterArgStart := { m1 with ctl := .eval r.toRubyCore, kont := ak :: tail }
  have hargStart : RubyCore.Interp.stepFn mid1 = .next afterArgStart := by
    simp only [mid1, rk, RubyCore.Interp.stepFn, RubyCore.Interp.applyKont]
    simpa [afterArgStart, ak, RubyCore.Interp.withKont] using
      BridgeTerm.startArgs_single { m1 with ctl := .value lVal, kont := tail } lVal .explicit op r .none
  have hagreeR : EnvAgreeOn r.freeVars env m1 := by
    apply envAgreeOn_of_preserved (envAgreeOn_append_right hagree)
    intro y tyY hy
    have hnot : y ∉ l.assignedVars := by
      have hall := List.all_eq_true.mp hnoClob (y, tyY) hy
      simpa using hall
    exact hpres1 y hnot
  obtain ⟨m2, hright, hwf2, hpres2⟩ := ihr m1 (ak :: tail) hwf1 hagreeR
  have hright' : RubyCore.Interp.run (r.exactSteps env) afterArgStart =
      .outOfFuel { m2 with ctl := .value rVal, kont := ak :: tail } := hright
  have hmoreR := run_outOfFuel_append (extra := 1) hright'
  let mid2 := { m2 with ctl := .value rVal, kont := ak :: tail }
  let afterInvoke := RubyCore.Interp.withCtl { m2 with kont := tail } (.value outVal)
  have hinv : RubyCore.Interp.stepFn mid2 = .next afterInvoke := by
    simp only [mid2, ak, RubyCore.Interp.stepFn, RubyCore.Interp.applyKont,
      RubyCore.Interp.startArgs, RubyCore.Interp.finishSend]
    exact hdispatch { m2 with ctl := .value rVal, kont := tail } (machineWF_withFields hwf2 _ _)
  refine ⟨m2, ?_, hwf2, ?_⟩
  · calc
      RubyCore.Interp.run (l.exactSteps env + r.exactSteps env + 3) start =
          RubyCore.Interp.run (l.exactSteps env + (r.exactSteps env + 2)) afterSend := by
        rw [show l.exactSteps env + r.exactSteps env + 3 =
            (l.exactSteps env + (r.exactSteps env + 2)) + 1 by omega]
        exact run_next hsend
      _ = RubyCore.Interp.run (r.exactSteps env + 2) mid1 := hmoreL
      _ = RubyCore.Interp.run (r.exactSteps env + 1) afterArgStart := by
        rw [show r.exactSteps env + 2 = (r.exactSteps env + 1) + 1 by omega]
        exact run_next hargStart
      _ = RubyCore.Interp.run 1 mid2 := hmoreR
      _ = .outOfFuel { m2 with ctl := .value outVal, kont := tail } := by
        rw [run_next hinv]
        simp [RubyCore.Interp.run, afterInvoke, RubyCore.Interp.withCtl]
  · intro k hk
    simp only [List.mem_append, not_or] at hk
    exact (hpres2 k hk.2).trans (hpres1 k hk.1)

private theorem cesk_binary_send_step_pure_r
    (op : String) (l : BridgeTerm tyL) (r : RubyCore.Expr) (env : BridgeEnv)
    (lVal rVal outVal : RubyCore.Value)
    (ihl : ∀ (m : RubyCore.Machine) (tail : List RubyCore.Kont),
      MachineWF m → EnvAgreeOn l.freeVars env m →
      ∃ m', RubyCore.Interp.run (l.exactSteps env)
          { m with ctl := .eval l.toRubyCore, kont := tail } =
        .outOfFuel { m' with ctl := .value lVal, kont := tail } ∧
        MachineWF m' ∧ (∀ k, k ∉ l.assignedVars → m'.getLocal k = m.getLocal k))
    (hrstep : ∀ (m' : RubyCore.Machine) (tail' : List RubyCore.Kont),
      RubyCore.Interp.stepFn { m' with ctl := .eval r, kont := tail' } =
        .next { m' with ctl := .value rVal, kont := tail' })
    (hrstart : ∀ (m' : RubyCore.Machine) (recv : RubyCore.Value) (site : RubyCore.SendSite)
        (name : String) (pblk : RubyCore.PendingBlk),
      RubyCore.Interp.startArgs m' recv site name [] [r] pblk =
        .next (RubyCore.Interp.withKont m' (.eval r) (.argsK recv site name [] [] pblk)))
    (hdispatch : ∀ m', MachineWF m' →
      RubyCore.Interp.invoke m' lVal .explicit op [rVal] none =
        .next (RubyCore.Interp.withCtl m' (.value outVal)))
    (m : RubyCore.Machine) (tail : List RubyCore.Kont)
    (hwf : MachineWF m) (hagree : EnvAgreeOn l.freeVars env m) :
    ∃ m', RubyCore.Interp.run (l.exactSteps env + 4)
        { m with ctl := .eval (.send (some l.toRubyCore) op [r] none), kont := tail } =
      .outOfFuel { m' with ctl := .value outVal, kont := tail } ∧
      MachineWF m' ∧ (∀ k, k ∉ l.assignedVars → m'.getLocal k = m.getLocal k) := by
  let rk : RubyCore.Kont := .recvK op [r] .none .explicit
  let ak : RubyCore.Kont := .argsK lVal .explicit op [] [] .none
  let start := { m with ctl := .eval (.send (some l.toRubyCore) op [r] none), kont := tail }
  let afterSend := RubyCore.Interp.withKont start (.eval l.toRubyCore) rk
  have hsend : RubyCore.Interp.stepFn start = .next afterSend := by
    simp [start, afterSend, rk, BridgeTerm.toRubyCore_ne_self l,
      RubyCore.Interp.stepFn, RubyCore.Interp.evalExpr, RubyCore.Interp.withKont]
  obtain ⟨m1, hleft, hwf1, hpres1⟩ := ihl m (rk :: tail) hwf hagree
  have hleft' : RubyCore.Interp.run (l.exactSteps env) afterSend =
      .outOfFuel { m1 with ctl := .value lVal, kont := rk :: tail } := by
    simpa [afterSend, start, RubyCore.Interp.withKont] using hleft
  have hmoreL := run_outOfFuel_append (extra := 3) hleft'
  let mid1 := { m1 with ctl := .value lVal, kont := rk :: tail }
  let afterArgStart := { m1 with ctl := .eval r, kont := ak :: tail }
  have hargStart : RubyCore.Interp.stepFn mid1 = .next afterArgStart := by
    simp only [mid1, rk, RubyCore.Interp.stepFn, RubyCore.Interp.applyKont]
    simpa [afterArgStart, ak, RubyCore.Interp.withKont] using
      hrstart { m1 with ctl := .value lVal, kont := tail } lVal .explicit op .none
  let mid2 := { m1 with ctl := .value rVal, kont := ak :: tail }
  have hrEval : RubyCore.Interp.stepFn afterArgStart = .next mid2 := hrstep m1 (ak :: tail)
  let afterInvoke := RubyCore.Interp.withCtl { m1 with kont := tail } (.value outVal)
  have hinv : RubyCore.Interp.stepFn mid2 = .next afterInvoke := by
    simp only [mid2, ak, RubyCore.Interp.stepFn, RubyCore.Interp.applyKont,
      RubyCore.Interp.startArgs, RubyCore.Interp.finishSend]
    exact hdispatch { m1 with ctl := .value rVal, kont := tail } (machineWF_withFields hwf1 _ _)
  refine ⟨m1, ?_, hwf1, hpres1⟩
  calc
    RubyCore.Interp.run (l.exactSteps env + 4) start =
        RubyCore.Interp.run (l.exactSteps env + 3) afterSend := by
      rw [show l.exactSteps env + 4 = (l.exactSteps env + 3) + 1 by omega]
      exact run_next hsend
    _ = RubyCore.Interp.run 3 mid1 := hmoreL
    _ = RubyCore.Interp.run 2 afterArgStart := run_next hargStart
    _ = RubyCore.Interp.run 1 mid2 := run_next hrEval
    _ = .outOfFuel { m1 with ctl := .value outVal, kont := tail } := by
      rw [run_next hinv]
      simp [RubyCore.Interp.run, afterInvoke, RubyCore.Interp.withCtl]

theorem bridgeTerm_cesk_prefix (env : BridgeEnv) {ty : BridgeTy} (t : BridgeTerm ty)
    (m : RubyCore.Machine) (tail : List RubyCore.Kont)
    (hwf : MachineWF m) (hno : t.noOuterClobber = true)
    (hagree : EnvAgreeOn t.freeVars env m) :
    ∃ m', RubyCore.Interp.run (t.exactSteps env)
        { m with ctl := .eval t.toRubyCore, kont := tail } =
      .outOfFuel { m' with ctl := .value (t.evalVal env).toRubyCore, kont := tail } ∧
      MachineWF m' ∧
      (∀ k, k ∉ t.assignedVars → m'.getLocal k = m.getLocal k) := by
  induction t generalizing env m tail with
  | intLit n =>
      refine ⟨m, ?_, hwf, fun _ _ => rfl⟩
      simp [BridgeTerm.exactSteps, BridgeTerm.toRubyCore, BridgeTerm.evalVal, BridgeTerm.eval,
        BridgeVal.ofDenote, BridgeVal.toRubyCore, RubyCore.Interp.run, RubyCore.Interp.stepFn,
        RubyCore.Interp.evalExpr, RubyCore.Interp.withCtl]
  | boolLit b =>
      refine ⟨m, ?_, hwf, fun _ _ => rfl⟩
      cases b <;>
        simp [BridgeTerm.exactSteps, BridgeTerm.toRubyCore, BridgeTerm.evalVal, BridgeTerm.eval,
          BridgeVal.ofDenote, BridgeVal.toRubyCore, RubyCore.Interp.run, RubyCore.Interp.stepFn,
          RubyCore.Interp.evalExpr, RubyCore.Interp.withCtl]
  | var ty x =>
      obtain ⟨bv, hlu, hty, hget⟩ := hagree x ty (List.mem_cons_self ..)
      refine ⟨m, ?_, hwf, fun _ _ => rfl⟩
      have hval : (BridgeTerm.evalVal env (.var ty x)).toRubyCore = bv.toRubyCore := by
        cases ty <;> cases bv
        · simp [BridgeTerm.evalVal, BridgeTerm.eval, hlu, BridgeVal.ofDenote, BridgeVal.toRubyCore]
        · simp [BridgeVal.ty] at hty
        · simp [BridgeVal.ty] at hty
        · simp [BridgeTerm.evalVal, BridgeTerm.eval, hlu, BridgeVal.ofDenote, BridgeVal.toRubyCore]
      have hget' : ({ m with ctl := .eval (.var .lvar x), kont := tail }).getLocal x = m.getLocal x := by
        have hwf' := machineWF_withFields hwf (.eval (.var .lvar x)) tail
        rw [machineWF_getLocal_eq hwf' x, machineWF_getLocal_eq hwf x]
      have hstepVar : RubyCore.Interp.run 1
          { m with ctl := .eval (.var .lvar x), kont := tail } =
          .outOfFuel { m with ctl := .value (BridgeTerm.evalVal env (.var ty x)).toRubyCore, kont := tail } := by
        unfold RubyCore.Interp.run
        simp only [RubyCore.Interp.stepFn, RubyCore.Interp.evalExpr, RubyCore.Interp.withCtl]
        rw [hget', hget, ← hval]
        rfl
      simpa [BridgeTerm.exactSteps, BridgeTerm.toRubyCore] using hstepVar
  | neg e ih =>
      simp only [BridgeTerm.exactSteps, BridgeTerm.toRubyCore, BridgeTerm.assignedVars]
      exact cesk_unary_send_step "-@" e env (.int (e.eval env)) (.int (-(e.eval env)))
        (fun m' tail' hwf' hagree' => ih env m' tail' hwf' hno hagree')
        (fun m' hwf' => booted_int_un_neg_invoke m' hwf'.heap_eq (machineWF_currentFrame_self hwf') _)
        m tail hwf hagree
  | boolNot e ih =>
      simp only [BridgeTerm.exactSteps, BridgeTerm.toRubyCore, BridgeTerm.assignedVars]
      exact cesk_unary_send_step "!" e env (.bool (e.eval env)) (.bool (!(e.eval env)))
        (fun m' tail' hwf' hagree' => ih env m' tail' hwf' hno hagree')
        (fun m' hwf' => booted_bool_not_invoke m' hwf'.heap_eq (machineWF_currentFrame_self hwf') _)
        m tail hwf hagree
  | divPos e d ih =>
      simp only [BridgeTerm.exactSteps, BridgeTerm.toRubyCore, BridgeTerm.assignedVars,
        BridgeTerm.evalVal, BridgeTerm.eval, BridgeVal.ofDenote, BridgeVal.toRubyCore]
      rw [← fdiv_pos_eq_ediv (e.eval env) d]
      exact cesk_binary_send_step_pure_r "/" e (.int (Int.ofNat d + 1)) env
        (.int (e.eval env)) (.int (Int.ofNat d + 1))
        (.int (Int.fdiv (e.eval env) (Int.ofNat d + 1)))
        (fun m' tail' hwf' hagree' => ih env m' tail' hwf' hno hagree')
        (fun m' tail' => by
          simp [RubyCore.Interp.stepFn, RubyCore.Interp.evalExpr, RubyCore.Interp.withCtl])
        (fun m' recv site name pblk => rfl)
        (fun m' hwf' => booted_int_div_invoke m' hwf'.heap_eq (machineWF_currentFrame_self hwf')
          (e.eval env) (Int.ofNat d + 1) (by rw [Int.ofNat_eq_natCast]; omega))
        m tail hwf hagree
  | modPos e d ih =>
      simp only [BridgeTerm.exactSteps, BridgeTerm.toRubyCore, BridgeTerm.assignedVars,
        BridgeTerm.evalVal, BridgeTerm.eval, BridgeVal.ofDenote, BridgeVal.toRubyCore]
      rw [← fmod_pos_eq_emod (e.eval env) d]
      exact cesk_binary_send_step_pure_r "%" e (.int (Int.ofNat d + 1)) env
        (.int (e.eval env)) (.int (Int.ofNat d + 1))
        (.int (Int.fmod (e.eval env) (Int.ofNat d + 1)))
        (fun m' tail' hwf' hagree' => ih env m' tail' hwf' hno hagree')
        (fun m' tail' => by
          simp [RubyCore.Interp.stepFn, RubyCore.Interp.evalExpr, RubyCore.Interp.withCtl])
        (fun m' recv site name pblk => rfl)
        (fun m' hwf' => booted_int_mod_invoke m' hwf'.heap_eq (machineWF_currentFrame_self hwf')
          (e.eval env) (Int.ofNat d + 1) (by rw [Int.ofNat_eq_natCast]; omega))
        m tail hwf hagree
  | add l r ihl ihr =>
      simp only [BridgeTerm.noOuterClobber, Bool.and_eq_true] at hno
      rcases hno with ⟨⟨hnol, hnor⟩, hdisj⟩
      exact cesk_binary_send_step "+" l r env (.int (l.eval env)) (.int (r.eval env))
        (.int (l.eval env + r.eval env)) hdisj
        (fun m' tail' hwf' hagree' => ihl env m' tail' hwf' hnol hagree')
        (fun m' tail' hwf' hagree' => ihr env m' tail' hwf' hnor hagree')
        (fun m' hwf' => booted_int_add_invoke m' hwf'.heap_eq (machineWF_currentFrame_self hwf') _ _)
        m tail hwf hagree
  | sub l r ihl ihr =>
      simp only [BridgeTerm.noOuterClobber, Bool.and_eq_true] at hno
      rcases hno with ⟨⟨hnol, hnor⟩, hdisj⟩
      exact cesk_binary_send_step "-" l r env (.int (l.eval env)) (.int (r.eval env))
        (.int (l.eval env - r.eval env)) hdisj
        (fun m' tail' hwf' hagree' => ihl env m' tail' hwf' hnol hagree')
        (fun m' tail' hwf' hagree' => ihr env m' tail' hwf' hnor hagree')
        (fun m' hwf' => booted_int_sub_invoke m' hwf'.heap_eq (machineWF_currentFrame_self hwf') _ _)
        m tail hwf hagree
  | mul l r ihl ihr =>
      simp only [BridgeTerm.noOuterClobber, Bool.and_eq_true] at hno
      rcases hno with ⟨⟨hnol, hnor⟩, hdisj⟩
      exact cesk_binary_send_step "*" l r env (.int (l.eval env)) (.int (r.eval env))
        (.int (l.eval env * r.eval env)) hdisj
        (fun m' tail' hwf' hagree' => ihl env m' tail' hwf' hnol hagree')
        (fun m' tail' hwf' hagree' => ihr env m' tail' hwf' hnor hagree')
        (fun m' hwf' => booted_int_mul_invoke m' hwf'.heap_eq (machineWF_currentFrame_self hwf') _ _)
        m tail hwf hagree
  | intLt l r ihl ihr =>
      simp only [BridgeTerm.noOuterClobber, Bool.and_eq_true] at hno
      rcases hno with ⟨⟨hnol, hnor⟩, hdisj⟩
      exact cesk_binary_send_step "<" l r env (.int (l.eval env)) (.int (r.eval env))
        (.bool (decide (l.eval env < r.eval env))) hdisj
        (fun m' tail' hwf' hagree' => ihl env m' tail' hwf' hnol hagree')
        (fun m' tail' hwf' hagree' => ihr env m' tail' hwf' hnor hagree')
        (fun m' hwf' => booted_int_lt_invoke m' hwf'.heap_eq (machineWF_currentFrame_self hwf') _ _)
        m tail hwf hagree
  | intLe l r ihl ihr =>
      simp only [BridgeTerm.noOuterClobber, Bool.and_eq_true] at hno
      rcases hno with ⟨⟨hnol, hnor⟩, hdisj⟩
      exact cesk_binary_send_step "<=" l r env (.int (l.eval env)) (.int (r.eval env))
        (.bool (decide (l.eval env ≤ r.eval env))) hdisj
        (fun m' tail' hwf' hagree' => ihl env m' tail' hwf' hnol hagree')
        (fun m' tail' hwf' hagree' => ihr env m' tail' hwf' hnor hagree')
        (fun m' hwf' => booted_int_le_invoke m' hwf'.heap_eq (machineWF_currentFrame_self hwf') _ _)
        m tail hwf hagree
  | intGt l r ihl ihr =>
      simp only [BridgeTerm.noOuterClobber, Bool.and_eq_true] at hno
      rcases hno with ⟨⟨hnol, hnor⟩, hdisj⟩
      exact cesk_binary_send_step ">" l r env (.int (l.eval env)) (.int (r.eval env))
        (.bool (decide (r.eval env < l.eval env))) hdisj
        (fun m' tail' hwf' hagree' => ihl env m' tail' hwf' hnol hagree')
        (fun m' tail' hwf' hagree' => ihr env m' tail' hwf' hnor hagree')
        (fun m' hwf' => booted_int_gt_invoke m' hwf'.heap_eq (machineWF_currentFrame_self hwf') _ _)
        m tail hwf hagree
  | intGe l r ihl ihr =>
      simp only [BridgeTerm.noOuterClobber, Bool.and_eq_true] at hno
      rcases hno with ⟨⟨hnol, hnor⟩, hdisj⟩
      exact cesk_binary_send_step ">=" l r env (.int (l.eval env)) (.int (r.eval env))
        (.bool (decide (r.eval env ≤ l.eval env))) hdisj
        (fun m' tail' hwf' hagree' => ihl env m' tail' hwf' hnol hagree')
        (fun m' tail' hwf' hagree' => ihr env m' tail' hwf' hnor hagree')
        (fun m' hwf' => booted_int_ge_invoke m' hwf'.heap_eq (machineWF_currentFrame_self hwf') _ _)
        m tail hwf hagree
  | intEq l r ihl ihr =>
      simp only [BridgeTerm.noOuterClobber, Bool.and_eq_true] at hno
      rcases hno with ⟨⟨hnol, hnor⟩, hdisj⟩
      exact cesk_binary_send_step "==" l r env (.int (l.eval env)) (.int (r.eval env))
        (.bool (decide (l.eval env = r.eval env))) hdisj
        (fun m' tail' hwf' hagree' => ihl env m' tail' hwf' hnol hagree')
        (fun m' tail' hwf' hagree' => ihr env m' tail' hwf' hnor hagree')
        (fun m' hwf' => booted_int_eq_invoke m' hwf'.heap_eq (machineWF_currentFrame_self hwf') _ _)
        m tail hwf hagree
  | boolEq l r ihl ihr =>
      simp only [BridgeTerm.noOuterClobber, Bool.and_eq_true] at hno
      rcases hno with ⟨⟨hnol, hnor⟩, hdisj⟩
      exact cesk_binary_send_step "==" l r env (.bool (l.eval env)) (.bool (r.eval env))
        (.bool (l.eval env == r.eval env)) hdisj
        (fun m' tail' hwf' hagree' => ihl env m' tail' hwf' hnol hagree')
        (fun m' tail' hwf' hagree' => ihr env m' tail' hwf' hnor hagree')
        (fun m' hwf' => booted_bool_eq_invoke m' hwf'.heap_eq (machineWF_currentFrame_self hwf') _ _)
        m tail hwf hagree
  | boolAnd l r ihl ihr =>
      simp only [BridgeTerm.noOuterClobber, Bool.and_eq_true] at hno
      rcases hno with ⟨⟨hnol, hnor⟩, hdisj⟩
      let ik : RubyCore.Kont := .ifK r.toRubyCore (some .fls)
      let start := { m with ctl := .eval (.if' l.toRubyCore r.toRubyCore (some .fls)), kont := tail }
      let afterHead := RubyCore.Interp.withKont start (.eval l.toRubyCore) ik
      have hhead : RubyCore.Interp.stepFn start = .next afterHead := by
        simp [start, afterHead, ik, RubyCore.Interp.stepFn, RubyCore.Interp.evalExpr,
          RubyCore.Interp.withKont]
      obtain ⟨m1, hleft, hwf1, hpres1⟩ :=
        ihl env m (ik :: tail) hwf hnol (envAgreeOn_append_left hagree)
      cases hlv : l.eval env with
      | true =>
          have hleft' : RubyCore.Interp.run (l.exactSteps env) afterHead =
              .outOfFuel { m1 with ctl := .value (.bool true), kont := ik :: tail } := by
            simpa [afterHead, start, RubyCore.Interp.withKont,
              BridgeTerm.evalVal, BridgeVal.ofDenote, BridgeVal.toRubyCore, hlv] using hleft
          have hmore := run_outOfFuel_append (extra := 1 + r.exactSteps env) hleft'
          let mid1 := { m1 with ctl := .value (.bool true), kont := ik :: tail }
          let afterBranch := { m1 with ctl := .eval r.toRubyCore, kont := tail }
          have hbranch : RubyCore.Interp.stepFn mid1 = .next afterBranch := by
            simp [mid1, afterBranch, ik, RubyCore.Interp.stepFn, RubyCore.Interp.applyKont,
              RubyCore.Value.truthy, RubyCore.Interp.withCtl]
          have hagreeR : EnvAgreeOn r.freeVars env m1 := by
            apply envAgreeOn_of_preserved (envAgreeOn_append_right hagree)
            intro y tyY hy
            exact hpres1 y (by simpa using List.all_eq_true.mp hdisj (y, tyY) hy)
          obtain ⟨m2, hright, hwf2, hpres2⟩ := ihr env m1 tail hwf1 hnor hagreeR
          refine ⟨m2, ?_, hwf2, ?_⟩
          · have heqSteps : (BridgeTerm.boolAnd l r).exactSteps env =
                1 + (l.exactSteps env + (1 + r.exactSteps env)) := by
              simp [BridgeTerm.exactSteps, hlv]; omega
            simp only [BridgeTerm.toRubyCore, BridgeTerm.evalVal, BridgeTerm.eval, hlv,
              Bool.true_and, BridgeVal.ofDenote, BridgeVal.toRubyCore] at hright ⊢
            rw [heqSteps, show 1 + (l.exactSteps env + (1 + r.exactSteps env)) =
              (l.exactSteps env + (1 + r.exactSteps env)) + 1 by omega]
            rw [run_next hhead, hmore, show 1 + r.exactSteps env = r.exactSteps env + 1 by omega,
              run_next hbranch]
            exact hright
          · intro k hk
            simp only [BridgeTerm.assignedVars, List.mem_append, not_or] at hk
            exact (hpres2 k hk.2).trans (hpres1 k hk.1)
      | false =>
          have hleft' : RubyCore.Interp.run (l.exactSteps env) afterHead =
              .outOfFuel { m1 with ctl := .value (.bool false), kont := ik :: tail } := by
            simpa [afterHead, start, RubyCore.Interp.withKont,
              BridgeTerm.evalVal, BridgeVal.ofDenote, BridgeVal.toRubyCore, hlv] using hleft
          have hmore := run_outOfFuel_append (extra := 2) hleft'
          let mid1 := { m1 with ctl := .value (.bool false), kont := ik :: tail }
          let afterBranch := { m1 with ctl := .eval .fls, kont := tail }
          have hbranch : RubyCore.Interp.stepFn mid1 = .next afterBranch := by
            simp [mid1, afterBranch, ik, RubyCore.Interp.stepFn, RubyCore.Interp.applyKont,
              RubyCore.Value.truthy, RubyCore.Interp.withCtl]
          have hfls : RubyCore.Interp.stepFn afterBranch =
              .next { m1 with ctl := .value (.bool false), kont := tail } := by
            simp [afterBranch, RubyCore.Interp.stepFn, RubyCore.Interp.evalExpr,
              RubyCore.Interp.withCtl]
          refine ⟨m1, ?_, hwf1, ?_⟩
          · have heqSteps : (BridgeTerm.boolAnd l r).exactSteps env =
                1 + (l.exactSteps env + 2) := by
              simp [BridgeTerm.exactSteps, hlv]; omega
            simp only [BridgeTerm.toRubyCore, BridgeTerm.evalVal, BridgeTerm.eval, hlv,
              Bool.false_and, BridgeVal.ofDenote, BridgeVal.toRubyCore]
            rw [heqSteps, show 1 + (l.exactSteps env + 2) = (l.exactSteps env + 2) + 1 by omega,
              run_next hhead, hmore, run_next hbranch, run_next hfls]
            rfl
          · intro k hk
            simp only [BridgeTerm.assignedVars, List.mem_append, not_or] at hk
            exact hpres1 k hk.1
  | boolOr l r ihl ihr =>
      simp only [BridgeTerm.noOuterClobber, Bool.and_eq_true] at hno
      rcases hno with ⟨⟨hnol, hnor⟩, hdisj⟩
      let ik : RubyCore.Kont := .ifK .tru (some r.toRubyCore)
      let start := { m with ctl := .eval (.if' l.toRubyCore .tru (some r.toRubyCore)), kont := tail }
      let afterHead := RubyCore.Interp.withKont start (.eval l.toRubyCore) ik
      have hhead : RubyCore.Interp.stepFn start = .next afterHead := by
        simp [start, afterHead, ik, RubyCore.Interp.stepFn, RubyCore.Interp.evalExpr,
          RubyCore.Interp.withKont]
      obtain ⟨m1, hleft, hwf1, hpres1⟩ :=
        ihl env m (ik :: tail) hwf hnol (envAgreeOn_append_left hagree)
      cases hlv : l.eval env with
      | true =>
          have hleft' : RubyCore.Interp.run (l.exactSteps env) afterHead =
              .outOfFuel { m1 with ctl := .value (.bool true), kont := ik :: tail } := by
            simpa [afterHead, start, RubyCore.Interp.withKont,
              BridgeTerm.evalVal, BridgeVal.ofDenote, BridgeVal.toRubyCore, hlv] using hleft
          have hmore := run_outOfFuel_append (extra := 2) hleft'
          let mid1 := { m1 with ctl := .value (.bool true), kont := ik :: tail }
          let afterBranch := { m1 with ctl := .eval .tru, kont := tail }
          have hbranch : RubyCore.Interp.stepFn mid1 = .next afterBranch := by
            simp [mid1, afterBranch, ik, RubyCore.Interp.stepFn, RubyCore.Interp.applyKont,
              RubyCore.Value.truthy, RubyCore.Interp.withCtl]
          have htru : RubyCore.Interp.stepFn afterBranch =
              .next { m1 with ctl := .value (.bool true), kont := tail } := by
            simp [afterBranch, RubyCore.Interp.stepFn, RubyCore.Interp.evalExpr,
              RubyCore.Interp.withCtl]
          refine ⟨m1, ?_, hwf1, ?_⟩
          · have heqSteps : (BridgeTerm.boolOr l r).exactSteps env =
                1 + (l.exactSteps env + 2) := by
              simp [BridgeTerm.exactSteps, hlv]; omega
            simp only [BridgeTerm.toRubyCore, BridgeTerm.evalVal, BridgeTerm.eval, hlv,
              Bool.true_or, BridgeVal.ofDenote, BridgeVal.toRubyCore]
            rw [heqSteps, show 1 + (l.exactSteps env + 2) = (l.exactSteps env + 2) + 1 by omega,
              run_next hhead, hmore, run_next hbranch, run_next htru]
            rfl
          · intro k hk
            simp only [BridgeTerm.assignedVars, List.mem_append, not_or] at hk
            exact hpres1 k hk.1
      | false =>
          have hleft' : RubyCore.Interp.run (l.exactSteps env) afterHead =
              .outOfFuel { m1 with ctl := .value (.bool false), kont := ik :: tail } := by
            simpa [afterHead, start, RubyCore.Interp.withKont,
              BridgeTerm.evalVal, BridgeVal.ofDenote, BridgeVal.toRubyCore, hlv] using hleft
          have hmore := run_outOfFuel_append (extra := 1 + r.exactSteps env) hleft'
          let mid1 := { m1 with ctl := .value (.bool false), kont := ik :: tail }
          let afterBranch := { m1 with ctl := .eval r.toRubyCore, kont := tail }
          have hbranch : RubyCore.Interp.stepFn mid1 = .next afterBranch := by
            simp [mid1, afterBranch, ik, RubyCore.Interp.stepFn, RubyCore.Interp.applyKont,
              RubyCore.Value.truthy, RubyCore.Interp.withCtl]
          have hagreeR : EnvAgreeOn r.freeVars env m1 := by
            apply envAgreeOn_of_preserved (envAgreeOn_append_right hagree)
            intro y tyY hy
            exact hpres1 y (by simpa using List.all_eq_true.mp hdisj (y, tyY) hy)
          obtain ⟨m2, hright, hwf2, hpres2⟩ := ihr env m1 tail hwf1 hnor hagreeR
          refine ⟨m2, ?_, hwf2, ?_⟩
          · have heqSteps : (BridgeTerm.boolOr l r).exactSteps env =
                1 + (l.exactSteps env + (1 + r.exactSteps env)) := by
              simp [BridgeTerm.exactSteps, hlv]; omega
            simp only [BridgeTerm.toRubyCore, BridgeTerm.evalVal, BridgeTerm.eval, hlv,
              Bool.false_or, BridgeVal.ofDenote, BridgeVal.toRubyCore] at hright ⊢
            rw [heqSteps, show 1 + (l.exactSteps env + (1 + r.exactSteps env)) =
              (l.exactSteps env + (1 + r.exactSteps env)) + 1 by omega]
            rw [run_next hhead, hmore, show 1 + r.exactSteps env = r.exactSteps env + 1 by omega,
              run_next hbranch]
            exact hright
          · intro k hk
            simp only [BridgeTerm.assignedVars, List.mem_append, not_or] at hk
            exact (hpres2 k hk.2).trans (hpres1 k hk.1)
  | ite c t f ihc iht ihf =>
      simp only [BridgeTerm.noOuterClobber, Bool.and_eq_true] at hno
      rcases hno with ⟨⟨⟨⟨hnoc, hnot⟩, hnof⟩, hdisjt⟩, hdisjf⟩
      let ik : RubyCore.Kont := .ifK t.toRubyCore (some f.toRubyCore)
      let start := { m with ctl := .eval (.if' c.toRubyCore t.toRubyCore (some f.toRubyCore)), kont := tail }
      let afterHead := RubyCore.Interp.withKont start (.eval c.toRubyCore) ik
      have hhead : RubyCore.Interp.stepFn start = .next afterHead := by
        simp [start, afterHead, ik, RubyCore.Interp.stepFn, RubyCore.Interp.evalExpr,
          RubyCore.Interp.withKont]
      have hagreeC : EnvAgreeOn c.freeVars env m :=
        envAgreeOn_append_left (envAgreeOn_append_left hagree)
      have hagreeT : EnvAgreeOn t.freeVars env m :=
        envAgreeOn_append_right (envAgreeOn_append_left hagree)
      have hagreeF : EnvAgreeOn f.freeVars env m :=
        envAgreeOn_append_right hagree
      obtain ⟨m1, hcond, hwf1, hpres1⟩ := ihc env m (ik :: tail) hwf hnoc hagreeC
      cases hcv : c.eval env with
      | true =>
          have hcond' : RubyCore.Interp.run (c.exactSteps env) afterHead =
              .outOfFuel { m1 with ctl := .value (.bool true), kont := ik :: tail } := by
            simpa [afterHead, start, RubyCore.Interp.withKont,
              BridgeTerm.evalVal, BridgeVal.ofDenote, BridgeVal.toRubyCore, hcv] using hcond
          have hmore := run_outOfFuel_append (extra := 1 + t.exactSteps env) hcond'
          let mid1 := { m1 with ctl := .value (.bool true), kont := ik :: tail }
          let afterBranch := { m1 with ctl := .eval t.toRubyCore, kont := tail }
          have hbranch : RubyCore.Interp.stepFn mid1 = .next afterBranch := by
            simp [mid1, afterBranch, ik, RubyCore.Interp.stepFn, RubyCore.Interp.applyKont,
              RubyCore.Value.truthy, RubyCore.Interp.withCtl]
          have hagreeT1 : EnvAgreeOn t.freeVars env m1 := by
            apply envAgreeOn_of_preserved hagreeT
            intro y tyY hy
            exact hpres1 y (by simpa using List.all_eq_true.mp hdisjt (y, tyY) hy)
          obtain ⟨m2, hthen, hwf2, hpres2⟩ := iht env m1 tail hwf1 hnot hagreeT1
          refine ⟨m2, ?_, hwf2, ?_⟩
          · have heqSteps : (BridgeTerm.ite c t f).exactSteps env =
                1 + (c.exactSteps env + (1 + t.exactSteps env)) := by
              simp [BridgeTerm.exactSteps, hcv]; omega
            simp only [BridgeTerm.toRubyCore, BridgeTerm.evalVal, BridgeTerm.eval, hcv,
              ↓reduceIte] at hthen ⊢
            rw [heqSteps, show 1 + (c.exactSteps env + (1 + t.exactSteps env)) =
              (c.exactSteps env + (1 + t.exactSteps env)) + 1 by omega]
            rw [run_next hhead, hmore, show 1 + t.exactSteps env = t.exactSteps env + 1 by omega,
              run_next hbranch]
            exact hthen
          · intro k hk
            simp only [BridgeTerm.assignedVars, List.mem_append, not_or] at hk
            rcases hk with ⟨⟨hkc, hkt⟩, _⟩
            exact (hpres2 k hkt).trans (hpres1 k hkc)
      | false =>
          have hcond' : RubyCore.Interp.run (c.exactSteps env) afterHead =
              .outOfFuel { m1 with ctl := .value (.bool false), kont := ik :: tail } := by
            simpa [afterHead, start, RubyCore.Interp.withKont,
              BridgeTerm.evalVal, BridgeVal.ofDenote, BridgeVal.toRubyCore, hcv] using hcond
          have hmore := run_outOfFuel_append (extra := 1 + f.exactSteps env) hcond'
          let mid1 := { m1 with ctl := .value (.bool false), kont := ik :: tail }
          let afterBranch := { m1 with ctl := .eval f.toRubyCore, kont := tail }
          have hbranch : RubyCore.Interp.stepFn mid1 = .next afterBranch := by
            simp [mid1, afterBranch, ik, RubyCore.Interp.stepFn, RubyCore.Interp.applyKont,
              RubyCore.Value.truthy, RubyCore.Interp.withCtl]
          have hagreeF1 : EnvAgreeOn f.freeVars env m1 := by
            apply envAgreeOn_of_preserved hagreeF
            intro y tyY hy
            exact hpres1 y (by simpa using List.all_eq_true.mp hdisjf (y, tyY) hy)
          obtain ⟨m2, helse, hwf2, hpres2⟩ := ihf env m1 tail hwf1 hnof hagreeF1
          refine ⟨m2, ?_, hwf2, ?_⟩
          · have heqSteps : (BridgeTerm.ite c t f).exactSteps env =
                1 + (c.exactSteps env + (1 + f.exactSteps env)) := by
              simp [BridgeTerm.exactSteps, hcv]; omega
            simp only [BridgeTerm.toRubyCore, BridgeTerm.evalVal, BridgeTerm.eval, hcv,
              Bool.false_eq_true, ↓reduceIte] at helse ⊢
            rw [heqSteps, show 1 + (c.exactSteps env + (1 + f.exactSteps env)) =
              (c.exactSteps env + (1 + f.exactSteps env)) + 1 by omega]
            rw [run_next hhead, hmore, show 1 + f.exactSteps env = f.exactSteps env + 1 by omega,
              run_next hbranch]
            exact helse
          · intro k hk
            simp only [BridgeTerm.assignedVars, List.mem_append, not_or] at hk
            rcases hk with ⟨⟨hkc, _⟩, hkf⟩
            exact (hpres2 k hkf).trans (hpres1 k hkc)
  | @letBind tyR tyB x rhs body ihr ihb =>
      simp only [BridgeTerm.noOuterClobber, Bool.and_eq_true] at hno
      rcases hno with ⟨⟨hnor, hnob⟩, hchecks⟩
      let sk : RubyCore.Kont := .seqK [body.toRubyCore]
      let ak : RubyCore.Kont := .asgnK .lvar x
      let start := { m with ctl := .eval (.seq [.vasgn .lvar x rhs.toRubyCore, body.toRubyCore]), kont := tail }
      let afterSeq := { m with ctl := .eval (.vasgn .lvar x rhs.toRubyCore), kont := sk :: tail }
      let afterAsgn := { m with ctl := .eval rhs.toRubyCore, kont := ak :: sk :: tail }
      have hstep1 : RubyCore.Interp.stepFn start = .next afterSeq := by
        simp [start, afterSeq, sk, RubyCore.Interp.stepFn, RubyCore.Interp.evalExpr,
          RubyCore.Interp.withKont]
      have hstep2 : RubyCore.Interp.stepFn afterSeq = .next afterAsgn := by
        simp [afterSeq, afterAsgn, ak, RubyCore.Interp.stepFn, RubyCore.Interp.evalExpr,
          RubyCore.Interp.withKont]
      have hagreeR : EnvAgreeOn rhs.freeVars env m := envAgreeOn_append_left hagree
      obtain ⟨m1, hrhs, hwf1, hpres1⟩ := ihr env m (ak :: sk :: tail) hwf hnor hagreeR
      let rv := BridgeVal.ofDenote tyR (rhs.eval env)
      have hrhs' : RubyCore.Interp.run (rhs.exactSteps env) afterAsgn =
          .outOfFuel { m1 with ctl := .value rv.toRubyCore, kont := ak :: sk :: tail } := by
        simpa [afterAsgn, rv, BridgeTerm.evalVal] using hrhs
      let m2 := m1.setLocal x rv.toRubyCore
      have hwf2 : MachineWF m2 := setLocal_machineWF hwf1 x rv.toRubyCore
      have hstep3 : RubyCore.Interp.stepFn
          { m1 with ctl := .value rv.toRubyCore, kont := ak :: sk :: tail } =
          .next { m2 with ctl := .value rv.toRubyCore, kont := sk :: tail } := by
        simp only [ak, RubyCore.Interp.stepFn, RubyCore.Interp.applyKont,
          RubyCore.Interp.withCtl]
        rw [setLocal_withFields_comm hwf1]
      have hstep4 : RubyCore.Interp.stepFn
          { m2 with ctl := .value rv.toRubyCore, kont := sk :: tail } =
          .next { m2 with ctl := .eval body.toRubyCore, kont := .seqK [] :: tail } := by
        simp [sk, RubyCore.Interp.stepFn, RubyCore.Interp.applyKont, RubyCore.Interp.withKont]
      have hagreeB_filt : EnvAgreeOn (body.freeVars.filter (·.1 != x)) env m1 := by
        apply envAgreeOn_of_preserved (envAgreeOn_append_right hagree)
        intro y tyY hy
        have hmem := (List.mem_filter.mp hy)
        have hchk := (List.all_eq_true.mp hchecks) (y, tyY) hmem.1
        have hyne : (y == x) = false := by
          have : y ≠ x := bne_iff_ne.mp hmem.2
          exact beq_eq_false_iff_ne.mpr this
        simp only [hyne, Bool.false_eq_true, ↓reduceIte] at hchk
        exact hpres1 y (by simpa using hchk)
      have htypes : body.freeVars.all
          (fun (y, tyY) => if y == x then tyY == tyR else true) = true := by
        rw [List.all_eq_true]
        intro ⟨y, tyY⟩ hy
        have h := (List.all_eq_true.mp hchecks) (y, tyY) hy
        by_cases hyx : (y == x) = true <;> simp [hyx] at h ⊢
        exact h
      have hagreeB : EnvAgreeOn body.freeVars ((x, rv) :: env) m2 :=
        envAgreeOn_setLocal_cons hwf1 (bridgeVal_ofDenote_ty tyR _) hagreeB_filt htypes
      obtain ⟨m3, hbody, hwf3, hpres3⟩ := ihb ((x, rv) :: env) m2 (.seqK [] :: tail) hwf2 hnob hagreeB
      let bv := (body.evalVal ((x, rv) :: env)).toRubyCore
      have hstep5 : RubyCore.Interp.stepFn
          { m3 with ctl := .value bv, kont := .seqK [] :: tail } =
          .next { m3 with ctl := .value bv, kont := tail } := by
        simp [RubyCore.Interp.stepFn, RubyCore.Interp.applyKont, RubyCore.Interp.withCtl]
      have hmoreR := run_outOfFuel_append (extra := 2 + (body.exactSteps ((x, rv) :: env) + 1)) hrhs'
      have hmoreB := run_outOfFuel_append (extra := 1) hbody
      refine ⟨m3, ?_, hwf3, ?_⟩
      · have heqSteps : (BridgeTerm.letBind x rhs body).exactSteps env =
            1 + (1 + (rhs.exactSteps env + (2 + (body.exactSteps ((x, rv) :: env) + 1)))) := by
          simp [BridgeTerm.exactSteps, rv]; omega
        simp only [BridgeTerm.toRubyCore, BridgeTerm.evalVal, BridgeTerm.eval] at bv hbody ⊢
        rw [heqSteps]
        rw [show 1 + (1 + (rhs.exactSteps env + (2 + (body.exactSteps ((x, rv) :: env) + 1)))) =
            (1 + (rhs.exactSteps env + (2 + (body.exactSteps ((x, rv) :: env) + 1)))) + 1 by omega]
        rw [run_next hstep1]
        rw [show 1 + (rhs.exactSteps env + (2 + (body.exactSteps ((x, rv) :: env) + 1))) =
            (rhs.exactSteps env + (2 + (body.exactSteps ((x, rv) :: env) + 1))) + 1 by omega]
        rw [run_next hstep2, hmoreR]
        rw [show 2 + (body.exactSteps ((x, rv) :: env) + 1) =
            (1 + (body.exactSteps ((x, rv) :: env) + 1)) + 1 by omega]
        rw [run_next hstep3]
        rw [show 1 + (body.exactSteps ((x, rv) :: env) + 1) =
            (body.exactSteps ((x, rv) :: env) + 1) + 1 by omega]
        rw [run_next hstep4, hmoreB, run_next hstep5]
        rfl
      · intro k hk
        simp only [BridgeTerm.assignedVars, List.mem_cons, List.mem_append, not_or] at hk
        rcases hk with ⟨hkx, hkrhs, hkbody⟩
        have hkxB : (k == x) = false := beq_eq_false_iff_ne.mpr hkx
        calc
          m3.getLocal k = m2.getLocal k := hpres3 k hkbody
          _ = m1.getLocal k := by simp [m2, getLocal_setLocal hwf1, hkxB]
          _ = m.getLocal k := hpres1 k hkrhs

theorem bridgeTerm_cesk_sound (env : BridgeEnv) {ty : BridgeTy} (t : BridgeTerm ty)
    (hwf : t.wf env = true) (hclosed : t.freeVars = []) :
    ∃ mFinal : RubyCore.Machine,
      MachineWF mFinal ∧
      ∀ fuel, t.maxSteps + 1 ≤ fuel →
        RubyCore.Interp.run fuel (RubyCore.Machine.initOn RubyCore.Booted.heap t.toRubyCore) =
          .value (t.evalVal env).toRubyCore mFinal := by
  simp only [BridgeTerm.wf, Bool.and_eq_true] at hwf
  have hagree : EnvAgreeOn t.freeVars env (RubyCore.Machine.initOn RubyCore.Booted.heap t.toRubyCore) :=
    envAgreeOn_of_closed_empty hclosed env _
  obtain ⟨mPre, hrun, hwfPre, _⟩ :=
    bridgeTerm_cesk_prefix env t (RubyCore.Machine.initOn RubyCore.Booted.heap t.toRubyCore) []
      (initOn_machineWF t.toRubyCore) hwf.1 hagree
  let mFinal : RubyCore.Machine :=
    { mPre with ctl := .value (t.evalVal env).toRubyCore, kont := [] }
  have hwfFinal : MachineWF mFinal := machineWF_withFields hwfPre _ _
  have hdoneStep : RubyCore.Interp.stepFn mFinal =
      .done (t.evalVal env).toRubyCore mFinal := by
    simp [mFinal, RubyCore.Interp.stepFn, RubyCore.Interp.applyKont]
  have hmore := run_outOfFuel_append (extra := 1) hrun
  have hexact : RubyCore.Interp.run (t.exactSteps env + 1)
      (RubyCore.Machine.initOn RubyCore.Booted.heap t.toRubyCore) =
      .value (t.evalVal env).toRubyCore mFinal := by
    calc
      RubyCore.Interp.run (t.exactSteps env + 1)
          (RubyCore.Machine.initOn RubyCore.Booted.heap t.toRubyCore) =
          RubyCore.Interp.run 1 mFinal := hmore
      _ = .value (t.evalVal env).toRubyCore mFinal := by
          simp [RubyCore.Interp.run, hdoneStep]
  refine ⟨mFinal, hwfFinal, ?_⟩
  intro fuel hfuel
  have hle : t.exactSteps env + 1 ≤ fuel := by
    have := BridgeTerm.exactSteps_le_maxSteps env t
    omega
  exact run_value_mono hle hexact

theorem bridgeTerm_three_semantics {ty : BridgeTy} (t : BridgeTerm ty)
    (hno : t.noOuterClobber = true) (hclosed : t.freeVars = []) :
    ∃ (bv : BridgeVal) (mFinal : RubyCore.Machine),
      bv = t.evalVal [] ∧
      MachineWF mFinal ∧
      (∀ fuel, t.coreHeight ≤ fuel →
        evalCore {} fuel [] t.toStatic = .ok bv.toCore) ∧
      (∀ fuel, t.coreHeight ≤ fuel →
        evalRuby {} fuel [] (compileExpr t.toStatic) = .ok (compileVal bv.toCore)) ∧
      (∀ fuel, t.maxSteps + 1 ≤ fuel →
        RubyCore.Interp.run fuel (RubyCore.Machine.initOn RubyCore.Booted.heap t.toRubyCore) =
          .value bv.toRubyCore mFinal) := by
  have hwf : t.wf [] = true := by
    simp [BridgeTerm.wf, hno, hclosed, BridgeTerm.envMatches]
  obtain ⟨mFinal, hwfFinal, hcesk⟩ := bridgeTerm_cesk_sound [] t hwf hclosed
  refine ⟨t.evalVal [], mFinal, rfl, hwfFinal, ?_, ?_, hcesk⟩
  · intro fuel hfuel
    simpa [BridgeEnv.toCore] using bridgeTerm_evalCore_sound [] t fuel hwf hfuel
  · intro fuel hfuel
    simpa [BridgeEnv.toCore, compileEnv, mapEnv] using
      bridgeTerm_evalRuby_sound [] t fuel hwf hfuel

/-! ## Sound Embedding from `LeanRuby.CoreToRuby.Expr` with Explicit Boundary Rejection -/

private def ctxLookup? (ctx : List (String × BridgeTy)) (x : String) : Option BridgeTy :=
  match ctx with
  | [] => none
  | (k, ty) :: rest => if k == x then some ty else ctxLookup? rest x

private def embedBinCore? {tyL tyR tyOut : BridgeTy}
    (ol or_ : Option (Σ ty, BridgeTerm ty))
    (mk : BridgeTerm tyL → BridgeTerm tyR → BridgeTerm tyOut) :
    Option (Σ ty, BridgeTerm ty) :=
  match ol, or_ with
  | some ⟨tyL', tl⟩, some ⟨tyR', tr⟩ =>
      if hL : tyL' = tyL then
        if hR : tyR' = tyR then
          let term := mk (hL ▸ tl) (hR ▸ tr)
          if term.noOuterClobber then some ⟨tyOut, term⟩ else none
        else none
      else none
  | _, _ => none

/-- Embeds an expression from `LeanRuby.CoreToRuby.Expr` into the verified
scalar/boolean/branch/`let` `BridgeTerm` fragment if and only if every node lies
inside the proved boundary (including `noOuterClobber` and `> 0` divisor for
division/modulo). Fails closed (`none`) on strings, lists, ADTs, function calls,
and non-positive/symbolic divisors. -/
def embedPureCore?Fuel :
    Nat → List (String × BridgeTy) → LeanRuby.CoreToRuby.Expr → Option (Σ ty, BridgeTerm ty)
  | 0, _, _ => none
  | _ + 1, _, .lit (.int n) => some ⟨.int, .intLit n⟩
  | _ + 1, _, .lit (.bool b) => some ⟨.bool, .boolLit b⟩
  | _ + 1, ctx, .var x =>
      match ctxLookup? ctx x with
      | some ty => some ⟨ty, .var ty x⟩
      | none => none
  | fuel + 1, ctx, .prim .intNeg [e] =>
      match embedPureCore?Fuel fuel ctx e with
      | some ⟨.int, te⟩ => some ⟨.int, .neg te⟩
      | _ => none
  | fuel + 1, ctx, .prim .boolNot [e] =>
      match embedPureCore?Fuel fuel ctx e with
      | some ⟨.bool, te⟩ => some ⟨.bool, .boolNot te⟩
      | _ => none
  | fuel + 1, ctx, .prim .intAdd [l, r] =>
      embedBinCore? (embedPureCore?Fuel fuel ctx l) (embedPureCore?Fuel fuel ctx r) BridgeTerm.add
  | fuel + 1, ctx, .prim .intSub [l, r] =>
      embedBinCore? (embedPureCore?Fuel fuel ctx l) (embedPureCore?Fuel fuel ctx r) BridgeTerm.sub
  | fuel + 1, ctx, .prim .intMul [l, r] =>
      embedBinCore? (embedPureCore?Fuel fuel ctx l) (embedPureCore?Fuel fuel ctx r) BridgeTerm.mul
  | fuel + 1, ctx, .prim .intEdiv [l, .lit (.int d)] =>
      if 0 < d then
        match embedPureCore?Fuel fuel ctx l with
        | some ⟨.int, tl⟩ => some ⟨.int, .divPos tl (Int.toNat (d - 1))⟩
        | _ => none
      else none
  | fuel + 1, ctx, .prim .intEmod [l, .lit (.int d)] =>
      if 0 < d then
        match embedPureCore?Fuel fuel ctx l with
        | some ⟨.int, tl⟩ => some ⟨.int, .modPos tl (Int.toNat (d - 1))⟩
        | _ => none
      else none
  | fuel + 1, ctx, .prim .intLt [l, r] =>
      embedBinCore? (embedPureCore?Fuel fuel ctx l) (embedPureCore?Fuel fuel ctx r) BridgeTerm.intLt
  | fuel + 1, ctx, .prim .intLe [l, r] =>
      embedBinCore? (embedPureCore?Fuel fuel ctx l) (embedPureCore?Fuel fuel ctx r) BridgeTerm.intLe
  | fuel + 1, ctx, .prim .intEq [l, r] =>
      embedBinCore? (embedPureCore?Fuel fuel ctx l) (embedPureCore?Fuel fuel ctx r) BridgeTerm.intEq
  | fuel + 1, ctx, .prim .boolEq [l, r] =>
      embedBinCore? (embedPureCore?Fuel fuel ctx l) (embedPureCore?Fuel fuel ctx r) BridgeTerm.boolEq
  | fuel + 1, ctx, .prim .boolAnd [l, r] =>
      embedBinCore? (embedPureCore?Fuel fuel ctx l) (embedPureCore?Fuel fuel ctx r) BridgeTerm.boolAnd
  | fuel + 1, ctx, .prim .boolOr [l, r] =>
      embedBinCore? (embedPureCore?Fuel fuel ctx l) (embedPureCore?Fuel fuel ctx r) BridgeTerm.boolOr
  | fuel + 1, ctx, .cases discr
      [{ ctorName := "Bool.true", binders := [], body := tExpr },
       { ctorName := "Bool.false", binders := [], body := fExpr }] none =>
      match embedPureCore?Fuel fuel ctx discr, embedPureCore?Fuel fuel ctx tExpr,
          embedPureCore?Fuel fuel ctx fExpr with
      | some ⟨.bool, tc⟩, some ⟨tyT, tt⟩, some ⟨tyF, tf⟩ =>
          if hty : tyT = tyF then
            let tf' : BridgeTerm tyT := hty ▸ tf
            let term : BridgeTerm tyT := .ite tc tt tf'
            if term.noOuterClobber then some ⟨tyT, term⟩ else none
          else none
      | _, _, _ => none
  | fuel + 1, ctx, .letE x rhs body =>
      match embedPureCore?Fuel fuel ctx rhs with
      | some ⟨tyR, trhs⟩ =>
          match embedPureCore?Fuel fuel ((x, tyR) :: ctx) body with
          | some ⟨_, tbody⟩ =>
              let term := BridgeTerm.letBind x trhs tbody
              if term.noOuterClobber then some ⟨_, term⟩ else none
          | none => none
      | none => none
  | _, _, _ => none

def embedPureCore? (fuel : Nat) (e : LeanRuby.CoreToRuby.Expr) :
    Option (Σ ty, BridgeTerm ty) :=
  embedPureCore?Fuel fuel [] e

private theorem embedBinCore?_sound {tyL tyR tyOut : BridgeTy}
    {ol or_ : Option (Σ ty, BridgeTerm ty)}
    {mk : BridgeTerm tyL → BridgeTerm tyR → BridgeTerm tyOut}
    {l r expected : LeanRuby.CoreToRuby.Expr} {ctx : List (String × BridgeTy)}
    {ty : BridgeTy} {t : BridgeTerm ty}
    (hl : ∀ {ty1} (t1 : BridgeTerm ty1), ol = some ⟨ty1, t1⟩ →
      t1.noOuterClobber = true ∧ (∀ x tyX, (x, tyX) ∈ t1.freeVars → ctxLookup? ctx x = some tyX) ∧
      t1.toStatic = l)
    (hr : ∀ {ty2} (t2 : BridgeTerm ty2), or_ = some ⟨ty2, t2⟩ →
      t2.noOuterClobber = true ∧ (∀ x tyX, (x, tyX) ∈ t2.freeVars → ctxLookup? ctx x = some tyX) ∧
      t2.toStatic = r)
    (hfree : ∀ (a : BridgeTerm tyL) (b : BridgeTerm tyR) x tyX,
      (x, tyX) ∈ (mk a b).freeVars → (x, tyX) ∈ a.freeVars ∨ (x, tyX) ∈ b.freeVars)
    (hstat : ∀ (a : BridgeTerm tyL) (b : BridgeTerm tyR),
      a.toStatic = l → b.toStatic = r → (mk a b).toStatic = expected)
    (h : embedBinCore? ol or_ mk = some ⟨ty, t⟩) :
    t.noOuterClobber = true ∧
    (∀ x tyX, (x, tyX) ∈ t.freeVars → ctxLookup? ctx x = some tyX) ∧
    t.toStatic = expected := by
  cases ol with
  | none => simp [embedBinCore?] at h
  | some p1 =>
      rcases p1 with ⟨tyL', tl⟩
      cases or_ with
      | none => simp [embedBinCore?] at h
      | some p2 =>
          rcases p2 with ⟨tyR', tr⟩
          simp only [embedBinCore?] at h
          split at h
          · subst tyL'
            split at h
            · subst tyR'
              dsimp only at h
              split at h
              · rename_i hno
                cases h
                obtain ⟨_, hfl, hsl⟩ := hl tl rfl
                obtain ⟨_, hfr, hsr⟩ := hr tr rfl
                refine ⟨hno, ?_, hstat tl tr hsl hsr⟩
                intro x tyX hx
                rcases hfree tl tr x tyX hx with h1 | h2
                · exact hfl x tyX h1
                · exact hfr x tyX h2
              · cases h
            · cases h
          · cases h

theorem embedPureCore?Fuel_sound (fuel : Nat) (ctx : List (String × BridgeTy))
    (e : LeanRuby.CoreToRuby.Expr) {ty : BridgeTy} (t : BridgeTerm ty)
    (h : embedPureCore?Fuel fuel ctx e = some ⟨ty, t⟩) :
    t.noOuterClobber = true ∧
    (∀ x tyX, (x, tyX) ∈ t.freeVars → ctxLookup? ctx x = some tyX) ∧
    t.toStatic = e := by
  induction fuel generalizing ctx e ty t with
  | zero => simp [embedPureCore?Fuel] at h
  | succ f ih =>
      cases e with
      | lit litVal =>
          cases litVal with
          | int i =>
              simp only [embedPureCore?Fuel] at h
              have h' := Option.some.inj h; cases h'
              exact ⟨rfl, fun _ _ hm => by simp [BridgeTerm.freeVars] at hm, rfl⟩
          | bool b =>
              simp only [embedPureCore?Fuel] at h
              have h' := Option.some.inj h; cases h'
              exact ⟨rfl, fun _ _ hm => by simp [BridgeTerm.freeVars] at hm, rfl⟩
          | nat _ | string _ | unit | erased =>
              simp [embedPureCore?Fuel] at h
      | var x =>
          simp only [embedPureCore?Fuel] at h
          cases hlu : ctxLookup? ctx x with
          | none => simp [hlu] at h
          | some tyX =>
              simp only [hlu] at h
              have h' := Option.some.inj h; cases h'
              refine ⟨rfl, ?_, rfl⟩
              intro y tyY hm
              simp [BridgeTerm.freeVars] at hm
              rcases hm with ⟨rfl, rfl⟩
              exact hlu
      | prim op args =>
          cases op <;>
            (rcases args with _ | ⟨a, _ | ⟨b, _ | rest⟩⟩ <;>
              try (simp [embedPureCore?Fuel] at h; done))
          all_goals
            try simp only [embedPureCore?Fuel] at h
          · -- intNeg [a]
            cases ha : embedPureCore?Fuel f ctx a with
            | none => simp [ha] at h
            | some p =>
                rcases p with ⟨tyA, ta⟩
                cases tyA <;> simp only [ha] at h
                · have h' := Option.some.inj h; cases h'
                  obtain ⟨hno, hfv, hst⟩ := ih ctx a ta ha
                  exact ⟨hno, hfv, by simp [BridgeTerm.toStatic, hst]⟩
                · cases h
          · -- intAdd [a, b]
            exact embedBinCore?_sound (fun t1 h1 => ih ctx a t1 h1) (fun t2 h2 => ih ctx b t2 h2)
              (fun _ _ _ _ hx => by simpa [BridgeTerm.freeVars] using hx)
              (fun x y hx hy => by simp [BridgeTerm.toStatic, hx, hy]) h
          · -- intSub [a, b]
            exact embedBinCore?_sound (fun t1 h1 => ih ctx a t1 h1) (fun t2 h2 => ih ctx b t2 h2)
              (fun _ _ _ _ hx => by simpa [BridgeTerm.freeVars] using hx)
              (fun x y hx hy => by simp [BridgeTerm.toStatic, hx, hy]) h
          · -- intMul [a, b]
            exact embedBinCore?_sound (fun t1 h1 => ih ctx a t1 h1) (fun t2 h2 => ih ctx b t2 h2)
              (fun _ _ _ _ hx => by simpa [BridgeTerm.freeVars] using hx)
              (fun x y hx hy => by simp [BridgeTerm.toStatic, hx, hy]) h
          · -- intEdiv [a, b]
            cases b with
            | lit l =>
                cases l with
                | int d =>
                    simp only [embedPureCore?Fuel] at h
                    split at h
                    · cases ha : embedPureCore?Fuel f ctx a with
                      | none => simp [ha] at h
                      | some p =>
                          rcases p with ⟨tyA, ta⟩
                          cases tyA <;> simp only [ha] at h
                          · have h' := Option.some.inj h; cases h'
                            obtain ⟨hno, hfv, hst⟩ := ih ctx a ta ha
                            have hd : Int.ofNat (Int.toNat (d - 1)) + 1 = d := by
                              rw [Int.ofNat_eq_natCast, Int.toNat_of_nonneg (by omega)]; omega
                            refine ⟨hno, hfv, ?_⟩
                            simp only [BridgeTerm.toStatic]
                            rw [hst, hd]
                          · cases h
                    · cases h
                | _ => simp [embedPureCore?Fuel] at h
            | _ => simp [embedPureCore?Fuel] at h
          · -- intEmod [a, b]
            cases b with
            | lit l =>
                cases l with
                | int d =>
                    simp only [embedPureCore?Fuel] at h
                    split at h
                    · cases ha : embedPureCore?Fuel f ctx a with
                      | none => simp [ha] at h
                      | some p =>
                          rcases p with ⟨tyA, ta⟩
                          cases tyA <;> simp only [ha] at h
                          · have h' := Option.some.inj h; cases h'
                            obtain ⟨hno, hfv, hst⟩ := ih ctx a ta ha
                            have hd : Int.ofNat (Int.toNat (d - 1)) + 1 = d := by
                              rw [Int.ofNat_eq_natCast, Int.toNat_of_nonneg (by omega)]; omega
                            refine ⟨hno, hfv, ?_⟩
                            simp only [BridgeTerm.toStatic]
                            rw [hst, hd]
                          · cases h
                    · cases h
                | _ => simp [embedPureCore?Fuel] at h
            | _ => simp [embedPureCore?Fuel] at h
          · -- intLe [a, b]
            exact embedBinCore?_sound (fun t1 h1 => ih ctx a t1 h1) (fun t2 h2 => ih ctx b t2 h2)
              (fun _ _ _ _ hx => by simpa [BridgeTerm.freeVars] using hx)
              (fun x y hx hy => by simp [BridgeTerm.toStatic, hx, hy]) h
          · -- intLt [a, b]
            exact embedBinCore?_sound (fun t1 h1 => ih ctx a t1 h1) (fun t2 h2 => ih ctx b t2 h2)
              (fun _ _ _ _ hx => by simpa [BridgeTerm.freeVars] using hx)
              (fun x y hx hy => by simp [BridgeTerm.toStatic, hx, hy]) h
          · -- intEq [a, b]
            exact embedBinCore?_sound (fun t1 h1 => ih ctx a t1 h1) (fun t2 h2 => ih ctx b t2 h2)
              (fun _ _ _ _ hx => by simpa [BridgeTerm.freeVars] using hx)
              (fun x y hx hy => by simp [BridgeTerm.toStatic, hx, hy]) h
          · -- boolNot [a]
            cases ha : embedPureCore?Fuel f ctx a with
            | none => simp [ha] at h
            | some p =>
                rcases p with ⟨tyA, ta⟩
                cases tyA <;> simp only [ha] at h
                · cases h
                · have h' := Option.some.inj h; cases h'
                  obtain ⟨hno, hfv, hst⟩ := ih ctx a ta ha
                  exact ⟨hno, hfv, by simp [BridgeTerm.toStatic, hst]⟩
          · -- boolAnd [a, b]
            exact embedBinCore?_sound (fun t1 h1 => ih ctx a t1 h1) (fun t2 h2 => ih ctx b t2 h2)
              (fun _ _ _ _ hx => by simpa [BridgeTerm.freeVars] using hx)
              (fun x y hx hy => by simp [BridgeTerm.toStatic, hx, hy]) h
          · -- boolOr [a, b]
            exact embedBinCore?_sound (fun t1 h1 => ih ctx a t1 h1) (fun t2 h2 => ih ctx b t2 h2)
              (fun _ _ _ _ hx => by simpa [BridgeTerm.freeVars] using hx)
              (fun x y hx hy => by simp [BridgeTerm.toStatic, hx, hy]) h
          · -- boolEq [a, b]
            exact embedBinCore?_sound (fun t1 h1 => ih ctx a t1 h1) (fun t2 h2 => ih ctx b t2 h2)
              (fun _ _ _ _ hx => by simpa [BridgeTerm.freeVars] using hx)
              (fun x y hx hy => by simp [BridgeTerm.toStatic, hx, hy]) h
      | cases discr alts els =>
          cases els with
          | some _ => simp [embedPureCore?Fuel] at h
          | none =>
              rcases alts with _ | ⟨a1, _ | ⟨a2, _ | rest⟩⟩ <;>
                try (simp [embedPureCore?Fuel] at h; done)
              rcases a1 with ⟨c1, b1, tExpr⟩
              rcases a2 with ⟨c2, b2, fExpr⟩
              rcases b1 with _ | _ <;> rcases b2 with _ | _ <;>
                try (simp [embedPureCore?Fuel] at h; done)
              by_cases hc1 : c1 = "Bool.true"
              · subst hc1
                by_cases hc2 : c2 = "Bool.false"
                · subst hc2
                  simp only [embedPureCore?Fuel] at h
                  cases hdc : embedPureCore?Fuel f ctx discr with
                  | none => simp [hdc] at h
                  | some pc =>
                      rcases pc with ⟨tyC, tc⟩
                      cases tyC <;> simp only [hdc] at h
                      · cases h
                      · cases hdt : embedPureCore?Fuel f ctx tExpr with
                        | none => simp [hdt] at h
                        | some pt =>
                            rcases pt with ⟨tyT, tt⟩
                            cases hdf : embedPureCore?Fuel f ctx fExpr with
                            | none => simp [hdf] at h
                            | some pf =>
                                rcases pf with ⟨tyF, tf⟩
                                simp only [hdt, hdf] at h
                                split at h
                                · subst tyF
                                  dsimp only at h
                                  split at h
                                  · rename_i hno
                                    have h' := Option.some.inj h; cases h'
                                    obtain ⟨_, hfc, hsc⟩ := ih ctx discr tc hdc
                                    obtain ⟨_, hft, hst⟩ := ih ctx tExpr tt hdt
                                    obtain ⟨_, hff, hsf⟩ := ih ctx fExpr tf hdf
                                    refine ⟨hno, ?_, ?_⟩
                                    · intro x tyX hx
                                      simp only [BridgeTerm.freeVars, List.mem_append] at hx
                                      rcases hx with (h1 | h2) | h3
                                      · exact hfc x tyX h1
                                      · exact hft x tyX h2
                                      · exact hff x tyX h3
                                    · simp [BridgeTerm.toStatic, hsc, hst, hsf]
                                  · cases h
                                · cases h
                · simp [embedPureCore?Fuel, hc2] at h
              · simp [embedPureCore?Fuel, hc1] at h
      | letE x rhs body =>
          simp only [embedPureCore?Fuel] at h
          cases hrhs : embedPureCore?Fuel f ctx rhs with
          | none => simp [hrhs] at h
          | some pr =>
              rcases pr with ⟨tyR, trhs⟩
              cases hbody : embedPureCore?Fuel f ((x, tyR) :: ctx) body with
              | none => simp [hrhs, hbody] at h
              | some pb =>
                  rcases pb with ⟨tyB, tbody⟩
                  simp only [hrhs, hbody] at h
                  split at h
                  · rename_i hno
                    have h' := Option.some.inj h; cases h'
                    obtain ⟨_, hfr, hsr⟩ := ih ctx rhs trhs hrhs
                    obtain ⟨_, hfb, hsb⟩ := ih ((x, tyR) :: ctx) body tbody hbody
                    refine ⟨hno, ?_, by simp [BridgeTerm.toStatic, hsr, hsb]⟩
                    intro y tyY hy
                    simp only [BridgeTerm.freeVars, List.mem_append, List.mem_filter] at hy
                    rcases hy with h1 | ⟨h2, hne⟩
                    · exact hfr y tyY h1
                    · have hlu := hfb y tyY h2
                      have hxy : (x == y) = false :=
                        beq_eq_false_iff_ne.mpr (Ne.symm (bne_iff_ne.mp hne))
                      simpa [ctxLookup?, hxy] using hlu
                  · cases h
      | call _ _ | ctor _ _ _ | unreach | proj _ _ => simp [embedPureCore?Fuel] at h

theorem embedPureCore?_sound (fuel : Nat) (e : LeanRuby.CoreToRuby.Expr)
    {ty : BridgeTy} (t : BridgeTerm ty)
    (h : embedPureCore? fuel e = some ⟨ty, t⟩) :
    t.noOuterClobber = true ∧ t.freeVars = [] ∧ t.toStatic = e := by
  obtain ⟨hno, hfv, hst⟩ := embedPureCore?Fuel_sound fuel [] e t h
  refine ⟨hno, List.eq_nil_iff_forall_not_mem.mpr ?_, hst⟩
  intro ⟨x, tyX⟩ hx
  exact absurd (hfv x tyX hx) (by simp [ctxLookup?])

theorem embedPureCore?_three_semantics (fuel : Nat) (e : LeanRuby.CoreToRuby.Expr)
    {ty : BridgeTy} (t : BridgeTerm ty)
    (h : embedPureCore? fuel e = some ⟨ty, t⟩) :
    ∃ (bv : BridgeVal) (mFinal : RubyCore.Machine),
      bv = t.evalVal [] ∧
      MachineWF mFinal ∧
      (∀ cFuel, t.coreHeight ≤ cFuel →
        evalCore {} cFuel [] e = .ok bv.toCore) ∧
      (∀ cFuel, t.coreHeight ≤ cFuel →
        evalRuby {} cFuel [] (compileExpr e) = .ok (compileVal bv.toCore)) ∧
      (∀ mFuel, t.maxSteps + 1 ≤ mFuel →
        RubyCore.Interp.run mFuel (RubyCore.Machine.initOn RubyCore.Booted.heap t.toRubyCore) =
          .value bv.toRubyCore mFinal) := by
  obtain ⟨hno, hclosed, hst⟩ := embedPureCore?_sound fuel e t h
  obtain ⟨bv, mFinal, hbv, hwf, hCore, hRuby, hCesk⟩ := bridgeTerm_three_semantics t hno hclosed
  refine ⟨bv, mFinal, hbv, hwf, ?_, ?_, hCesk⟩
  · intro cFuel hc; simpa [hst] using hCore cFuel hc
  · intro cFuel hc; simpa [hst] using hRuby cFuel hc

theorem embedPureCore?_rejects_strAppend (fuel : Nat) (args : List LeanRuby.CoreToRuby.Expr) :
    embedPureCore? fuel (.prim .strAppend args) = none := by
  cases fuel <;> rfl

theorem embedPureCore?_rejects_listCons (fuel : Nat) (args : List LeanRuby.CoreToRuby.Expr) :
    embedPureCore? fuel (.prim .listCons args) = none := by
  cases fuel <;> rfl

theorem embedPureCore?_rejects_call (fuel : Nat) (fn : String)
    (args : List LeanRuby.CoreToRuby.Expr) :
    embedPureCore? fuel (.call fn args) = none := by
  cases fuel <;> rfl

theorem embedPureCore?_rejects_ctor (fuel : Nat) (tn cn : String)
    (args : List LeanRuby.CoreToRuby.Expr) :
    embedPureCore? fuel (.ctor tn cn args) = none := by
  cases fuel <;> rfl

theorem embedPureCore?_rejects_zero_div (fuel : Nat) (l : LeanRuby.CoreToRuby.Expr) :
    embedPureCore? fuel (.prim .intEdiv [l, .lit (.int 0)]) = none := by
  cases fuel with
  | zero => rfl
  | succ f => simp [embedPureCore?, embedPureCore?Fuel]

end RubyLeanBridge.ScalarBool
