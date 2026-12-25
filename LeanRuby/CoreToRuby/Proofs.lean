import LeanRuby.CoreToRuby.Compile
import LeanRuby.CoreToRuby.Simulation

/-!
# Proofs about `compileProg`

The skeleton of both evaluators is the single `Semantics.eval` (`Semantics.lean`), and its generic
theorems (fuel monotonicity, simulation under a translation) live in `Simulation.lean`. What is
proved here is only what is specific to Lean-to-Ruby:

* `compileSimulation`: the four `Simulation` obligations for `compileLit`, `compilePrimOp` and
  `compileVal`. The substantive one is `compilePrim_sound`: each Lean primitive and its Ruby formula
  agree on successful evaluation, justified by the `*_bridge` lemmas (for example Lean's saturating
  `Nat` subtraction is `max (a - b) 0` on integers).
* `compileProg_sound` (via `compileExpr_sound` / `compileList_sound` / `compileCases_sound`): if
  `evalCore` succeeds then `evalRuby` of the compiled program succeeds with `compileVal` of the same
  result, at the same fuel. Both evaluators are hand-written models defined in this directory.
* `evalCore_fuel_mono` (and `evalRuby_fuel_mono`): a successful result is stable under more fuel.
* `ruby_ok_does_not_imply_core_ok`: the converse of `compileProg_sound` is false for ill-typed Core.

Not proved: any relation between `evalCore` and Lean's own semantics, any relation between `evalRuby`
and real Ruby, anything about the LCNF frontend or the Ruby printer, and the `.error` behavior of the
two evaluators.
-/

namespace LeanRuby.CoreToRuby

theorem compileValList_eq_map (xs : List Val) : compileValList xs = xs.map compileVal := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [compileValList, ih]

theorem nat_sub_bridge (a b : Nat) :
    max ((a : Int) - (b : Int)) 0 = ((a - b : Nat) : Int) := by
  omega

theorem nat_div_bridge (a b : Nat) :
    (if (b : Int) == 0 then (0 : Int) else Int.fdiv (a : Int) (b : Int)) = ((a / b : Nat) : Int) := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hbeq : (((b : Int) == 0) = true) ↔ False := by simp [hb]
    simp only [hbeq, ite_false]
    cases a with
    | zero => simp [Int.fdiv]
    | succ a' =>
      cases b with
      | zero => contradiction
      | succ b' => rfl

theorem nat_mod_bridge (a b : Nat) :
    (if (b : Int) == 0 then (a : Int) else Int.fmod (a : Int) (b : Int)) = ((a % b : Nat) : Int) := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hbeq : (((b : Int) == 0) = true) ↔ False := by simp [hb]
    simp only [hbeq, ite_false]
    cases a with
    | zero => simp [Int.fmod]
    | succ a' =>
      cases b with
      | zero => contradiction
      | succ b' => rfl

theorem int_ediv_bridge (a b : Int) :
    (if b == 0 then (0 : Int) else if b > 0 then Int.fdiv a b else -(Int.fdiv a (-b))) = Int.ediv a b := by
  by_cases hb0 : b = 0
  · subst hb0
    simp only [beq_self_eq_true, ite_true]
    cases a <;> simp [Int.ediv]
  · have hbeq : ((b == 0) = true) ↔ False := by simp [hb0]
    simp only [hbeq, ite_false]
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n =>
        cases n with
        | zero => contradiction
        | succ n' =>
          have hpos : Int.ofNat (n' + 1) > 0 := by
            change ((n' + 1 : Nat) : Int) > 0
            omega
          simp only [hpos, ite_true]
          cases m <;> simp [Int.fdiv, Int.ediv]
      | negSucc n =>
        have hnpos : ¬(Int.negSucc n > 0) := by omega
        simp only [hnpos, ite_false]
        cases m with
        | zero => simp [Int.fdiv, Int.ediv]
        | succ m' => rfl
    | negSucc m =>
      cases b with
      | ofNat n =>
        cases n with
        | zero => contradiction
        | succ n' =>
          have hpos : Int.ofNat (n' + 1) > 0 := by
            change ((n' + 1 : Nat) : Int) > 0
            omega
          simp only [hpos, ite_true]
          rfl
      | negSucc n =>
        have hnpos : ¬(Int.negSucc n > 0) := by omega
        simp only [hnpos, ite_false]
        rfl

theorem int_emod_bridge (a b : Int) :
    (if b == 0 then a else Int.fmod a (Int.ofNat b.natAbs)) = Int.emod a b := by
  by_cases hb0 : b = 0
  · subst hb0
    simp only [beq_self_eq_true, ite_true]
    cases a with
    | ofNat m => simp [Int.emod]
    | negSucc m =>
      change Int.negSucc m = Int.subNatNat 0 (m % 0 + 1)
      simp [Int.subNatNat]
  · have hbeq : ((b == 0) = true) ↔ False := by simp [hb0]
    simp only [hbeq, ite_false]
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n =>
        cases n with
        | zero => contradiction
        | succ n' =>
          cases m <;> simp [Int.fmod, Int.emod, Int.natAbs]
      | negSucc n =>
        cases m <;> simp [Int.fmod, Int.emod, Int.natAbs]
    | negSucc m =>
      cases b with
      | ofNat n =>
        cases n with
        | zero => contradiction
        | succ n' => simp [Int.fmod, Int.emod, Int.natAbs]
      | negSucc n =>
        simp [Int.fmod, Int.emod, Int.natAbs]

theorem nat_pow_bridge (a b : Nat) :
    (if Int.ofNat b < 0 then 0 else Int.ofNat a ^ (Int.ofNat b).toNat) = Int.ofNat (a ^ b) := by
  rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
  have h : ¬((b : Int) < 0) := Int.not_lt.mpr (Int.natCast_nonneg b)
  simp [h]

theorem nat_shr_bridge (a b : Nat) :
    (if Int.ofNat b < 0 then Int.ofNat a * Int.ofNat (2 ^ (-Int.ofNat b).toNat)
     else Int.fdiv (Int.ofNat a) (Int.ofNat (2 ^ (Int.ofNat b).toNat))) = Int.ofNat (a >>> b) := by
  have h : ¬(Int.ofNat b < 0) := by
    rw [Int.ofNat_eq_natCast]
    exact Int.not_lt.mpr (Int.natCast_nonneg b)
  simp only [h, ite_false]
  have hto : (Int.ofNat b).toNat = b := rfl
  rw [hto, Nat.shiftRight_eq_div_pow]
  have hp : (2 ^ b : Nat) > 0 := Nat.pow_pos (by decide)
  cases a with
  | zero => simp [Int.fdiv]
  | succ _ =>
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp) with ⟨k, hk⟩
    rw [hk]
    rfl

theorem nat_shl_bridge (a b : Nat) :
    (if Int.ofNat b < 0 then Int.fdiv (Int.ofNat a) (Int.ofNat (2 ^ (-Int.ofNat b).toNat))
     else Int.ofNat a * Int.ofNat (2 ^ (Int.ofNat b).toNat)) = Int.ofNat (a <<< b) := by
  have h : ¬(Int.ofNat b < 0) := by
    rw [Int.ofNat_eq_natCast]
    exact Int.not_lt.mpr (Int.natCast_nonneg b)
  simp only [h, ite_false]
  have hto : (Int.ofNat b).toNat = b := rfl
  rw [hto, Nat.shiftLeft_eq]
  rfl

theorem int_abs_bridge (a : Int) :
    (if a < 0 then -a else a) = Int.ofNat a.natAbs := by
  cases a with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast]
    simp [Int.not_lt.mpr (Int.natCast_nonneg m)]
  | negSucc m =>
    have h : Int.negSucc m < 0 := Int.negSucc_lt_zero m
    simp [h, Int.natAbs]

theorem int_toNat_bridge (a : Int) :
    max a 0 = Int.ofNat a.toNat := by
  cases a with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast]
    simp only [Int.toNat]
    change max (m : Int) 0 = (m : Int)
    omega
  | negSucc m =>
    simp only [Int.toNat, Int.ofNat_eq_natCast]
    change max (-(m + 1 : Int)) 0 = 0
    omega

theorem compileVal_view (v : Val) :
    RVal.view (compileVal v) = (Val.view v).map compileVal := by
  cases v with
  | nat n => rfl
  | int i => rfl
  | bool b => rfl
  | string s => rfl
  | unit => rfl
  | list xs =>
    cases xs with
    | nil => rfl
    | cons h t => rfl
  | option o =>
    cases o with
    | none => rfl
    | some x => rfl
  | ctor tn cn fs => simp [compileVal, RVal.view, Val.view, ValueView.map, compileValList_eq_map]

private theorem compileStringListPrim_sound (op : PrimOp) (args : List Val) (res : Val)
    (h : evalPrim op args = .ok res)
    (hop : op = .strStartsWith ∨ op = .strEndsWith ∨ op = .strContains ∨
           op = .listNil ∨ op = .listCons ∨ op = .listReverse ∨ op = .listAppend ∨ op = .listLen ∨
           op = .optNone ∨ op = .optSome) :
    evalRPrim (compilePrimOp op) (compileValList args) = .ok (compileVal res) := by
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · simp [evalPrim] at h
    · simp [evalPrim] at h
    · cases a with
      | string sa =>
        cases b with
        | string sb => simp only [evalPrim, Except.ok.injEq] at h; subst h; rfl
        | _ => simp [evalPrim] at h
      | _ => simp [evalPrim] at h
    · simp [evalPrim] at h
  · rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · simp [evalPrim] at h
    · simp [evalPrim] at h
    · cases a with
      | string sa =>
        cases b with
        | string sb => simp only [evalPrim, Except.ok.injEq] at h; subst h; rfl
        | _ => simp [evalPrim] at h
      | _ => simp [evalPrim] at h
    · simp [evalPrim] at h
  · rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · simp [evalPrim] at h
    · simp [evalPrim] at h
    · cases a with
      | string sa =>
        cases b with
        | string sb => simp only [evalPrim, Except.ok.injEq] at h; subst h; rfl
        | _ => simp [evalPrim] at h
      | _ => simp [evalPrim] at h
    · simp [evalPrim] at h
  · rcases args with _ | _ <;> try (simp [evalPrim] at h; done)
    simp [evalPrim] at h; subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  · rcases args with _ | ⟨hd, _ | ⟨tl, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases tl <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  · rcases args with _ | ⟨xs, _ | _⟩ <;> try (simp [evalPrim] at h; done)
    cases xs <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal, compileValList_eq_map, List.map_reverse]
  · rcases args with _ | ⟨xs, _ | ⟨ys, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases xs <;> cases ys <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal, compileValList_eq_map, List.map_append]
  · rcases args with _ | ⟨xs, _ | _⟩ <;> try (simp [evalPrim] at h; done)
    cases xs <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal, compileValList_eq_map]
  · rcases args with _ | _ <;> try (simp [evalPrim] at h; done)
    simp [evalPrim] at h; subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  · rcases args with _ | ⟨v, _ | _⟩ <;> try (simp [evalPrim] at h; done)
    simp [evalPrim] at h; subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]

set_option maxHeartbeats 1000000 in
theorem compilePrim_sound (op : PrimOp) (args : List Val) (res : Val)
    (h : evalPrim op args = .ok res) :
    evalRPrim (compilePrimOp op) (compileValList args) = .ok (compileVal res) := by
  cases op with
  | natAdd =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a <;> cases b <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  | natSub =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a <;> cases b <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal, nat_sub_bridge]
  | natMul =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a <;> cases b <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  | natDiv =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a with
    | nat na =>
      cases b with
      | nat nb =>
        simp only [evalPrim, Except.ok.injEq] at h
        subst h
        have hBridge := nat_div_bridge na nb
        simpa [compilePrimOp, compileValList, evalRPrim, compileVal] using hBridge
      | _ => simp [evalPrim] at h
    | _ => simp [evalPrim] at h
  | natMod =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a with
    | nat na =>
      cases b with
      | nat nb =>
        simp only [evalPrim, Except.ok.injEq] at h
        subst h
        have hBridge := nat_mod_bridge na nb
        simpa [compilePrimOp, compileValList, evalRPrim, compileVal] using hBridge
      | _ => simp [evalPrim] at h
    | _ => simp [evalPrim] at h
  | natPow =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a with
    | nat na =>
      cases b with
      | nat nb =>
        simp only [evalPrim, Except.ok.injEq] at h
        subst h
        have hBridge := nat_pow_bridge na nb
        simpa [compilePrimOp, compileValList, evalRPrim, compileVal] using hBridge
      | _ => simp [evalPrim] at h
    | _ => simp [evalPrim] at h
  | natShiftRight =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a with
    | nat na =>
      cases b with
      | nat nb =>
        simp only [evalPrim, Except.ok.injEq] at h
        subst h
        have hBridge := nat_shr_bridge na nb
        simpa [compilePrimOp, compileValList, evalRPrim, compileVal] using hBridge
      | _ => simp [evalPrim] at h
    | _ => simp [evalPrim] at h
  | natShiftLeft =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a with
    | nat na =>
      cases b with
      | nat nb =>
        simp only [evalPrim, Except.ok.injEq] at h
        subst h
        have hBridge := nat_shl_bridge na nb
        simpa [compilePrimOp, compileValList, evalRPrim, compileVal] using hBridge
      | _ => simp [evalPrim] at h
    | _ => simp [evalPrim] at h
  | natLe =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a <;> cases b <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  | natLt =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a <;> cases b <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  | natEq =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a <;> cases b <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]; omega
  | intOfNat =>
    rcases args with _ | ⟨a, _ | _⟩ <;> try (simp [evalPrim] at h; done)
    cases a <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  | intNeg =>
    rcases args with _ | ⟨a, _ | _⟩ <;> try (simp [evalPrim] at h; done)
    cases a <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  | intAdd =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a <;> cases b <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  | intSub =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a <;> cases b <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  | intMul =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a <;> cases b <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  | intEdiv =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a with
    | int ia =>
      cases b with
      | int ib =>
        simp only [evalPrim, Except.ok.injEq] at h
        subst h
        have hBridge := int_ediv_bridge ia ib
        simpa [compilePrimOp, compileValList, evalRPrim, compileVal] using hBridge
      | _ => simp [evalPrim] at h
    | _ => simp [evalPrim] at h
  | intEmod =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a with
    | int ia =>
      cases b with
      | int ib =>
        simp only [evalPrim, Except.ok.injEq] at h
        subst h
        have hBridge := int_emod_bridge ia ib
        simpa [compilePrimOp, compileValList, evalRPrim, compileVal] using hBridge
      | _ => simp [evalPrim] at h
    | _ => simp [evalPrim] at h
  | intNatAbs =>
    rcases args with _ | ⟨a, _ | _⟩ <;> try (simp [evalPrim] at h; done)
    cases a with
    | int ia =>
      simp only [evalPrim, Except.ok.injEq] at h
      subst h
      have hBridge := int_abs_bridge ia
      simp [compilePrimOp, compileValList, evalRPrim, compileVal, hBridge]
    | _ => simp [evalPrim] at h
  | intToNat =>
    rcases args with _ | ⟨a, _ | _⟩ <;> try (simp [evalPrim] at h; done)
    cases a with
    | int ia =>
      simp only [evalPrim, Except.ok.injEq] at h
      subst h
      simp [compilePrimOp, compileValList, evalRPrim, compileVal]
    | _ => simp [evalPrim] at h
  | intLe =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a <;> cases b <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  | intLt =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a <;> cases b <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  | intEq =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a <;> cases b <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  | boolNot =>
    rcases args with _ | ⟨a, _ | _⟩ <;> try (simp [evalPrim] at h; done)
    cases a <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  | boolAnd =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a <;> cases b <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  | boolOr =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a <;> cases b <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  | boolEq =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a <;> cases b <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  | strAppend =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a <;> cases b <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  | strEq =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a <;> cases b <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  | strLen =>
    rcases args with _ | ⟨a, _ | _⟩ <;> try (simp [evalPrim] at h; done)
    cases a <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  | strByteSize =>
    rcases args with _ | ⟨a, _ | _⟩ <;> try (simp [evalPrim] at h; done)
    cases a <;> simp [evalPrim] at h
    subst h; simp [compilePrimOp, compileValList, evalRPrim, compileVal]
  | strStartsWith => exact compileStringListPrim_sound .strStartsWith args res h (Or.inl rfl)
  | strEndsWith => exact compileStringListPrim_sound .strEndsWith args res h (Or.inr (Or.inl rfl))
  | strContains => exact compileStringListPrim_sound .strContains args res h (Or.inr (Or.inr (Or.inl rfl)))
  | strDeleteSuffix =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [evalPrim] at h; done)
    cases a with
    | string sa =>
      cases b with
      | string sb =>
        simp only [evalPrim, Except.ok.injEq] at h
        subst h
        simp only [compilePrimOp, compileValList, evalRPrim, compileVal]
      | _ => simp [evalPrim] at h
    | _ => simp [evalPrim] at h
  | strBlank =>
    rcases args with _ | ⟨value, _ | _⟩ <;> try (simp [evalPrim] at h; done)
    cases value with
    | string s =>
      simp only [evalPrim, Except.ok.injEq] at h
      subst h
      rfl
    | _ => simp [evalPrim] at h
  | intToStr =>
    rcases args with _ | ⟨a, _ | _⟩
    · simp [evalPrim] at h
    · cases a with
      | int ia =>
        simp only [evalPrim, Except.ok.injEq] at h
        subst h; rfl
      | _ => simp [evalPrim] at h
    · simp [evalPrim] at h
  | boolToStr =>
    rcases args with _ | ⟨a, _ | _⟩
    · simp [evalPrim] at h
    · cases a with
      | bool ba =>
        simp only [evalPrim, Except.ok.injEq] at h
        subst h; cases ba <;> rfl
      | _ => simp [evalPrim] at h
    · simp [evalPrim] at h
  | listNil => exact compileStringListPrim_sound .listNil args res h (by simp)
  | listCons => exact compileStringListPrim_sound .listCons args res h (by simp)
  | listReverse => exact compileStringListPrim_sound .listReverse args res h (by simp)
  | listAppend => exact compileStringListPrim_sound .listAppend args res h (by simp)
  | listLen => exact compileStringListPrim_sound .listLen args res h (by simp)
  | optNone => exact compileStringListPrim_sound .optNone args res h (by simp)
  | optSome => exact compileStringListPrim_sound .optSome args res h (by simp)

/-- String prefix evaluation is preserved by the Core-to-Ruby primitive mapping. -/
theorem compile_strStartsWith_sound (args : List Val) (res : Val)
    (h : evalPrim .strStartsWith args = .ok res) :
    evalRPrim (compilePrimOp .strStartsWith) (compileValList args) = .ok (compileVal res) :=
  compilePrim_sound .strStartsWith args res h

/-- String suffix evaluation is preserved by the Core-to-Ruby primitive mapping. -/
theorem compile_strEndsWith_sound (args : List Val) (res : Val)
    (h : evalPrim .strEndsWith args = .ok res) :
    evalRPrim (compilePrimOp .strEndsWith) (compileValList args) = .ok (compileVal res) :=
  compilePrim_sound .strEndsWith args res h

/-- String substring evaluation is preserved by the Core-to-Ruby primitive mapping. -/
theorem compile_strContains_sound (args : List Val) (res : Val)
    (h : evalPrim .strContains args = .ok res) :
    evalRPrim (compilePrimOp .strContains) (compileValList args) = .ok (compileVal res) :=
  compilePrim_sound .strContains args res h


/-- Everything `compileProg` needs beyond the shared skeleton: literals, primitives, constructor
application and value observation commute with `compileVal`. -/
theorem compileSimulation :
    Simulation coreSemantics rubySemantics compileLit compilePrimOp compileVal where
  lit l := by cases l <;> rfl
  prim op args v h := by
    rw [← compileValList_eq_map]
    exact compilePrim_sound op args v h
  view := compileVal_view
  ofCtor typeName ctorName fields := by
    simp only [coreSemantics, rubySemantics, compileVal, compileValList_eq_map]

theorem compileExpr_sound
    (prog : Prog) (fuel : Nat) (env : Env) (e : Expr) (v : Val)
    (hEval : evalCore prog fuel env e = .ok v) :
    evalRuby (compileProg prog) fuel (compileEnv env) (compileExpr e) = .ok (compileVal v) :=
  compileSimulation.eval_ok prog fuel env e v hEval

theorem compileList_sound
    (prog : Prog) (fuel : Nat) (env : Env) (es : List Expr) (vs : List Val)
    (hEval : evalList prog fuel env es = .ok vs) :
    evalRubyList (compileProg prog) fuel (compileEnv env) (compileExprList es) =
      .ok (compileValList vs) := by
  rw [compileValList_eq_map]
  exact compileSimulation.evalList_ok prog fuel env es vs hEval

theorem compileCases_sound
    (prog : Prog) (fuel : Nat) (env : Env) (dv : Val)
    (arms : List (CaseArm Expr)) (default? : Option Expr) (v : Val)
    (hEval : evalCases prog fuel env dv arms default? = .ok v) :
    evalRubyCases (compileProg prog) fuel (compileEnv env) (compileVal dv)
      (compileArms arms) (compileOptExpr default?) = .ok (compileVal v) :=
  compileSimulation.evalCases_ok prog fuel env dv arms default? v hEval

/-- Core-to-Ruby-AST soundness theorem (success direction):
    for any program `prog`, function `fn`, fuel, and closed argument expressions `args`,
    if Core IR evaluation succeeds with `v`, then evaluating the compiled Ruby AST method
    with the same fuel on compiled arguments succeeds with `compileVal v`. -/
theorem compileProg_sound
    (prog : Prog) (fuel : Nat) (fn : String) (args : List Expr) (v : Val)
    (hEval : evalCore prog (fuel + 1) [] (.call fn args) = .ok v) :
    evalRuby (compileProg prog) (fuel + 1) [] (.send fn (compileExprList args)) = .ok (compileVal v) :=
  compileExpr_sound prog (fuel + 1) [] (.call fn args) v hEval

/-- Fuel exhaustion has the same explicit result on both sides of the compiler.
This covers only the evaluator's zero-fuel boundary; it does not establish equivalence for other
runtime errors or for real Ruby execution. -/
theorem compileExpr_zero_fuel_error
    (prog : Prog) (env : Env) (e : Expr) :
    evalCore prog 0 env e = .error "out of fuel" ∧
      evalRuby (compileProg prog) 0 (compileEnv env) (compileExpr e) = .error "out of fuel" := by
  constructor <;> simp [evalCore, coreSemantics, evalRuby, rubySemantics, Semantics.eval]

/-- An argument-free call to an absent declaration produces the same failure on both sides.
`Program.map` preserves declaration names, so this covers the missing-function branch only; it does
not claim error equivalence for primitive type/arity failures. -/
theorem compileUnknownCall_error
    (prog : Prog) (fuel : Nat) (fn : String)
    (hMissing : prog.findDecl? fn = none) :
    evalCore prog (fuel + 1) [] (.call fn []) = .error s!"unknown function: {fn}" ∧
      evalRuby (compileProg prog) (fuel + 1) [] (.call fn []) = .error s!"unknown function: {fn}" := by
  have hCompiledMissing : (compileProg prog).findDecl? fn = none := by
    simpa [compileProg, Program.map, Program.findDecl?, Definition.map] using hMissing
  constructor
  · simp [evalCore, coreSemantics, Semantics.eval, Semantics.evalList, bind, Except.bind, hMissing]
  · simp [evalRuby, rubySemantics, Semantics.eval, Semantics.evalList, bind, Except.bind, hCompiledMissing]

/-- `.erased` (erased proof placeholder) compiles to Ruby `.nil` and evaluates to `.nil`. -/
theorem proof_erasure_unit (prog : Prog) (fuel : Nat) (env : Env) :
    evalRuby (compileProg prog) (fuel + 1) (compileEnv env) (compileExpr .erased) = .ok .nil := by
  simp [Expr.erased, Term.map, compileLit, rubySemantics, evalRLit, Semantics.eval]

/-- Toy sanity check, not a result about real programs: for a hand-written Core expression
    `total - used` (not the lowered `Examples.PaidLeave.remainingLeave`), the compiled Ruby AST
    evaluates to `(total - used : Nat)`, which lies in `[0, total]`. -/
theorem handwritten_natSub_expr_ruby_result_bounded (total used : Nat) :
    let coreExpr : Expr := .prim .natSub [.var "total", .var "used"]
    let env : Env := [("total", .nat total), ("used", .nat used)]
    ∃ r : Int,
      evalRuby (compileProg {}) 2 (compileEnv env) (compileExpr coreExpr) = .ok (.int r) ∧
      r = ((total - used : Nat) : Int) ∧
      0 ≤ r ∧ r ≤ (total : Int) := by
  refine ⟨((total - used : Nat) : Int), ?_, rfl, by omega, by omega⟩
  have hCore : evalCore {} 2 [("total", .nat total), ("used", .nat used)]
      (.prim .natSub [.var "total", .var "used"]) = .ok (.nat (total - used)) := by
    simp [coreSemantics, Semantics.eval, Semantics.evalList, lookupEnv, evalPrim, bind, Except.bind]
  exact compileExpr_sound {} 2 [("total", .nat total), ("used", .nat used)]
    (.prim .natSub [.var "total", .var "used"]) (.nat (total - used)) hCore

/-- The converse of `compileProg_sound` does not hold: `Core` rejects an ill-typed primitive call
    (`natAdd` on `Int` literals) while the Ruby model happily adds the integers. Hence Ruby-model success
    does not imply Core success, and the soundness theorems say nothing about Core `.error` results
    (they preserve successes only). -/
theorem ruby_ok_does_not_imply_core_ok :
    ∃ (prog : Prog) (fuel : Nat) (e : Expr) (rv : RVal),
      evalRuby (compileProg prog) fuel [] (compileExpr e) = .ok rv ∧
      ∃ msg, evalCore prog fuel [] e = .error msg := by
  refine ⟨{}, 3, .prim .natAdd [.lit (.int 1), .lit (.int 2)], .int 3, ?_, ?_⟩
  · simp [Term.map, Term.mapList, compileLit, compilePrimOp, rubySemantics, evalRLit, evalRPrim,
      Semantics.eval, Semantics.evalList, bind, Except.bind]
  · simp [coreSemantics, evalLit, evalPrim, Semantics.eval, Semantics.evalList, bind, Except.bind]

/-- Fuel only bounds recursion depth: once `evalCore` succeeds, more fuel changes nothing. -/
theorem evalCore_fuel_mono
    (prog : Prog) (env : Env) (e : Expr) (v : Val) {fuel fuel' : Nat}
    (hFuel : fuel ≤ fuel')
    (h : evalCore prog fuel env e = .ok v) :
    evalCore prog fuel' env e = .ok v :=
  coreSemantics.eval_fuel_mono prog env e v hFuel h

theorem evalRuby_fuel_mono
    (prog : RProgram) (env : REnv) (e : RExpr) (v : RVal) {fuel fuel' : Nat}
    (hFuel : fuel ≤ fuel')
    (h : evalRuby prog fuel env e = .ok v) :
    evalRuby prog fuel' env e = .ok v :=
  rubySemantics.eval_fuel_mono prog env e v hFuel h

/-! ## Observational equivalence and explicit value boundaries -/

/-- `Nat n` and `Int (n : Int)` compile to the same Ruby `Integer`. Every observation made after
`compileVal` therefore cannot distinguish them; the boundary must rely on static types. -/
theorem compileVal_nat_int_indistinguishable (n : Nat) :
    compileVal (.nat n) = compileVal (.int (Int.ofNat n)) := rfl

/-- `unit` and an erased proof placeholder both compile to the literal Ruby `nil`. -/
theorem compileLit_unit_erased_same : compileLit .unit = compileLit .erased := rfl

/-- Observational equivalence for the shared Core → Ruby subset: a Core result and a Ruby-AST
result are equivalent when they both succeed with the same compiled value. Fuel and the internal
`Nat`/`Int` tag are intentionally not observable. -/
def ObservationalEq (core : Except String Val) (ruby : Except String RVal) : Prop :=
  ∃ value, core = .ok value ∧ ruby = .ok (compileVal value)

theorem compile_observational
    (prog : Prog) (fuel : Nat) (env : Env) (e : Expr) (value : Val)
    (h : evalCore prog fuel env e = .ok value) :
    ObservationalEq (evalCore prog fuel env e)
      (evalRuby (compileProg prog) fuel (compileEnv env) (compileExpr e)) :=
  ⟨value, h, compileExpr_sound prog fuel env e value h⟩

/-- The observation function used by the round-trip and emitter validators: only a successful
Ruby value is observable; errors and resource limits are not observational equality. -/
def Observe (result : Except String RVal) : Option RVal :=
  match result with
  | .ok value => some value
  | .error _ => none

theorem observe_compile_success
    (prog : Prog) (fuel : Nat) (env : Env) (e : Expr) (value : Val)
    (h : evalCore prog fuel env e = .ok value) :
    Observe (evalRuby (compileProg prog) fuel (compileEnv env) (compileExpr e)) =
      some (compileVal value) := by
  simp [Observe, compileExpr_sound prog fuel env e value h]

/-- Two ill-typed Core evaluations and two `none` observations are not observational equality:
`Observe` has no value to compare. -/
theorem observe_error_not_a_value (message : String) :
    Observe (.error message : Except String RVal) = none := rfl

end LeanRuby.CoreToRuby
