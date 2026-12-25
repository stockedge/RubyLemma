import Books.Metatheory.Framing.RootFrameMethod

/-! Iterator framing, placed after method framing because its proof reuses the
   dispatch walker and is needed by native iterator entry points. -/
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
namespace RubyCore.Proof.Root
open Builtins Interp

@[simp, rootFrameLem] theorem allocArr_activeEnumerator (m : Machine) (xs : Array Value) :
    (Builtins.allocArr m xs).2.activeEnumerator = m.activeEnumerator := rfl

@[rootFrameLem] theorem pushRootK_kont_cons (K : List Kont) (m : Machine) (k : Kont) :
    { pushRootK K m with kont := k :: (pushRootK K m).kont } =
      pushRootK K { m with kont := k :: m.kont } := by
  cases ha : m.activeEnumerator <;> simp [pushRootK, ha, List.cons_append]

@[rootFrameLem] theorem iterStep_frame (K : List Kont) (hK : ContextFree K)
    (m : Machine) (cl : Closure) (brk : FrameId) (rest : List (List Value))
    (kind : IterKind) (acc : List Value) (retVal : Value) :
    Interp.iterStep (pushRootK K m) cl brk rest kind acc retVal =
      rootFrameR K (Interp.iterStep m cl brk rest kind acc retVal) := by
  have hLock := hK.hashLockFree
  unfold Interp.iterStep
  root_dispatch_walk K hK
  all_goals (try (rw [foldPair_frame K]))
  all_goals (try (rw [foldPairArray_frame K]))
  all_goals (try (intro p m a; cases a <;> rfl))
  all_goals root_dispatch_walk K hK
  all_goals (try (split <;> root_dispatch_walk K hK))
  all_goals (try (rw [← callClosure_frame K]))
  all_goals (try (congr 1 <;> simp [rootFrameLem, List.cons_append]))
  all_goals (try (ext <;> simp [rootFrameLem, pushRootK_kont_cons, List.cons_append]))
  all_goals (try (split <;> simp_all [rootFrameLem, List.cons_append]))
  all_goals (try (cases ha : m.activeEnumerator <;> simp [pushRootK, ha, List.cons_append]))

@[rootFrameLem] theorem startIter_frame (K : List Kont) (hK : ContextFree K)
    (m : Machine) (recv : Value) (mname : String) (cl : Closure)
    (elemArgs : List (List Value)) (kind : IterKind) (initAcc : List Value)
    (retVal : Value) :
    startIter (pushRootK K m) recv mname cl elemArgs kind initAcc retVal =
      rootFrameR K (startIter m recv mname cl elemArgs kind initAcc retVal) := by
  have hLock := hK.hashLockFree
  unfold startIter
  root_dispatch_walk K hK

end RubyCore.Proof.Root
