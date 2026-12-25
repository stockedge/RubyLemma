import Books.Metatheory.Framing.RootFrameProtocols

/-! Framing reflective and iterator entry points. -/
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
namespace RubyCore.Proof.Root
open Builtins Interp

@[rootFrameLem] theorem blockClosure_frame (K : List Kont) (m : Machine) (v : Option Value) :
    blockClosure? (pushRootK K m) v = blockClosure? m v := rfl

@[rootFrameLem] theorem mixinDefines_frame (K : List Kont) (m : Machine) (k : ObjId) (name : String) :
    mixinDefines (pushRootK K m) k name = mixinDefines m k name := rfl

@[rootFrameLem] theorem raiseUncaughtThrow_frame (K : List Kont) (m : Machine) (tag v : Value) :
    raiseUncaughtThrow (pushRootK K m) tag v = pushRootK K (raiseUncaughtThrow m tag v) := by
  cases ha : m.activeEnumerator <;>
    simp [raiseUncaughtThrow, Builtins.allocStr, Builtins.allocStrEnc, pushRootK, ha]

@[rootFrameLem] theorem unmodeledNamespaceConstant_frame (K : List Kont) (m : Machine)
    (k : ObjId) (name : String) (inherit : Bool) :
    unmodeledNamespaceConstant (pushRootK K m) k name inherit =
      unmodeledNamespaceConstant m k name inherit := rfl

@[rootFrameLem] theorem libraryBodyGate_frame (K : List Kont) (m : Machine) (k : ObjId) :
    libraryBodyGate (pushRootK K m) k = libraryBodyGate m k := rfl

@[simp, rootFrameLem] theorem scanCapturePart_frame (K : List Kont) (subject : String)
    (binary : Bool) (parts : List Value) (m : Machine) (span : Option (Nat × Nat)) :
    Interp.scanCapturePart subject binary (parts, pushRootK K m) span =
      ((Interp.scanCapturePart subject binary (parts, m) span).1,
        pushRootK K (Interp.scanCapturePart subject binary (parts, m) span).2) := by
  cases span <;> simp [Interp.scanCapturePart, allocStrEnc_frame]

@[simp, rootFrameLem] theorem scanCaptureItem_frame (K : List Kont) (m : Machine)
    (caps : Array (Option (Nat × Nat))) (subject : String) (binary : Bool) :
    Interp.scanCaptureItem (pushRootK K m) caps subject binary =
      ((Interp.scanCaptureItem m caps subject binary).1,
        pushRootK K (Interp.scanCaptureItem m caps subject binary).2) := by
  unfold Interp.scanCaptureItem
  dsimp only
  rw [foldPair_frame K (Interp.scanCapturePart subject binary)
    (by intro parts state span; exact scanCapturePart_frame K subject binary parts state span)]
  by_cases h : caps.size <= 1 <;> simp [h, rootFrameLem]

@[simp, rootFrameLem] theorem pushRootK_consKont (K : List Kont) (m : Machine) (k : Kont) :
    pushRootK K {m with kont := k :: m.kont} =
      {pushRootK K m with kont := k :: (pushRootK K m).kont} := by
  cases ha : m.activeEnumerator <;> simp [pushRootK, ha]

@[simp, rootFrameLem] theorem pushRootK_setCtlKont (K : List Kont) (m : Machine)
    (c : Ctl) (k : Kont) :
    pushRootK K {m with ctl := c, kont := k :: m.kont} =
      {pushRootK K m with ctl := c, kont := k :: (pushRootK K m).kont} := by
  cases ha : m.activeEnumerator <;> simp [pushRootK, ha]

@[rootFrameLem] theorem prepareClassFrame_frame (K : List Kont) (m : Machine)
    (k : ObjId) (libraryName : String) (body : Expr) :
    Interp.prepareClassFrame (pushRootK K m) k libraryName body =
      pushRootK K (Interp.prepareClassFrame m k libraryName body) := by
  unfold Interp.prepareClassFrame
  rw [pushRootK_preludeMode, pushRootK_currentFrame]
  cases h : (m.preludeMode || m.currentFrame.libraryOrigin) with
  | false => simp [h, pushRootK_setFramesStack, pushRootK_currentFrame]
  | true =>
    cases hc : m.heap.classPayload? k <;>
      simp [h, hc, pushRootK_setHeap, pushRootK_setFramesStack,
        pushRootK_currentFrame, pushRootK, frameEnumState]

@[rootFrameLem] theorem hasCatcher_frame (K : List Kont) (hK : ContextFree K)
    (m : Machine) (tag : Value) : hasCatcher (pushRootK K m) tag = hasCatcher m tag := by
  unfold hasCatcher
  apply any_rootFrame
  apply hK.any_false
  intro k hk
  cases k <;> simp_all [observedKont]

@[simp, rootFrameLem] theorem respondToUnmodeledLibraryMethod_frame
    (K : List Kont) (m : Machine) (recv : Value) (name : String) :
    Interp.respondToUnmodeledLibraryMethod (pushRootK K m) recv name =
      Interp.respondToUnmodeledLibraryMethod m recv name := rfl

@[simp, rootFrameLem] theorem respondToMethodFound_frame
    (K : List Kont) (m : Machine) (recv : Value) (rest : List Value) (name : String) :
    Interp.respondToMethodFound (pushRootK K m) recv rest name =
      Interp.respondToMethodFound m recv rest name := rfl

@[rootFrameLem] theorem reflectIvarGet_frame (K : List Kont) (hK : ContextFree K) :
    ∀ (m : Machine) (recv : Value) (mname : String) (args : List Value)
  (_blk : Option Value),
  Interp.reflectIvarGet (pushRootK K m) recv mname args _blk = (Interp.reflectIvarGet m recv mname args _blk).map (rootFrameR K) := by
  intros
  unfold RubyCore.Interp.reflectIvarGet
  root_walk K hK

@[rootFrameLem] theorem reflectIvarNames_frame (K : List Kont) (hK : ContextFree K) :
    ∀ (m : Machine) (recv : Value) (_mname : String) (_args : List Value)
  (_blk : Option Value),
  Interp.reflectIvarNames (pushRootK K m) recv _mname _args _blk = (Interp.reflectIvarNames m recv _mname _args _blk).map (rootFrameR K) := by
  intros
  unfold RubyCore.Interp.reflectIvarNames
  root_walk K hK

@[rootFrameLem] theorem reflectCatch_frame (K : List Kont) (hK : ContextFree K) :
    ∀ (m : Machine) (_recv : Value) (_mname : String) (args : List Value)
  (blk : Option Value),
  Interp.reflectCatch (pushRootK K m) _recv _mname args blk = (Interp.reflectCatch m _recv _mname args blk).map (rootFrameR K) := by
  intros
  unfold RubyCore.Interp.reflectCatch
  root_walk K hK

@[rootFrameLem] theorem reflectThrow_frame (K : List Kont) (hK : ContextFree K) :
    ∀ (m : Machine) (_recv : Value) (_mname : String) (args : List Value)
  (_blk : Option Value),
  Interp.reflectThrow (pushRootK K m) _recv _mname args _blk = (Interp.reflectThrow m _recv _mname args _blk).map (rootFrameR K) := by
  intros
  unfold RubyCore.Interp.reflectThrow
  root_walk K hK

@[rootFrameLem] theorem reflectMethodDefined_frame (K : List Kont) (hK : ContextFree K) :
    ∀ (m : Machine) (recv : Value) (mname : String) (args : List Value)
  (_blk : Option Value),
  Interp.reflectMethodDefined (pushRootK K m) recv mname args _blk = (Interp.reflectMethodDefined m recv mname args _blk).map (rootFrameR K) := by
  intros
  unfold RubyCore.Interp.reflectMethodDefined
  root_walk K hK

@[rootFrameLem] theorem reflectRespondTo_frame (K : List Kont) (hK : ContextFree K) :
    ∀ (m : Machine) (recv : Value) (_mname : String) (args : List Value)
  (_blk : Option Value),
  Interp.reflectRespondTo (pushRootK K m) recv _mname args _blk = (Interp.reflectRespondTo m recv _mname args _blk).map (rootFrameR K) := by
  intro m recv mname args blk
  unfold Interp.reflectRespondTo
  cases args with
  | nil => rfl
  | cons nameArg rest =>
    cases hs : symOrStr m nameArg with
    | none => simp [hs]
    | some name =>
      have hsp : symOrStr (pushRootK K m) nameArg = some name := by
        simpa [symOrStr, pushRootK] using hs
      simp only [hs, hsp, respondToUnmodeledLibraryMethod_frame,
        respondToMethodFound_frame]
      all_goals
        repeat (first | split | simp_all [rootFrameR, rootFrameR_next,
          rootFrameR_unsupported, withCtl_frame])


@[rootFrameLem] theorem reflectConstGet_frame (K : List Kont) (hK : ContextFree K) :
    ∀ (m : Machine) (recv : Value) (mname : String) (args : List Value)
  (_blk : Option Value),
  Interp.reflectConstGet (pushRootK K m) recv mname args _blk = (Interp.reflectConstGet m recv mname args _blk).map (rootFrameR K) := by
  intros
  unfold RubyCore.Interp.reflectConstGet
  root_walk K hK

@[rootFrameLem] theorem reflectSingletonClass_frame (K : List Kont) (hK : ContextFree K) :
    ∀ (m : Machine) (recv : Value) (_mname : String) (_args : List Value)
  (_blk : Option Value),
  Interp.reflectSingletonClass (pushRootK K m) recv _mname _args _blk = (Interp.reflectSingletonClass m recv _mname _args _blk).map (rootFrameR K) := by
  intros
  unfold RubyCore.Interp.reflectSingletonClass
  root_walk K hK

@[rootFrameLem] theorem reflectEval_frame (K : List Kont) (hK : ContextFree K) :
    ∀ (m : Machine) (recv : Value) (mname : String) (args : List Value)
  (blk : Option Value), Interp.reflectEval (pushRootK K m) recv mname args blk = (Interp.reflectEval m recv mname args blk).map (rootFrameR K) := by
  intros
  unfold RubyCore.Interp.reflectEval
  root_walk K hK

@[rootFrameLem] theorem doYield_frame (K : List Kont) (hK : ContextFree K) :
    ∀ (m : Machine) (args : List Value),
  Interp.doYield (pushRootK K m) args = rootFrameR K (Interp.doYield m args) := by
  intros
  unfold RubyCore.Interp.doYield
  root_walk K hK

@[rootFrameLem] theorem finishEnumerator_frame (K : List Kont) (hK : ContextFree K) :
    ∀ (m : Machine) (o : ObjId) (result : Value),
  Interp.finishEnumerator (pushRootK K m) o result = rootFrameR K (Interp.finishEnumerator m o result) := by
  intro m o result
  unfold RubyCore.Interp.finishEnumerator
  simp only [enumState_rootFrame, frameEnumState, Option.isNone_map, rootFrameLem]
  split
  · rfl
  · rw [← newStop_rootFrame K]
    congr 1
    cases ha : m.activeEnumerator <;> simp [pushRootK, allocStr, allocStrEnc, ha]

@[rootFrameLem] theorem finishMethodEdit_frame (K : List Kont) (hK : ContextFree K) :
    ∀ (m : Machine) (target : ObjId) (event name : String) (remaining : List MethodEdit)
  (result : Value),
  Interp.finishMethodEdit (pushRootK K m) target event name remaining result = rootFrameR K (Interp.finishMethodEdit m target event name remaining result) := by
  intro m target event name remaining result
  unfold RubyCore.Interp.finishMethodEdit rootFrameR pushRootK
  by_cases hs : m.preludeMode || event.isEmpty
  all_goals cases ha : m.activeEnumerator <;> simp [hs, ha, List.cons_append]

end RubyCore.Proof.Root
