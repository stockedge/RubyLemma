import Std

namespace DeepMonkeyPatch

-- W188: Closed-world dynamic monkey-patching model.
-- Explicit MethodTable, class MRO, inline cache epochs, and BOP flags.
-- All names and proof text are ASCII-only.

abbrev Impl := String

abbrev MethodTable := List (Prod String Impl)

def MethodTable.lookup : MethodTable -> String -> Option Impl
  | [], _ => none
  | (name, impl) :: rest, m =>
      if name = m then some impl else MethodTable.lookup rest m

def MethodTable.define : MethodTable -> String -> Impl -> MethodTable
  | [], name, impl => [(name, impl)]
  | (k, v) :: rest, name, impl =>
      if k = name then (k, impl) :: rest
      else (k, v) :: MethodTable.define rest name impl

def MethodTable.remove : MethodTable -> String -> MethodTable
  | [], _ => []
  | (k, v) :: rest, name =>
      if k = name then MethodTable.remove rest name
      else (k, v) :: MethodTable.remove rest name

def MethodTable.alias (t : MethodTable) (aliasName targetName : String) : MethodTable :=
  match t.lookup targetName with
  | some impl => t.define aliasName impl
  | none => t

theorem MethodTable.lookup_define_self
    (t : MethodTable) (name : String) (impl : Impl) :
    (t.define name impl).lookup name = some impl := by
  induction t with
  | nil => simp [MethodTable.define, MethodTable.lookup]
  | cons entry rest ih =>
      cases entry with
      | mk k v =>
          by_cases hk : k = name
          case pos => simp [MethodTable.define, MethodTable.lookup, hk]
          case neg => simp [MethodTable.define, MethodTable.lookup, hk, ih]

theorem MethodTable.lookup_define_other
    (t : MethodTable) (name other : String) (impl : Impl)
    (h : Not (other = name)) :
    (t.define name impl).lookup other = t.lookup other := by
  have hno : Not (name = other) := fun hEq => h hEq.symm
  induction t with
  | nil => simp [MethodTable.define, MethodTable.lookup, hno]
  | cons entry rest ih =>
      cases entry with
      | mk k v =>
          by_cases hk : k = name
          case pos =>
              simp [MethodTable.define, MethodTable.lookup, hk, hno]
          case neg =>
              by_cases hko : k = other
              case pos =>
                  simp [MethodTable.define, MethodTable.lookup, hko, h]
              case neg =>
                  simp [MethodTable.define, MethodTable.lookup, hk, hko, ih]

theorem MethodTable.lookup_remove_self
    (t : MethodTable) (name : String) :
    (t.remove name).lookup name = none := by
  induction t with
  | nil => simp [MethodTable.remove, MethodTable.lookup]
  | cons entry rest ih =>
      cases entry with
      | mk k v =>
          by_cases hk : k = name
          case pos => simp [MethodTable.remove, hk, ih]
          case neg => simp [MethodTable.remove, MethodTable.lookup, hk, ih]

theorem MethodTable.lookup_remove_other
    (t : MethodTable) (name other : String) (h : Not (other = name)) :
    (t.remove name).lookup other = t.lookup other := by
  have hno : Not (name = other) := fun hEq => h hEq.symm
  induction t with
  | nil => simp [MethodTable.remove, MethodTable.lookup]
  | cons entry rest ih =>
      cases entry with
      | mk k v =>
          by_cases hk : k = name
          case pos =>
              simp [MethodTable.remove, MethodTable.lookup, hk, hno, ih]
          case neg =>
              by_cases hko : k = other
              case pos =>
                  simp [MethodTable.remove, MethodTable.lookup, hko, h]
              case neg =>
                  simp [MethodTable.remove, MethodTable.lookup, hk, hko, ih]

theorem MethodTable.lookup_alias_self
    (t : MethodTable) (aliasName targetName : String) (impl : Impl)
    (h : t.lookup targetName = some impl) :
    (t.alias aliasName targetName).lookup aliasName = some impl := by
  simp [MethodTable.alias, h, MethodTable.lookup_define_self]

theorem alias_method_preserves_old_impl_after_reopen
    (t : MethodTable) (orig target : String) (oldImpl newImpl : Impl)
    (hOld : t.lookup target = some oldImpl)
    (hNe : Not (orig = target)) :
    let t1 := t.alias orig target
    let t2 := t1.define target newImpl
    t2.lookup orig = some oldImpl /\ t2.lookup target = some newImpl := by
  dsimp only
  have hAlias : (t.alias orig target).lookup orig = some oldImpl :=
    MethodTable.lookup_alias_self t orig target oldImpl hOld
  have hPreserve : ((t.alias orig target).define target newImpl).lookup orig =
      (t.alias orig target).lookup orig :=
    MethodTable.lookup_define_other (t.alias orig target) target orig newImpl hNe
  exact And.intro (hPreserve.trans hAlias)
    (MethodTable.lookup_define_self (t.alias orig target) target newImpl)

structure MethodLayer where
  singleton : MethodTable
  prepended : List MethodTable
  own : MethodTable
  included : List MethodTable
  deriving Repr

structure ClassModel where
  layer : MethodLayer
  superclass : List MethodTable
  deriving Repr

def lookupTables : List MethodTable -> String -> Option Impl
  | [], _ => none
  | t :: rest, m =>
      match t.lookup m with
      | some impl => some impl
      | none => lookupTables rest m

def layerLookup (layer : MethodLayer) (m : String) : Option Impl :=
  match layer.singleton.lookup m with
  | some impl => some impl
  | none =>
      match lookupTables layer.prepended m with
      | some impl => some impl
      | none =>
          match layer.own.lookup m with
          | some impl => some impl
          | none => lookupTables layer.included m

def lookupMethod (c : ClassModel) (m : String) : Option Impl :=
  match layerLookup c.layer m with
  | some impl => some impl
  | none => lookupTables c.superclass m

def ClassModel.defineMethod (c : ClassModel) (m : String) (impl : Impl) : ClassModel :=
  { c with layer := { c.layer with own := c.layer.own.define m impl } }

def ClassModel.aliasMethod (c : ClassModel) (aliasName targetName : String) : ClassModel :=
  { c with layer := { c.layer with own := c.layer.own.alias aliasName targetName } }

def ClassModel.removeMethod (c : ClassModel) (m : String) : ClassModel :=
  { c with layer := { c.layer with own := c.layer.own.remove m } }

def ClassModel.prependModule (c : ClassModel) (modTable : MethodTable) : ClassModel :=
  { c with layer := { c.layer with prepended := modTable :: c.layer.prepended } }

def ClassModel.includeModule (c : ClassModel) (modTable : MethodTable) : ClassModel :=
  { c with layer := { c.layer with included := modTable :: c.layer.included } }

def mkClass (singletonTable : MethodTable)
    (prependedTables : List MethodTable)
    (ownTable : MethodTable)
    (includedTables : List MethodTable)
    (superclassTables : List MethodTable) : ClassModel :=
  { layer := { singleton := singletonTable,
               prepended := prependedTables,
               own := ownTable,
               included := includedTables },
    superclass := superclassTables }

theorem mro_precedence_singleton_prepend_class_include
    (singletonTable : MethodTable)
    (prependedTables : List MethodTable)
    (ownTable : MethodTable)
    (includedTables : List MethodTable)
    (superclassTables : List MethodTable)
    (m : String) (impl : Impl) :
    (singletonTable.lookup m = some impl ->
      lookupMethod (mkClass singletonTable prependedTables ownTable
        includedTables superclassTables) m = some impl) /\
    (singletonTable.lookup m = none ->
      lookupTables prependedTables m = some impl ->
      lookupMethod (mkClass singletonTable prependedTables ownTable
        includedTables superclassTables) m = some impl) /\
    (singletonTable.lookup m = none ->
      lookupTables prependedTables m = none ->
      ownTable.lookup m = some impl ->
      lookupMethod (mkClass singletonTable prependedTables ownTable
        includedTables superclassTables) m = some impl) /\
    (singletonTable.lookup m = none ->
      lookupTables prependedTables m = none ->
      ownTable.lookup m = none ->
      lookupTables includedTables m = some impl ->
      lookupMethod (mkClass singletonTable prependedTables ownTable
        includedTables superclassTables) m = some impl) /\
    (singletonTable.lookup m = none ->
      lookupTables prependedTables m = none ->
      ownTable.lookup m = none ->
      lookupTables includedTables m = none ->
      lookupTables superclassTables m = some impl ->
      lookupMethod (mkClass singletonTable prependedTables ownTable
        includedTables superclassTables) m = some impl) := by
  unfold lookupMethod layerLookup mkClass
  cases hS : singletonTable.lookup m with
  | some x => simp_all
  | none =>
      cases hP : lookupTables prependedTables m with
      | some x => simp_all
      | none =>
          cases hO : ownTable.lookup m with
          | some x => simp_all
          | none =>
              cases hI : lookupTables includedTables m with
              | some x => simp_all
              | none => simp_all

inductive IntegerPlusImpl where
  | builtin
  | offset (delta : Int)
  | multiply
  deriving DecidableEq, Repr

def IntegerPlusImpl.apply : IntegerPlusImpl -> Int -> Int -> Int
  | .builtin, a, b => a + b
  | .offset delta, a, b => a + b + delta
  | .multiply, a, b => a * b

structure World where
  cls : ClassModel
  methodState : Nat
  integerPlusBopIntact : Bool
  integerPlusImpl : IntegerPlusImpl
  deriving Repr

def emptyLayer : MethodLayer :=
  { singleton := [], prepended := [], own := [], included := [] }

def emptyClass : ClassModel :=
  { layer := emptyLayer, superclass := [] }

def initialWorld : World :=
  { cls := emptyClass,
    methodState := 0,
    integerPlusBopIntact := true,
    integerPlusImpl := .builtin }

def defineMethod (w : World) (m : String) (impl : Impl) : World :=
  { w with cls := w.cls.defineMethod m impl,
           methodState := w.methodState + 1 }

def aliasMethod (w : World) (aliasName targetName : String) : World :=
  { w with cls := w.cls.aliasMethod aliasName targetName,
           methodState := w.methodState + 1 }

def removeMethod (w : World) (m : String) : World :=
  { w with cls := w.cls.removeMethod m,
           methodState := w.methodState + 1 }

def prependModule (w : World) (modTable : MethodTable) : World :=
  { w with cls := w.cls.prependModule modTable,
           methodState := w.methodState + 1 }

def includeModule (w : World) (modTable : MethodTable) : World :=
  { w with cls := w.cls.includeModule modTable,
           methodState := w.methodState + 1 }

structure InlineCacheEntry where
  version : Nat
  cachedImpl : Option Impl

def lookupWithCache (w : World) (cache : InlineCacheEntry) (m : String) : Option Impl :=
  if cache.version = w.methodState then
    cache.cachedImpl
  else
    lookupMethod w.cls m

def refreshCache (w : World) (m : String) : InlineCacheEntry :=
  { version := w.methodState, cachedImpl := lookupMethod w.cls m }

theorem lookupWithCache_stale
    (w : World) (cache : InlineCacheEntry) (m : String)
    (h : Not (cache.version = w.methodState)) :
    lookupWithCache w cache m = lookupMethod w.cls m := by
  simp [lookupWithCache, h]

theorem inline_cache_invalidated_on_monkeypatch
    (w : World) (m : String) (impl : Impl) (modTable : MethodTable)
    (cache : InlineCacheEntry) (hCache : cache.version = w.methodState) :
    (defineMethod w m impl).methodState = w.methodState + 1 /\
    (aliasMethod w m m).methodState = w.methodState + 1 /\
    (removeMethod w m).methodState = w.methodState + 1 /\
    (prependModule w modTable).methodState = w.methodState + 1 /\
    (includeModule w modTable).methodState = w.methodState + 1 /\
    Not (cache.version = (defineMethod w m impl).methodState) /\
    Not (cache.version = (prependModule w modTable).methodState) /\
    Not (cache.version = (removeMethod w m).methodState) /\
    lookupWithCache (defineMethod w m impl) cache m =
      lookupMethod (defineMethod w m impl).cls m /\
    lookupWithCache (prependModule w modTable) cache m =
      lookupMethod (prependModule w modTable).cls m /\
    lookupWithCache (removeMethod w m) cache m =
      lookupMethod (removeMethod w m).cls m := by
  have hStale : forall w' : World, w'.methodState = w.methodState + 1 ->
      Not (cache.version = w'.methodState) := by
    intro w' hw' hEq
    have h1 : w.methodState = w'.methodState := hCache.symm.trans hEq
    have h2 : w.methodState = w.methodState + 1 := h1.trans hw'
    omega
  have hD : Not (cache.version = (defineMethod w m impl).methodState) :=
    hStale (defineMethod w m impl) rfl
  have hP : Not (cache.version = (prependModule w modTable).methodState) :=
    hStale (prependModule w modTable) rfl
  have hR : Not (cache.version = (removeMethod w m).methodState) :=
    hStale (removeMethod w m) rfl
  have hLD : lookupWithCache (defineMethod w m impl) cache m =
      lookupMethod (defineMethod w m impl).cls m :=
    lookupWithCache_stale (defineMethod w m impl) cache m hD
  have hLP : lookupWithCache (prependModule w modTable) cache m =
      lookupMethod (prependModule w modTable).cls m :=
    lookupWithCache_stale (prependModule w modTable) cache m hP
  have hLR : lookupWithCache (removeMethod w m) cache m =
      lookupMethod (removeMethod w m).cls m :=
    lookupWithCache_stale (removeMethod w m) cache m hR
  exact And.intro rfl
    (And.intro rfl
      (And.intro rfl
        (And.intro rfl
          (And.intro rfl
            (And.intro hD
              (And.intro hP
                (And.intro hR
                  (And.intro hLD
                    (And.intro hLP hLR)))))))))

def optPlusFastPath (a b : Int) : Int := a + b

def optPlusSlowPath (w : World) (a b : Int) : Int :=
  if w.integerPlusBopIntact then a + b else w.integerPlusImpl.apply a b

def optPlus (w : World) (a b : Int) : Int :=
  if w.integerPlusBopIntact then optPlusFastPath a b else optPlusSlowPath w a b

theorem bop_fastpath_sound_when_intact
    (w : World) (h : w.integerPlusBopIntact = true) (a b : Int) :
    optPlusFastPath a b = optPlusSlowPath w a b /\
    optPlus w a b = optPlusSlowPath w a b := by
  simp [optPlusFastPath, optPlusSlowPath, optPlus, h]

def patchIntegerPlus (w : World) (impl : IntegerPlusImpl) : World :=
  { w with integerPlusBopIntact := false,
           integerPlusImpl := impl,
           methodState := w.methodState + 1 }

theorem bop_redefinition_invalidates_fastpath_witness :
    let w0 := initialWorld
    let w1 := patchIntegerPlus w0 (.offset 1)
    w0.integerPlusBopIntact = true /\
    w1.integerPlusBopIntact = false /\
    w1.methodState = w0.methodState + 1 /\
    optPlus w1 2 3 = 6 /\
    optPlusFastPath 2 3 = 5 /\
    optPlusSlowPath w1 2 3 = 6 /\
    (optPlusFastPath 2 3 != optPlusSlowPath w1 2 3) = true := by
  decide

structure PatchSource where
  hasExternalEvalPatch : Bool
  hasDynamicSend : Bool
  hasOpenWorld : Bool

inductive AnalysisResult where
  | checked
  | refuted
  | unknown
  deriving DecidableEq, Repr

def analyzePatchSource (src : PatchSource) : AnalysisResult :=
  if src.hasExternalEvalPatch || src.hasDynamicSend || src.hasOpenWorld then
    AnalysisResult.unknown
  else
    AnalysisResult.checked

theorem unbounded_external_eval_patch_fails_closed
    (src : PatchSource) (h : src.hasExternalEvalPatch = true) :
    analyzePatchSource src = AnalysisResult.unknown /\
    (analyzePatchSource src != AnalysisResult.checked) = true := by
  simp [analyzePatchSource, h]

end DeepMonkeyPatch
