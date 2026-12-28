import Std

namespace GenOpcodeFullBase

/-- Closed-world values for the W91 remaining base-opcode model. -/
inductive Val where
  | nil
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | sym (s : String)
  | ary (xs : List Val)
  | hash (entries : List (Prod String Val))
  | obj (tag : Nat) (fields : List Val)
  | cls (name : String)
  | selfObj
  deriving Repr, BEq

def lookupVal : List (Prod String Val) -> String -> Option Val
  | [], _ => none
  | (k, v) :: rest, name =>
      if k == name then some v else lookupVal rest name

def setVal : List (Prod String Val) -> String -> Val -> List (Prod String Val)
  | [], name, v => [(name, v)]
  | (k, v') :: rest, name, v =>
      if k == name then (name, v) :: rest else (k, v') :: setVal rest name v

def hasVal (xs : List (Prod String Val)) (name : String) : Bool :=
  (lookupVal xs name).isSome

def lookupNat : List (Prod String Nat) -> String -> Option Nat
  | [], _ => none
  | (k, v) :: rest, name =>
      if k == name then some v else lookupNat rest name

def setNat : List (Prod String Nat) -> String -> Nat -> List (Prod String Nat)
  | [], name, v => [(name, v)]
  | (k, v') :: rest, name, v =>
      if k == name then (name, v) :: rest else (k, v') :: setNat rest name v

def setClass : List (Prod String (Option String)) -> String -> Option String ->
    List (Prod String (Option String))
  | [], name, v => [(name, v)]
  | (k, v') :: rest, name, v =>
      if k == name then (name, v) :: rest else (k, v') :: setClass rest name v

/-- Bounded closed-world VM state. -/
structure State where
  stack : List Val
  locals : List Val
  ivars : List (Prod String Val)
  globals : List (Prod String Val)
  cvars : List (Prod String Val)
  consts : List (Prod String Val)
  methods : List (Prod String Nat)
  classes : List (Prod String (Option String))
  onceCache : List (Prod String Val)
  specialVars : List (Prod String Val)
  builtins : List (Prod String Val)
  superChain : List String
  deriving Repr

/-- The remaining 23 base CRuby opcodes under the closed-world model.
    Each carries an explicit open-world/external flag; `true` is rejected. -/
inductive Op where
  | concatarray (openWorld : Bool)
  | splatkw (openWorld : Bool)
  | getglobal (name : String) (openWorld : Bool)
  | setglobal (name : String) (openWorld : Bool)
  | getspecial (key : String) (openWorld : Bool)
  | setspecial (key : String) (openWorld : Bool)
  | getclassvariable (name : String) (openWorld : Bool)
  | setclassvariable (name : String) (openWorld : Bool)
  | getconstant (name : String) (openWorld : Bool)
  | setconstant (name : String) (openWorld : Bool)
  | optGetconstantPath (name : String) (openWorld : Bool)
  | defined (kind : String) (openWorld : Bool)
  | definedivar (name : String) (openWorld : Bool)
  | once (key : String) (openWorld : Bool)
  | putspecialobject (which : Nat) (openWorld : Bool)
  | defineclass (name : String) (superName : String) (openWorld : Bool)
  | definemethod (name : String) (arity : Nat) (openWorld : Bool)
  | definesmethod (name : String) (arity : Nat) (openWorld : Bool)
  | invokesuper (name : String) (openWorld : Bool)
  | invokesuperforward (name : String) (openWorld : Bool)
  | invokebuiltin (name : String) (openWorld : Bool)
  | optInvokebuiltinDelegate (name : String) (openWorld : Bool)
  | optInvokebuiltinDelegateLeave (name : String) (openWorld : Bool)

def isOpen : Op -> Bool
  | .concatarray b => b
  | .splatkw b => b
  | .getglobal _ b => b
  | .setglobal _ b => b
  | .getspecial _ b => b
  | .setspecial _ b => b
  | .getclassvariable _ b => b
  | .setclassvariable _ b => b
  | .getconstant _ b => b
  | .setconstant _ b => b
  | .optGetconstantPath _ b => b
  | .defined _ b => b
  | .definedivar _ b => b
  | .once _ b => b
  | .putspecialobject _ b => b
  | .defineclass _ _ b => b
  | .definemethod _ _ b => b
  | .definesmethod _ _ b => b
  | .invokesuper _ b => b
  | .invokesuperforward _ b => b
  | .invokebuiltin _ b => b
  | .optInvokebuiltinDelegate _ b => b
  | .optInvokebuiltinDelegateLeave _ b => b

def valName : Val -> String
  | .str s => s
  | .sym s => s
  | _ => ""

def isDefined (st : State) (kind name : String) : Bool :=
  match kind with
  | "global" => hasVal st.globals name
  | "cvar" => hasVal st.cvars name
  | "const" => hasVal st.consts name
  | "ivar" => hasVal st.ivars name
  | "method" => (lookupNat st.methods name).isSome
  | _ => false

def resolveSuper (st : State) (name : String) : Option String :=
  match st.superChain with
  | [] => none
  | cls :: _ =>
      match lookupNat st.methods name with
      | some _ => some cls
      | none => none

def splatKwVal (entries : List (Prod String Val)) : Val :=
  .ary (entries.map (fun kv => .ary [.sym kv.1, kv.2]))

/-- Pure closed-world step semantics for the 23 opcodes. -/
def stepClosed (st : State) : Op -> Option State
  | .concatarray _ =>
      match st.stack with
      | .ary ys :: .ary xs :: rest =>
          some { st with stack := .ary (xs ++ ys) :: rest }
      | _ => none
  | .splatkw _ =>
      match st.stack with
      | .hash entries :: rest =>
          some { st with stack := splatKwVal entries :: rest }
      | _ => none
  | .getglobal name _ =>
      match lookupVal st.globals name with
      | some v => some { st with stack := v :: st.stack }
      | none => none
  | .setglobal name _ =>
      match st.stack with
      | v :: rest =>
          some { st with stack := rest, globals := setVal st.globals name v }
      | [] => none
  | .getspecial key _ =>
      match lookupVal st.specialVars key with
      | some v => some { st with stack := v :: st.stack }
      | none => none
  | .setspecial key _ =>
      match st.stack with
      | v :: rest =>
          some { st with stack := rest, specialVars := setVal st.specialVars key v }
      | [] => none
  | .getclassvariable name _ =>
      match lookupVal st.cvars name with
      | some v => some { st with stack := v :: st.stack }
      | none => none
  | .setclassvariable name _ =>
      match st.stack with
      | v :: rest =>
          some { st with stack := rest, cvars := setVal st.cvars name v }
      | [] => none
  | .getconstant name _ =>
      match lookupVal st.consts name with
      | some v => some { st with stack := v :: st.stack }
      | none => none
  | .setconstant name _ =>
      match st.stack with
      | v :: rest =>
          some { st with stack := rest, consts := setVal st.consts name v }
      | [] => none
  | .optGetconstantPath name _ =>
      match lookupVal st.consts name with
      | some v => some { st with stack := v :: st.stack }
      | none => none
  | .defined kind _ =>
      match st.stack with
      | v :: rest =>
          let r := if isDefined st kind (valName v) then .str kind else .nil
          some { st with stack := r :: rest }
      | [] => none
  | .definedivar name _ =>
      let r := if hasVal st.ivars name then .str "instance-variable" else .nil
      some { st with stack := r :: st.stack }
  | .once key _ =>
      match lookupVal st.onceCache key with
      | some cached => some { st with stack := cached :: st.stack }
      | none =>
          match st.stack with
          | v :: rest =>
              some { st with stack := v :: rest, onceCache := setVal st.onceCache key v }
          | [] => none
  | .putspecialobject which _ =>
      if which <= 3 then
        some { st with stack := .obj which [] :: st.stack }
      else none
  | .defineclass name superName _ =>
      match st.stack with
      | _sup :: _cbase :: rest =>
          some { st with stack := .cls name :: rest, classes := setClass st.classes name (some superName), superChain := superName :: st.superChain }
      | _ => none
  | .definemethod name arity _ =>
      some { st with methods := setNat st.methods name arity }
  | .definesmethod name arity _ =>
      match st.stack with
      | _recv :: rest =>
          some { st with stack := rest, methods := setNat st.methods name arity }
      | [] => none
  | .invokesuper name _ =>
      match st.stack, resolveSuper st name with
      | _recv :: rest, some cls => some { st with stack := .cls cls :: rest }
      | _, _ => none
  | .invokesuperforward name _ =>
      match st.stack, resolveSuper st name with
      | _args :: _recv :: rest, some cls =>
          some { st with stack := .cls cls :: rest }
      | _, _ => none
  | .invokebuiltin name _ =>
      match lookupVal st.builtins name with
      | some v => some { st with stack := v :: st.stack }
      | none => none
  | .optInvokebuiltinDelegate name _ =>
      match lookupVal st.builtins name with
      | some v => some { st with stack := v :: st.stack }
      | none => none
  | .optInvokebuiltinDelegateLeave name _ =>
      match lookupVal st.builtins name with
      | some v => some { st with stack := [v] }
      | none => none

/-- Fail-closed step: any open-world/external flag yields `none`. -/
def step (st : State) (op : Op) : Option State :=
  if isOpen op then none else stepClosed st op

def exec : Nat -> State -> List Op -> Option State
  | 0, _, _ => none
  | _ + 1, st, [] => some st
  | fuel + 1, st, op :: rest =>
      match step st op with
      | some st' => exec fuel st' rest
      | none => none

def run (st : State) (ops : List Op) : Option State :=
  exec (ops.length + 1) st ops

theorem concatarray_and_splatkw_preserves
    (st : State) (rest : List Val) (xs ys : List Val)
    (entries : List (Prod String Val)) :
    step { st with stack := .ary ys :: .ary xs :: rest } (.concatarray false)
      = some { st with stack := .ary (xs ++ ys) :: rest } /\
    step { st with stack := .hash entries :: rest } (.splatkw false)
      = some { st with stack := splatKwVal entries :: rest } := by
  constructor <;> simp [step, stepClosed, isOpen]

theorem globals_and_special_preserves
    (st : State) (rest : List Val)
    (gname sname : String) (gval sval : Val)
    (hg : lookupVal st.globals gname = some gval)
    (hs : lookupVal st.specialVars sname = some sval) :
    step { st with stack := rest } (.getglobal gname false)
        = some { st with stack := gval :: rest } /\
    step { st with stack := gval :: rest } (.setglobal gname false)
        = some { st with stack := rest, globals := setVal st.globals gname gval } /\
    step { st with stack := rest } (.getspecial sname false)
        = some { st with stack := sval :: rest } /\
    step { st with stack := sval :: rest } (.setspecial sname false)
        = some { st with stack := rest, specialVars := setVal st.specialVars sname sval } := by
  simp [step, stepClosed, isOpen, hg, hs]

theorem cvars_and_consts_preserves
    (st : State) (rest : List Val)
    (cname kname : String) (cval kval : Val)
    (hc : lookupVal st.cvars cname = some cval)
    (hk : lookupVal st.consts kname = some kval) :
    step { st with stack := rest } (.getclassvariable cname false)
        = some { st with stack := cval :: rest } /\
    step { st with stack := cval :: rest } (.setclassvariable cname false)
        = some { st with stack := rest, cvars := setVal st.cvars cname cval } /\
    step { st with stack := rest } (.getconstant kname false)
        = some { st with stack := kval :: rest } /\
    step { st with stack := kval :: rest } (.setconstant kname false)
        = some { st with stack := rest, consts := setVal st.consts kname kval } /\
    step { st with stack := rest } (.optGetconstantPath kname false)
        = some { st with stack := kval :: rest } := by
  simp [step, stepClosed, isOpen, hc, hk]

theorem defined_and_once_preserves
    (st : State) (rest : List Val) (kind name key : String)
    (v : Val) (which : Nat) (hwhich : which <= 3)
    (hcache : lookupVal st.onceCache key = none) :
    step { st with stack := .sym name :: rest } (.defined kind false)
        = some { st with stack :=
            (if isDefined st kind name then .str kind else .nil) :: rest } /\
    step { st with stack := rest } (.definedivar name false)
        = some { st with stack :=
            (if hasVal st.ivars name then .str "instance-variable" else .nil)
              :: rest } /\
    step { st with stack := v :: rest } (.once key false)
        = some { st with stack := v :: rest, onceCache := setVal st.onceCache key v } /\
    (forall (cached : Val), lookupVal st.onceCache key = some cached ->
      step { st with stack := rest } (.once key false)
        = some { st with stack := cached :: rest }) /\
    step { st with stack := rest } (.putspecialobject which false)
        = some { st with stack := .obj which [] :: rest } := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  . simp [step, stepClosed, isOpen, valName, isDefined]
    rfl
  . simp [step, stepClosed, isOpen]
  . simp [step, stepClosed, isOpen, hcache]
  . intro cached hsome
    simp [step, stepClosed, isOpen, hsome]
  . simp [step, stepClosed, isOpen, hwhich]

theorem define_class_and_methods_preserves
    (st : State) (rest : List Val) (cbase sup : Val)
    (className superName methodName : String) (arity : Nat) :
    step { st with stack := sup :: cbase :: rest }
        (.defineclass className superName false)
      = some { st with stack := .cls className :: rest, classes := setClass st.classes className (some superName), superChain := superName :: st.superChain } /\
    step { st with stack := rest } (.definemethod methodName arity false)
      = some { st with stack := rest, methods := setNat st.methods methodName arity } /\
    step { st with stack := cbase :: rest } (.definesmethod methodName arity false)
      = some { st with stack := rest, methods := setNat st.methods methodName arity } := by
  simp [step, stepClosed, isOpen]

theorem super_and_builtin_preserves
    (st : State) (rest : List Val) (recv args : Val)
    (name bname cls : String) (bval : Val)
    (hsuper : resolveSuper st name = some cls)
    (hb : lookupVal st.builtins bname = some bval) :
    step { st with stack := recv :: rest } (.invokesuper name false)
        = some { st with stack := .cls cls :: rest } /\
    step { st with stack := args :: recv :: rest } (.invokesuperforward name false)
        = some { st with stack := .cls cls :: rest } /\
    step { st with stack := rest } (.invokebuiltin bname false)
        = some { st with stack := bval :: rest } /\
    step { st with stack := rest } (.optInvokebuiltinDelegate bname false)
        = some { st with stack := bval :: rest } /\
    step { st with stack := rest } (.optInvokebuiltinDelegateLeave bname false)
        = some { st with stack := [bval] } := by
  have hs1 : resolveSuper { st with stack := recv :: rest } name = some cls := by
    simpa [resolveSuper] using hsuper
  have hs2 : resolveSuper { st with stack := args :: recv :: rest } name = some cls := by
    simpa [resolveSuper] using hsuper
  simp [step, stepClosed, isOpen, hs1, hs2, hb]

theorem closed_world_rejects_open_redefinition
    (st : State) (op : Op) (hopen : isOpen op = true) :
    step st op = none := by
  simp [step, hopen]

theorem closed_world_exec_rejects_open
    (st : State) (op : Op) (rest : List Op) (fuel : Nat)
    (hopen : isOpen op = true) :
    exec (fuel + 1) st (op :: rest) = none := by
  simp [exec, closed_world_rejects_open_redefinition st op hopen]

end GenOpcodeFullBase
