import Std

/-!
W195: Extended CRuby C VM refinement for multi-frame calls, arrays/strings,
exception-table unwind, and block closures.  All syntax is pure ASCII.
-/

namespace DeepCrubyCVmExt

inductive Val where
  | int (n : Int)
  | str (s : String)
  | arr (xs : List Int)
  deriving Repr, BEq, DecidableEq

structure BlockClosure where
  bodyId : Nat
  captured : List Val
  deriving Repr, BEq, DecidableEq

inductive ExtInsn where
  | putobject (v : Val)
  | putself
  | getlocal (idx : Nat)
  | setlocal (idx : Nat)
  | dup
  | tostring
  | opt_plus
  | opt_send_without_block (mid : String) (argc : Nat)
  | send_with_block (mid : String) (argc : Nat) (block : BlockClosure)
  | newarray (n : Nat)
  | opt_length
  | concatstrings (n : Nat)
  | invokeblock (argc : Nat)
  | raiseExc
  | rethrow
  | leave
  deriving Repr, BEq, DecidableEq

inductive ExcKind where
  | rescue
  | ensure
  deriving Repr, BEq, DecidableEq

structure ExcEntry where
  kind : ExcKind
  startPc : Nat
  endPc : Nat
  targetPc : Nat
  deriving Repr, BEq, DecidableEq

structure AFrame where
  code : List ExtInsn
  stack : List Val
  locals : List Val
  pc : Nat
  block : Option BlockClosure
  excTable : List ExcEntry
  deriving Repr, BEq, DecidableEq

structure AState where
  frames : List AFrame
  env : List (Prod String Val)
  methods : List (Prod String (List ExtInsn))
  blocks : List (List ExtInsn)
  maxCfpDepth : Nat
  pendingExc : Option Val
  pendingRescueTarget : Option Nat
  inEnsure : Bool
  deriving Repr, BEq, DecidableEq

structure CFrame where
  code : List ExtInsn
  locals : List Val
  stack : List Val
  base : Nat
  ep : Nat
  pc : Nat
  block : Option BlockClosure
  excTable : List ExcEntry
  deriving Repr, BEq, DecidableEq

def CFrame.sp (f : CFrame) : Nat := f.base + f.stack.length

structure CVmExtState where
  cfp : List CFrame
  env : List (Prod String Val)
  methods : List (Prod String (List ExtInsn))
  blocks : List (List ExtInsn)
  maxCfpDepth : Nat
  pendingExc : Option Val
  pendingRescueTarget : Option Nat
  inEnsure : Bool
  deriving Repr, BEq, DecidableEq

inductive CVmExtTrap where
  | stackLevelTooDeep
  | stackUnderflow
  | localOutOfBounds
  | typeError
  | invalidPc
  | uncaughtException
  | unmodeledSubsystem (name : String)
  deriving Repr, BEq, DecidableEq

inductive StepOutcome (S : Type) where
  | ok (s : S)
  | error (t : CVmExtTrap)
  deriving Repr, BEq, DecidableEq

inductive CVmExtStatus where
  | proved
  | refuted
  | unknown
  deriving Repr, BEq, DecidableEq

inductive UnmodeledSubsystem where
  | gvlThreadSwitch
  | fiberCStackSwitch
  | gcCompact
  deriving Repr, BEq, DecidableEq

def valPlus (a b : Val) : Option Val :=
  match a, b with
  | .int x, .int y => some (.int (x + y))
  | .str x, .str y => some (.str (x ++ y))
  | .arr x, .arr y => some (.arr (x ++ y))
  | _, _ => none

def valLength : Val -> Option Nat
  | .str s => some s.length
  | .arr xs => some xs.length
  | .int _ => none

def valToString : Val -> Option String
  | .str s => some s
  | .int n => some (toString n)
  | .arr _ => none

def concatStrings : List Val -> Option String
  | [] => some ""
  | v :: rest =>
      match valToString v, concatStrings rest with
      | some s, some t => some (s ++ t)
      | _, _ => none

def valToInt : Val -> Option Int
  | .int n => some n
  | _ => none

def valsToInts : List Val -> Option (List Int)
  | [] => some []
  | v :: rest =>
      match valToInt v, valsToInts rest with
      | some n, some ns => some (n :: ns)
      | _, _ => none

def lookupMethod (methods : List (Prod String (List ExtInsn))) (mid : String) :
    Option (List ExtInsn) :=
  match methods with
  | [] => none
  | entry :: rest => if entry.1 = mid then some entry.2 else lookupMethod rest mid

def findEntry (table : List ExcEntry) (kind : ExcKind) (pc : Nat) :
    Option ExcEntry :=
  match table with
  | [] => none
  | e :: rest =>
      if e.kind == kind then
        if e.startPc <= pc then
          if pc < e.endPc then some e else findEntry rest kind pc
        else findEntry rest kind pc
      else findEntry rest kind pc

def frameRefinesB (cf : CFrame) (af : AFrame) : Bool :=
  cf.code == af.code && cf.locals == af.locals && cf.stack == af.stack &&
  cf.pc == af.pc && cf.block == af.block && cf.excTable == af.excTable

def framesRefineB : List CFrame -> List AFrame -> Bool
  | [], [] => true
  | cf :: cfs, af :: afs => frameRefinesB cf af && framesRefineB cfs afs
  | _, _ => false

def refinesB (c : CVmExtState) (a : AState) : Bool :=
  c.env == a.env && c.methods == a.methods && c.blocks == a.blocks &&
  c.maxCfpDepth == a.maxCfpDepth && c.pendingExc == a.pendingExc &&
  c.pendingRescueTarget == a.pendingRescueTarget &&
  c.inEnsure == a.inEnsure && framesRefineB c.cfp a.frames

def refines (c : CVmExtState) (a : AState) : Bool := refinesB c a

def aUnwindFrames (base : AState) : List AFrame -> Val -> Nat ->
    StepOutcome AState
  | [], _, _ => .error .uncaughtException
  | f :: rest, exc, pc =>
      match findEntry f.excTable .ensure pc with
      | some e =>
          let rt := match findEntry f.excTable .rescue pc with
            | some r => some r.targetPc | none => none
          .ok { base with
            frames := ({ f with pc := e.targetPc } :: rest),
            pendingExc := some exc, pendingRescueTarget := rt, inEnsure := true }
      | none =>
          match findEntry f.excTable .rescue pc with
          | some e =>
              .ok { base with
                frames := ({ f with pc := e.targetPc, stack := exc :: f.stack } :: rest),
                pendingExc := none, pendingRescueTarget := none, inEnsure := false }
          | none =>
              match rest with
              | [] => .error .uncaughtException
              | caller :: rest2 =>
                  let cp := if caller.pc = 0 then 0 else caller.pc - 1
                  aUnwindFrames base (caller :: rest2) exc cp

def aStep (a : AState) : StepOutcome AState :=
  match a.frames with
  | [] => .error .invalidPc
  | f :: rest =>
      match f.code[f.pc]? with
      | none => .error .invalidPc
      | some insn =>
          match insn with
          | .putobject v =>
              .ok { a with frames := { f with stack := v :: f.stack, pc := f.pc + 1 } :: rest }
          | .putself =>
              .ok { a with frames := { f with stack := .int 0 :: f.stack, pc := f.pc + 1 } :: rest }
          | .getlocal idx =>
              match f.locals[idx]? with
              | some v => .ok { a with frames := { f with stack := v :: f.stack, pc := f.pc + 1 } :: rest }
              | none => .error .localOutOfBounds
          | .setlocal idx =>
              match f.stack with
              | [] => .error .stackUnderflow
              | v :: st =>
                  if idx < f.locals.length then
                    .ok { a with frames := { f with stack := st, locals := f.locals.set idx v, pc := f.pc + 1 } :: rest }
                  else .error .localOutOfBounds
          | .dup =>
              match f.stack with
              | [] => .error .stackUnderflow
              | v :: st => .ok { a with frames := { f with stack := v :: v :: st, pc := f.pc + 1 } :: rest }
          | .tostring =>
              match f.stack with
              | [] => .error .stackUnderflow
              | v :: st =>
                  match valToString v with
                  | some s => .ok { a with frames := { f with stack := .str s :: st, pc := f.pc + 1 } :: rest }
                  | none => .error .typeError
          | .opt_plus =>
              match f.stack with
              | b :: av :: st =>
                  match valPlus av b with
                  | some r => .ok { a with frames := { f with stack := r :: st, pc := f.pc + 1 } :: rest }
                  | none => .error .typeError
              | _ => .error .stackUnderflow
          | .newarray n =>
              if n <= f.stack.length then
                let elems := (f.stack.take n).reverse
                let st := f.stack.drop n
                match valsToInts elems with
                | some xs => .ok { a with frames := { f with stack := .arr xs :: st, pc := f.pc + 1 } :: rest }
                | none => .error .typeError
              else .error .stackUnderflow
          | .opt_length =>
              match f.stack with
              | v :: st =>
                  match valLength v with
                  | some n => .ok { a with frames := { f with stack := .int (Int.ofNat n) :: st, pc := f.pc + 1 } :: rest }
                  | none => .error .typeError
              | [] => .error .stackUnderflow
          | .concatstrings n =>
              if n <= f.stack.length then
                let vals := (f.stack.take n).reverse
                let st := f.stack.drop n
                match concatStrings vals with
                | some s => .ok { a with frames := { f with stack := .str s :: st, pc := f.pc + 1 } :: rest }
                | none => .error .typeError
              else .error .stackUnderflow
          | .opt_send_without_block mid argc =>
              if argc + 1 <= f.stack.length then
                let args := (f.stack.take argc).reverse
                let st := f.stack.drop (argc + 1)
                if mid = "raise" then
                  match args with
                  | exc :: _ => aUnwindFrames a ({ f with stack := st } :: rest) exc f.pc
                  | [] => .error .stackUnderflow
                else
                  match lookupMethod a.methods mid with
                  | none => .error (.unmodeledSubsystem ("unknown_method:" ++ mid))
                  | some code =>
                      if a.frames.length + 1 > a.maxCfpDepth then .error .stackLevelTooDeep
                      else
                        let caller := { f with stack := st, pc := f.pc + 1 }
                        let callee : AFrame :=
                          { code := code, stack := [], locals := args,
                            pc := 0, block := none, excTable := [] }
                        .ok { a with frames := (callee :: caller :: rest) }
              else .error .stackUnderflow
          | .send_with_block mid argc clos =>
              if argc + 1 <= f.stack.length then
                let args := (f.stack.take argc).reverse
                let st := f.stack.drop (argc + 1)
                match lookupMethod a.methods mid with
                | none => .error (.unmodeledSubsystem ("unknown_method:" ++ mid))
                | some code =>
                    if a.frames.length + 1 > a.maxCfpDepth then .error .stackLevelTooDeep
                    else
                      let caller := { f with stack := st, pc := f.pc + 1 }
                      let callee : AFrame :=
                        { code := code, stack := [], locals := args,
                          pc := 0, block := some clos, excTable := [] }
                      .ok { a with frames := (callee :: caller :: rest) }
              else .error .stackUnderflow
          | .invokeblock argc =>
              if argc <= f.stack.length then
                let args := (f.stack.take argc).reverse
                let st := f.stack.drop argc
                match f.block with
                | none => .error (.unmodeledSubsystem "no_block")
                | some clos =>
                    match a.blocks[clos.bodyId]? with
                    | none => .error (.unmodeledSubsystem "unknown_block")
                    | some body =>
                        if a.frames.length + 1 > a.maxCfpDepth then .error .stackLevelTooDeep
                        else
                          let caller := { f with stack := st, pc := f.pc + 1 }
                          let callee : AFrame :=
                            { code := body, stack := [],
                              locals := args ++ clos.captured, pc := 0,
                              block := none, excTable := [] }
                          .ok { a with frames := (callee :: caller :: rest) }
              else .error .stackUnderflow
          | .raiseExc =>
              match f.stack with
              | [] => .error .stackUnderflow
              | exc :: st => aUnwindFrames a ({ f with stack := st } :: rest) exc f.pc
          | .rethrow =>
              match a.pendingExc with
              | none => .error .uncaughtException
              | some exc =>
                  match a.pendingRescueTarget with
                  | none => .error .uncaughtException
                  | some target =>
                      .ok { a with
                        frames := ({ f with pc := target, stack := exc :: f.stack } :: rest),
                        pendingExc := none, pendingRescueTarget := none, inEnsure := false }
          | .leave =>
              match f.stack with
              | [] => .error .stackUnderflow
              | v :: _ =>
                  match rest with
                  | [] => .ok { a with frames := [{ f with stack := [v], pc := f.code.length }] }
                  | caller :: rest2 =>
                      .ok { a with frames := ({ caller with stack := v :: caller.stack } :: rest2) }

def cUnwindFrames (base : CVmExtState) : List CFrame -> Val -> Nat ->
    StepOutcome CVmExtState
  | [], _, _ => .error .uncaughtException
  | f :: rest, exc, pc =>
      match findEntry f.excTable .ensure pc with
      | some e =>
          let rt := match findEntry f.excTable .rescue pc with
            | some r => some r.targetPc | none => none
          .ok { base with
            cfp := ({ f with pc := e.targetPc } :: rest),
            pendingExc := some exc, pendingRescueTarget := rt, inEnsure := true }
      | none =>
          match findEntry f.excTable .rescue pc with
          | some e =>
              .ok { base with
                cfp := ({ f with pc := e.targetPc, stack := exc :: f.stack } :: rest),
                pendingExc := none, pendingRescueTarget := none, inEnsure := false }
          | none =>
              match rest with
              | [] => .error .uncaughtException
              | caller :: rest2 =>
                  let cp := if caller.pc = 0 then 0 else caller.pc - 1
                  cUnwindFrames base (caller :: rest2) exc cp

def cStep (c : CVmExtState) : StepOutcome CVmExtState :=
  match c.cfp with
  | [] => .error .invalidPc
  | f :: rest =>
      match f.code[f.pc]? with
      | none => .error .invalidPc
      | some insn =>
          match insn with
          | .putobject v =>
              .ok { c with cfp := { f with stack := v :: f.stack, pc := f.pc + 1 } :: rest }
          | .putself =>
              .ok { c with cfp := { f with stack := .int 0 :: f.stack, pc := f.pc + 1 } :: rest }
          | .getlocal idx =>
              match f.locals[idx]? with
              | some v => .ok { c with cfp := { f with stack := v :: f.stack, pc := f.pc + 1 } :: rest }
              | none => .error .localOutOfBounds
          | .setlocal idx =>
              match f.stack with
              | [] => .error .stackUnderflow
              | v :: st =>
                  if idx < f.locals.length then
                    .ok { c with cfp := { f with stack := st, locals := f.locals.set idx v, pc := f.pc + 1 } :: rest }
                  else .error .localOutOfBounds
          | .dup =>
              match f.stack with
              | [] => .error .stackUnderflow
              | v :: st => .ok { c with cfp := { f with stack := v :: v :: st, pc := f.pc + 1 } :: rest }
          | .tostring =>
              match f.stack with
              | [] => .error .stackUnderflow
              | v :: st =>
                  match valToString v with
                  | some s => .ok { c with cfp := { f with stack := .str s :: st, pc := f.pc + 1 } :: rest }
                  | none => .error .typeError
          | .opt_plus =>
              match f.stack with
              | b :: av :: st =>
                  match valPlus av b with
                  | some r => .ok { c with cfp := { f with stack := r :: st, pc := f.pc + 1 } :: rest }
                  | none => .error .typeError
              | _ => .error .stackUnderflow
          | .newarray n =>
              if n <= f.stack.length then
                let elems := (f.stack.take n).reverse
                let st := f.stack.drop n
                match valsToInts elems with
                | some xs => .ok { c with cfp := { f with stack := .arr xs :: st, pc := f.pc + 1 } :: rest }
                | none => .error .typeError
              else .error .stackUnderflow
          | .opt_length =>
              match f.stack with
              | v :: st =>
                  match valLength v with
                  | some n => .ok { c with cfp := { f with stack := .int (Int.ofNat n) :: st, pc := f.pc + 1 } :: rest }
                  | none => .error .typeError
              | [] => .error .stackUnderflow
          | .concatstrings n =>
              if n <= f.stack.length then
                let vals := (f.stack.take n).reverse
                let st := f.stack.drop n
                match concatStrings vals with
                | some s => .ok { c with cfp := { f with stack := .str s :: st, pc := f.pc + 1 } :: rest }
                | none => .error .typeError
              else .error .stackUnderflow
          | .opt_send_without_block mid argc =>
              if argc + 1 <= f.stack.length then
                let args := (f.stack.take argc).reverse
                let st := f.stack.drop (argc + 1)
                if mid = "raise" then
                  match args with
                  | exc :: _ => cUnwindFrames c ({ f with stack := st } :: rest) exc f.pc
                  | [] => .error .stackUnderflow
                else
                  match lookupMethod c.methods mid with
                  | none => .error (.unmodeledSubsystem ("unknown_method:" ++ mid))
                  | some code =>
                      if c.cfp.length + 1 > c.maxCfpDepth then .error .stackLevelTooDeep
                      else
                        let caller := { f with stack := st, pc := f.pc + 1 }
                        let nb := f.base + st.length
                        let callee : CFrame :=
                          { code := code, locals := args, stack := [],
                            base := nb, ep := nb, pc := 0, block := none, excTable := [] }
                        .ok { c with cfp := (callee :: caller :: rest) }
              else .error .stackUnderflow
          | .send_with_block mid argc clos =>
              if argc + 1 <= f.stack.length then
                let args := (f.stack.take argc).reverse
                let st := f.stack.drop (argc + 1)
                match lookupMethod c.methods mid with
                | none => .error (.unmodeledSubsystem ("unknown_method:" ++ mid))
                | some code =>
                    if c.cfp.length + 1 > c.maxCfpDepth then .error .stackLevelTooDeep
                    else
                      let caller := { f with stack := st, pc := f.pc + 1 }
                      let nb := f.base + st.length
                      let callee : CFrame :=
                        { code := code, locals := args, stack := [],
                          base := nb, ep := nb, pc := 0, block := some clos, excTable := [] }
                      .ok { c with cfp := (callee :: caller :: rest) }
              else .error .stackUnderflow
          | .invokeblock argc =>
              if argc <= f.stack.length then
                let args := (f.stack.take argc).reverse
                let st := f.stack.drop argc
                match f.block with
                | none => .error (.unmodeledSubsystem "no_block")
                | some clos =>
                    match c.blocks[clos.bodyId]? with
                    | none => .error (.unmodeledSubsystem "unknown_block")
                    | some body =>
                        if c.cfp.length + 1 > c.maxCfpDepth then .error .stackLevelTooDeep
                        else
                          let caller := { f with stack := st, pc := f.pc + 1 }
                          let nb := f.base + st.length
                          let callee : CFrame :=
                            { code := body, locals := args ++ clos.captured,
                              stack := [], base := nb, ep := nb, pc := 0,
                              block := none, excTable := [] }
                          .ok { c with cfp := (callee :: caller :: rest) }
              else .error .stackUnderflow
          | .raiseExc =>
              match f.stack with
              | [] => .error .stackUnderflow
              | exc :: st => cUnwindFrames c ({ f with stack := st } :: rest) exc f.pc
          | .rethrow =>
              match c.pendingExc with
              | none => .error .uncaughtException
              | some exc =>
                  match c.pendingRescueTarget with
                  | none => .error .uncaughtException
                  | some target =>
                      .ok { c with
                        cfp := ({ f with pc := target, stack := exc :: f.stack } :: rest),
                        pendingExc := none, pendingRescueTarget := none, inEnsure := false }
          | .leave =>
              match f.stack with
              | [] => .error .stackUnderflow
              | v :: _ =>
                  match rest with
                  | [] => .ok { c with cfp := [{ f with stack := [v], pc := f.code.length }] }
                  | caller :: rest2 =>
                      .ok { c with cfp := ({ caller with stack := v :: caller.stack } :: rest2) }

def aRun : Nat -> AState -> StepOutcome AState
  | 0, a => .ok a
  | k + 1, a =>
      match aStep a with
      | .ok a' => aRun k a'
      | .error e => .error e

def cRun : Nat -> CVmExtState -> StepOutcome CVmExtState
  | 0, c => .ok c
  | k + 1, c =>
      match cStep c with
      | .ok c' => cRun k c'
      | .error e => .error e

def cTopStack (c : CVmExtState) : Option (List Val) :=
  match c.cfp with | [] => none | f :: _ => some f.stack
def aTopStack (a : AState) : Option (List Val) :=
  match a.frames with | [] => none | f :: _ => some f.stack
def cTopLocals (c : CVmExtState) : Option (List Val) :=
  match c.cfp with | [] => none | f :: _ => some f.locals
def aTopLocals (a : AState) : Option (List Val) :=
  match a.frames with | [] => none | f :: _ => some f.locals
def cTopPc (c : CVmExtState) : Option Nat :=
  match c.cfp with | [] => none | f :: _ => some f.pc
def aTopPc (a : AState) : Option Nat :=
  match a.frames with | [] => none | f :: _ => some f.pc

def mkAFrame (code : List ExtInsn) (locals : List Val) (stack : List Val)
    (pc : Nat) (block : Option BlockClosure) (excTable : List ExcEntry) : AFrame :=
  { code := code, stack := stack, locals := locals, pc := pc, block := block, excTable := excTable }

def mkCFrame (code : List ExtInsn) (locals : List Val) (stack : List Val)
    (base ep pc : Nat) (block : Option BlockClosure) (excTable : List ExcEntry) : CFrame :=
  { code := code, locals := locals, stack := stack, base := base, ep := ep, pc := pc,
    block := block, excTable := excTable }

def emptyAState (code : List ExtInsn) (methods : List (Prod String (List ExtInsn)))
    (maxDepth : Nat) : AState :=
  { frames := [mkAFrame code [] [] 0 none []], env := [], methods := methods, blocks := [],
    maxCfpDepth := maxDepth, pendingExc := none, pendingRescueTarget := none, inEnsure := false }

def emptyCState (code : List ExtInsn) (methods : List (Prod String (List ExtInsn)))
    (maxDepth : Nat) : CVmExtState :=
  { cfp := [mkCFrame code [] [] 0 0 0 none []], env := [], methods := methods, blocks := [],
    maxCfpDepth := maxDepth, pendingExc := none, pendingRescueTarget := none, inEnsure := false }

-- Theorem 1: multi-frame call and leave refine the cfp stack
def helperCode : List ExtInsn := [.getlocal 0, .putobject (.int 5), .opt_plus, .leave]
def mainCallCode : List ExtInsn :=
  [.putself, .putobject (.int 10), .opt_send_without_block "helper" 1,
   .putobject (.int 5), .opt_plus, .leave]
def callMethods : List (Prod String (List ExtInsn)) := [("helper", helperCode)]
def callC0 : CVmExtState := emptyCState mainCallCode callMethods 8
def callA0 : AState := emptyAState mainCallCode callMethods 8
def callCAfterCall : CVmExtState :=
  { cfp := [mkCFrame helperCode [.int 10] [] 0 0 0 none [],
            mkCFrame mainCallCode [] [] 0 0 3 none []],
    env := [], methods := callMethods, blocks := [], maxCfpDepth := 8,
    pendingExc := none, pendingRescueTarget := none, inEnsure := false }
def callCFinal : CVmExtState :=
  { cfp := [mkCFrame mainCallCode [] [.int 20] 0 0 6 none []],
    env := [], methods := callMethods, blocks := [], maxCfpDepth := 8,
    pendingExc := none, pendingRescueTarget := none, inEnsure := false }
def callAFinal : AState :=
  { frames := [mkAFrame mainCallCode [] [.int 20] 6 none []],
    env := [], methods := callMethods, blocks := [], maxCfpDepth := 8,
    pendingExc := none, pendingRescueTarget := none, inEnsure := false }

theorem multi_frame_call_leave_refines_cfp_stack :
    refines callC0 callA0 = true /\ cRun 3 callC0 = .ok callCAfterCall /\
    callCAfterCall.cfp.length = 2 /\ cRun 7 callCAfterCall = .ok callCFinal /\
    cRun 10 callC0 = .ok callCFinal /\ aRun 10 callA0 = .ok callAFinal /\
    refines callCFinal callAFinal = true /\ callCFinal.cfp.length = 1 /\
    cTopStack callCFinal = some [Val.int 20] /\ aTopStack callAFinal = some [Val.int 20] := by
  decide

-- Theorem 2: newarray, opt_length, concatstrings refine YARV
def arrStrCode : List ExtInsn :=
  [.putobject (.int 10), .putobject (.int 20), .putobject (.int 30), .newarray 3,
   .opt_length, .putobject (.str "lean"), .putobject (.str "-"),
   .putobject (.str "ruby"), .concatstrings 3, .leave]
def arrStrC0 : CVmExtState := emptyCState arrStrCode [] 8
def arrStrA0 : AState := emptyAState arrStrCode [] 8
def arrStrC4 : CVmExtState :=
  { cfp := [mkCFrame arrStrCode [] [.arr [10, 20, 30]] 0 0 4 none []],
    env := [], methods := [], blocks := [], maxCfpDepth := 8,
    pendingExc := none, pendingRescueTarget := none, inEnsure := false }
def arrStrC5 : CVmExtState :=
  { cfp := [mkCFrame arrStrCode [] [.int 3] 0 0 5 none []],
    env := [], methods := [], blocks := [], maxCfpDepth := 8,
    pendingExc := none, pendingRescueTarget := none, inEnsure := false }
def arrStrC9 : CVmExtState :=
  { cfp := [mkCFrame arrStrCode [] [.str "lean-ruby", .int 3] 0 0 9 none []],
    env := [], methods := [], blocks := [], maxCfpDepth := 8,
    pendingExc := none, pendingRescueTarget := none, inEnsure := false }
def arrStrCFinal : CVmExtState :=
  { cfp := [mkCFrame arrStrCode [] [.str "lean-ruby"] 0 0 10 none []],
    env := [], methods := [], blocks := [], maxCfpDepth := 8,
    pendingExc := none, pendingRescueTarget := none, inEnsure := false }
def arrStrAFinal : AState :=
  { frames := [mkAFrame arrStrCode [] [.str "lean-ruby"] 10 none []],
    env := [], methods := [], blocks := [], maxCfpDepth := 8,
    pendingExc := none, pendingRescueTarget := none, inEnsure := false }

theorem array_and_string_insns_refine_yarv :
    refines arrStrC0 arrStrA0 = true /\ cRun 4 arrStrC0 = .ok arrStrC4 /\
    cTopStack arrStrC4 = some [Val.arr [10, 20, 30]] /\
    cRun 5 arrStrC0 = .ok arrStrC5 /\ cTopStack arrStrC5 = some [Val.int 3] /\
    cRun 9 arrStrC0 = .ok arrStrC9 /\
    cTopStack arrStrC9 = some [Val.str "lean-ruby", Val.int 3] /\
    cRun 10 arrStrC0 = .ok arrStrCFinal /\ aRun 10 arrStrA0 = .ok arrStrAFinal /\
    refines arrStrCFinal arrStrAFinal = true /\
    cTopStack arrStrCFinal = some [Val.str "lean-ruby"] /\
    aTopStack arrStrAFinal = some [Val.str "lean-ruby"] := by
  decide

-- Theorem 3: exception table rescue/ensure unwind across cfp
def riskyCode : List ExtInsn := [.putobject (.str "boom"), .raiseExc, .leave]
def mainExcCode : List ExtInsn :=
  [.putself, .opt_send_without_block "risky" 0, .leave, .rethrow,
   .putobject (.int 7), .leave]
def excTableMain : List ExcEntry :=
  [{ kind := .ensure, startPc := 0, endPc := 2, targetPc := 3 },
   { kind := .rescue, startPc := 0, endPc := 2, targetPc := 4 }]
def excMethods : List (Prod String (List ExtInsn)) := [("risky", riskyCode)]
def excC0 : CVmExtState :=
  { cfp := [mkCFrame mainExcCode [] [] 0 0 0 none excTableMain],
    env := [], methods := excMethods, blocks := [], maxCfpDepth := 8,
    pendingExc := none, pendingRescueTarget := none, inEnsure := false }
def excA0 : AState :=
  { frames := [mkAFrame mainExcCode [] [] 0 none excTableMain],
    env := [], methods := excMethods, blocks := [], maxCfpDepth := 8,
    pendingExc := none, pendingRescueTarget := none, inEnsure := false }
def excCAfterRaise : CVmExtState :=
  { cfp := [mkCFrame mainExcCode [] [] 0 0 3 none excTableMain],
    env := [], methods := excMethods, blocks := [], maxCfpDepth := 8,
    pendingExc := some (.str "boom"), pendingRescueTarget := some 4, inEnsure := true }
def excCFinal : CVmExtState :=
  { cfp := [mkCFrame mainExcCode [] [.int 7] 0 0 6 none excTableMain],
    env := [], methods := excMethods, blocks := [], maxCfpDepth := 8,
    pendingExc := none, pendingRescueTarget := none, inEnsure := false }
def excAFinal : AState :=
  { frames := [mkAFrame mainExcCode [] [.int 7] 6 none excTableMain],
    env := [], methods := excMethods, blocks := [], maxCfpDepth := 8,
    pendingExc := none, pendingRescueTarget := none, inEnsure := false }

theorem exception_table_rescue_and_ensure_unwind_refines :
    refines excC0 excA0 = true /\ cRun 4 excC0 = .ok excCAfterRaise /\
    excCAfterRaise.cfp.length = 1 /\ cTopPc excCAfterRaise = some 3 /\
    excCAfterRaise.pendingExc = some (Val.str "boom") /\ excCAfterRaise.inEnsure = true /\
    cRun 7 excC0 = .ok excCFinal /\ aRun 7 excA0 = .ok excAFinal /\
    refines excCFinal excAFinal = true /\ cTopStack excCFinal = some [Val.int 7] /\
    aTopStack excAFinal = some [Val.int 7] := by
  decide

-- Theorem 4: block closure invokeblock reads captured environment
def blockBody : List ExtInsn := [.getlocal 0, .getlocal 1, .opt_plus, .leave]
def blockClosure : BlockClosure := { bodyId := 0, captured := [.int 10] }
def applyCode : List ExtInsn :=
  [.getlocal 0, .invokeblock 1, .putobject (.int 1), .opt_plus, .leave]
def blockMainCode : List ExtInsn :=
  [.putobject (.int 10), .setlocal 0, .putself, .putobject (.int 5),
   .send_with_block "apply" 1 blockClosure, .leave]
def blockMethods : List (Prod String (List ExtInsn)) := [("apply", applyCode)]
def blockC0 : CVmExtState :=
  { cfp := [mkCFrame blockMainCode [.int 0] [] 0 0 0 none []],
    env := [], methods := blockMethods, blocks := [blockBody], maxCfpDepth := 8,
    pendingExc := none, pendingRescueTarget := none, inEnsure := false }
def blockA0 : AState :=
  { frames := [mkAFrame blockMainCode [.int 0] [] 0 none []],
    env := [], methods := blockMethods, blocks := [blockBody], maxCfpDepth := 8,
    pendingExc := none, pendingRescueTarget := none, inEnsure := false }
def blockCAfterInvoke : CVmExtState :=
  { cfp := [mkCFrame blockBody [.int 5, .int 10] [] 0 0 0 none [],
            mkCFrame applyCode [.int 5] [] 0 0 2 (some blockClosure) [],
            mkCFrame blockMainCode [.int 10] [] 0 0 5 none []],
    env := [], methods := blockMethods, blocks := [blockBody], maxCfpDepth := 8,
    pendingExc := none, pendingRescueTarget := none, inEnsure := false }
def blockCFinal : CVmExtState :=
  { cfp := [mkCFrame blockMainCode [.int 10] [.int 16] 0 0 6 none []],
    env := [], methods := blockMethods, blocks := [blockBody], maxCfpDepth := 8,
    pendingExc := none, pendingRescueTarget := none, inEnsure := false }
def blockAFinal : AState :=
  { frames := [mkAFrame blockMainCode [.int 10] [.int 16] 6 none []],
    env := [], methods := blockMethods, blocks := [blockBody], maxCfpDepth := 8,
    pendingExc := none, pendingRescueTarget := none, inEnsure := false }

theorem block_closure_invokeblock_refines_captured_env :
    refines blockC0 blockA0 = true /\ cRun 7 blockC0 = .ok blockCAfterInvoke /\
    blockCAfterInvoke.cfp.length = 3 /\
    cTopLocals blockCAfterInvoke = some [Val.int 5, Val.int 10] /\
    cRun 15 blockC0 = .ok blockCFinal /\ aRun 15 blockA0 = .ok blockAFinal /\
    refines blockCFinal blockAFinal = true /\ cTopStack blockCFinal = some [Val.int 16] /\
    aTopStack blockAFinal = some [Val.int 16] := by
  decide

-- Theorem 5: frame overflow and uncaught exception counterexamples
def recCode : List ExtInsn := [.putself, .opt_send_without_block "rec" 0, .leave]
def recMethods : List (Prod String (List ExtInsn)) := [("rec", recCode)]
def overflowC0 : CVmExtState := emptyCState recCode recMethods 2
def overflowA0 : AState := emptyAState recCode recMethods 2
def overflowC3 : CVmExtState :=
  { cfp := [mkCFrame recCode [] [.int 0] 0 0 1 none [],
            mkCFrame recCode [] [] 0 0 2 none []],
    env := [], methods := recMethods, blocks := [], maxCfpDepth := 2,
    pendingExc := none, pendingRescueTarget := none, inEnsure := false }
def overflowA3 : AState :=
  { frames := [mkAFrame recCode [] [.int 0] 1 none [],
               mkAFrame recCode [] [] 2 none []],
    env := [], methods := recMethods, blocks := [], maxCfpDepth := 2,
    pendingExc := none, pendingRescueTarget := none, inEnsure := false }
def uncaughtCode : List ExtInsn := [.putobject (.str "boom"), .raiseExc, .leave]
def uncaughtC0 : CVmExtState := emptyCState uncaughtCode [] 8
def uncaughtA0 : AState := emptyAState uncaughtCode [] 8

theorem uncaught_exception_or_frame_overflow_counterexample :
    cRun 4 overflowC0 = .error .stackLevelTooDeep /\
    aRun 4 overflowA0 = .error .stackLevelTooDeep /\
    overflowC3.cfp.length = 2 /\ overflowC3.cfp.length <= overflowC3.maxCfpDepth /\
    refines overflowC3 overflowA3 = true /\
    cStep overflowC3 = .error .stackLevelTooDeep /\
    aStep overflowA3 = .error .stackLevelTooDeep /\
    cRun 2 uncaughtC0 = .error .uncaughtException /\
    aRun 2 uncaughtA0 = .error .uncaughtException := by
  decide

-- Theorem 6: unmodeled native subsystems fail closed
def verifySubsystem (_ : UnmodeledSubsystem) : CVmExtStatus := .unknown
def verifySubsystemName (_ : String) : CVmExtStatus := .unknown

theorem unmodeled_cvm_ext_subsystem_fails_closed :
    verifySubsystem .gvlThreadSwitch = .unknown /\
    verifySubsystem .fiberCStackSwitch = .unknown /\
    verifySubsystem .gcCompact = .unknown /\
    (forall s : UnmodeledSubsystem, verifySubsystem s = .unknown) /\
    verifySubsystemName "gvl_thread_switch" = .unknown /\
    verifySubsystemName "fiber_c_stack_switch" = .unknown /\
    verifySubsystemName "gc_compact" = .unknown /\
    (forall name : String, verifySubsystemName name = .unknown) := by
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro ?_ ?_)))
  case refine_1 => intro s; cases s <;> rfl
  case refine_2 =>
    refine And.intro rfl (And.intro rfl (And.intro rfl ?_))
    intro name; rfl

end DeepCrubyCVmExt
