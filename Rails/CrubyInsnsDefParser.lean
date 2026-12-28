import Std

namespace CrubyInsnsDefParser

inductive ParseError where
  | missingKeyword
  | missingName
  | missingOpenParen
  | missingParenClose
  | missingArrow
  | missingBodyOpen
  | missingBodyClose
  | trailingTokens
  deriving BEq, DecidableEq, Repr, Inhabited

inductive InsnBodyAst where
  | tokens (ts : List String)
  deriving BEq, DecidableEq, Repr, Inhabited

structure InsnDef where
  name : String
  operands : List String
  pops : List String
  pushes : List String
  body : InsnBodyAst
  deriving BEq, DecidableEq, Repr, Inhabited

def joinSpace : List String -> String
  | [] => ""
  | [x] => x
  | x :: rest => x ++ " " ++ joinSpace rest

def parseDeclsLoop (currentRev : List String) (accRev : List String) :
    List String -> Except ParseError (Prod (List String) (List String))
  | [] => .error .missingParenClose
  | ")" :: rest =>
      let accRev :=
        if currentRev.isEmpty then accRev
        else joinSpace currentRev.reverse :: accRev
      .ok (accRev.reverse, rest)
  | "," :: rest =>
      let accRev :=
        if currentRev.isEmpty then accRev
        else joinSpace currentRev.reverse :: accRev
      parseDeclsLoop [] accRev rest
  | "(" :: _ => .error .missingParenClose
  | tok :: rest => parseDeclsLoop (tok :: currentRev) accRev rest

def parseParenDecls :
    List String -> Except ParseError (Prod (List String) (List String))
  | "(" :: rest => parseDeclsLoop [] [] rest
  | _ => .error .missingOpenParen

def isDelimiterToken (t : String) : Bool :=
  t == "(" || t == ")" || t == "=>" || t == "{" || t == "}" || t == ","

def takeName : List String -> Except ParseError (Prod String (List String))
  | [] => .error .missingName
  | t :: rest =>
      if isDelimiterToken t || t == "" then .error .missingName
      else .ok (t, rest)

def collectBody (depth : Nat) (accRev : List String) :
    List String -> Except ParseError (Prod (List String) (List String))
  | [] => .error .missingBodyClose
  | "{" :: rest => collectBody (depth + 1) ("{" :: accRev) rest
  | "}" :: rest =>
      if depth == 1 then .ok (accRev.reverse, rest)
      else if depth > 1 then collectBody (depth - 1) ("}" :: accRev) rest
      else .error .missingBodyOpen
  | tok :: rest => collectBody depth (tok :: accRev) rest

def parseDefineInsn (tokens : List String) : Except ParseError InsnDef :=
  match tokens with
  | "DEFINE_INSN" :: rest =>
      match takeName rest with
      | .error e => .error e
      | .ok (name, r1) =>
          match parseParenDecls r1 with
          | .error e => .error e
          | .ok (operands, r2) =>
              match parseParenDecls r2 with
              | .error e => .error e
              | .ok (pops, r3) =>
                  match r3 with
                  | "=>" :: r4 =>
                      match parseParenDecls r4 with
                      | .error e => .error e
                      | .ok (pushes, r5) =>
                          match r5 with
                          | "{" :: r6 =>
                              match collectBody 1 [] r6 with
                              | .error e => .error e
                              | .ok (bodyToks, r7) =>
                                  match r7 with
                                  | [] => .ok {
                                      name := name,
                                      operands := operands,
                                      pops := pops,
                                      pushes := pushes,
                                      body := InsnBodyAst.tokens bodyToks
                                    }
                                  | _ => .error .trailingTokens
                          | _ => .error .missingBodyOpen
                  | _ => .error .missingArrow
  | _ => .error .missingKeyword

def stackDelta (d : InsnDef) : Int :=
  (d.pushes.length : Int) - (d.pops.length : Int)

def bodyTokens (d : InsnDef) : List String :=
  match d.body with
  | .tokens ts => ts

def unmodeledMacros : List String :=
  ["RB_VM_LOCK_ENTER", "rb_vm_check_ints", "CALL_SUPER"]

def isUnmodeledToken (t : String) : Bool :=
  unmodeledMacros.any (fun m => t == m)

def hasUnmodeledCMacro (d : InsnDef) : Bool :=
  (bodyTokens d).any isUnmodeledToken

inductive InsnsDefVerdict where
  | proved
  | refuted
  | unknown
  deriving BEq, DecidableEq, Repr, Inhabited

inductive InsnKind where
  | optPlus
  | putobject
  | getlocal
  | branchunless
  | leave
  | generic
  deriving BEq, DecidableEq, Repr, Inhabited

def classifyInsn (name : String) : InsnKind :=
  if name == "opt_plus" then .optPlus
  else if name == "putobject" then .putobject
  else if name == "getlocal" then .getlocal
  else if name == "branchunless" then .branchunless
  else if name == "leave" then .leave
  else .generic

def isValidInsnDef (d : InsnDef) : Bool :=
  if hasUnmodeledCMacro d then false
  else
    match classifyInsn d.name with
    | .optPlus => d.pops.length == 2 && d.pushes.length == 1
    | .putobject => d.pops.length == 0 && d.pushes.length == 1
    | .getlocal => d.pops.length == 0 && d.pushes.length == 1
    | .branchunless => d.pops.length == 1 && d.pushes.length == 0
    | .leave => d.pops.length == 1 && d.pushes.length == 1
    | .generic => true

def verifyParsedInsnDef (d : InsnDef) : InsnsDefVerdict :=
  if hasUnmodeledCMacro d then .unknown
  else if isValidInsnDef d then .proved
  else .refuted

def verifyTokens (tokens : List String) : InsnsDefVerdict :=
  match parseDefineInsn tokens with
  | .error _ => .refuted
  | .ok d => verifyParsedInsnDef d

inductive InsnVal where
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  | nilVal
  | sym (s : String)
  deriving BEq, DecidableEq, Repr, Inhabited

def isTruthy : InsnVal -> Bool
  | .nilVal => false
  | .bool false => false
  | _ => true

structure InsnVmState where
  pc : Nat
  stack : List InsnVal
  locals : List InsnVal
  argVal : InsnVal
  localIndex : Nat
  branchTarget : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

inductive StepControl where
  | next (pc : Nat)
  | jump (target : Nat)
  | ret
  deriving BEq, DecidableEq, Repr, Inhabited

inductive StepResult where
  | ok (stack : List InsnVal) (locals : List InsnVal) (control : StepControl)
  | fault (msg : String)
  | unknown
  deriving BEq, DecidableEq, Repr, Inhabited

def lowerGeneric (d : InsnDef) (st : InsnVmState) : StepResult :=
  if st.stack.length < d.pops.length then
    .fault "stack_underflow"
  else
    let pushed := List.replicate d.pushes.length InsnVal.nilVal
    let rest := st.stack.drop d.pops.length
    .ok (pushed ++ rest) st.locals (.next (st.pc + 1))

def lowerParsedInsn (d : InsnDef) (st : InsnVmState) : StepResult :=
  if hasUnmodeledCMacro d then
    .unknown
  else
    match classifyInsn d.name with
    | .optPlus =>
        match st.stack with
        | .int b :: .int a :: rest =>
            .ok (.int (a + b) :: rest) st.locals (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .putobject =>
        .ok (st.argVal :: st.stack) st.locals (.next (st.pc + 1))
    | .getlocal =>
        match st.locals[st.localIndex]? with
        | some v => .ok (v :: st.stack) st.locals (.next (st.pc + 1))
        | none => .fault "local_out_of_range"
    | .branchunless =>
        match st.stack with
        | v :: rest =>
            .ok rest st.locals
              (if isTruthy v then .next (st.pc + 1) else .jump st.branchTarget)
        | [] => .fault "stack_underflow"
    | .leave =>
        match st.stack with
        | v :: rest => .ok (v :: rest) st.locals .ret
        | [] => .fault "stack_underflow"
    | .generic => lowerGeneric d st

def optPlusTokens : List String :=
  ["DEFINE_INSN", "opt_plus", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ",", "VALUE", "obj", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_plus", "(",
   "recv", ",", "obj", ")", ";", "}"]

def optPlusInsn : InsnDef := {
  name := "opt_plus",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv", "VALUE obj"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_plus", "(", "recv", ",", "obj", ")", ";"]
}

def putobjectTokens : List String :=
  ["DEFINE_INSN", "putobject", "(", "VALUE", "val", ")", "(", ")", "=>", "(",
   "VALUE", "val", ")", "{", "PUSH", "(", "val", ")", ";", "}"]

def putobjectInsn : InsnDef := {
  name := "putobject",
  operands := ["VALUE val"],
  pops := [],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens ["PUSH", "(", "val", ")", ";"]
}

def getlocalTokens : List String :=
  ["DEFINE_INSN", "getlocal", "(", "lindex_t", "idx", ",", "rb_num_t", "level",
   ")", "(", ")", "=>", "(", "VALUE", "val", ")", "{", "val", "=",
   "rb_vm_getlocal", "(", "idx", ",", "level", ")", ";", "}"]

def getlocalInsn : InsnDef := {
  name := "getlocal",
  operands := ["lindex_t idx", "rb_num_t level"],
  pops := [],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "rb_vm_getlocal", "(", "idx", ",", "level", ")", ";"]
}

def branchunlessTokens : List String :=
  ["DEFINE_INSN", "branchunless", "(", "OFFSET", "dst", ")", "(", "VALUE", "val",
   ")", "=>", "(", ")", "{", "if", "(", "!", "RTEST", "(", "val", ")", ")",
   "{", "JUMP", "(", "dst", ")", ";", "}", "}"]

def branchunlessInsn : InsnDef := {
  name := "branchunless",
  operands := ["OFFSET dst"],
  pops := ["VALUE val"],
  pushes := [],
  body := InsnBodyAst.tokens
    ["if", "(", "!", "RTEST", "(", "val", ")", ")", "{", "JUMP", "(", "dst", ")", ";", "}"]
}

def leaveTokens : List String :=
  ["DEFINE_INSN", "leave", "(", ")", "(", "VALUE", "val", ")", "=>", "(",
   "VALUE", "val", ")", "{", "return", "val", ";", "}"]

def leaveInsn : InsnDef := {
  name := "leave",
  operands := [],
  pops := ["VALUE val"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens ["return", "val", ";"]
}

def malformedMissingArrowTokens : List String :=
  ["DEFINE_INSN", "opt_plus", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ",", "VALUE", "obj", ")", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_plus", "(", "recv", ",",
   "obj", ")", ";", "}"]

def malformedMissingBodyTokens : List String :=
  ["DEFINE_INSN", "putobject", "(", "VALUE", "val", ")", "(", ")", "=>", "(",
   "VALUE", "val", ")", "{", "PUSH", "(", "val", ")", ";"]

def unmodeledTokens : List String :=
  ["DEFINE_INSN", "opt_plus", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ",", "VALUE", "obj", ")", "=>", "(",
   "VALUE", "val", ")", "{", "rb_vm_check_ints", "(", "ec", ")", ";",
   "val", "=", "vm_opt_plus", "(", "recv", ",", "obj", ")", ";", "}"]

def unmodeledInsn : InsnDef := {
  name := "opt_plus",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv", "VALUE obj"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["rb_vm_check_ints", "(", "ec", ")", ";",
     "val", "=", "vm_opt_plus", "(", "recv", ",", "obj", ")", ";"]
}

theorem define_insn_stack_delta_exact
    (d : InsnDef) (st : InsnVmState) (newStack : List InsnVal)
    (newLocals : List InsnVal) (ctrl : StepControl)
    (hvalid : isValidInsnDef d = true)
    (hlen : st.stack.length >= d.pops.length)
    (hrun : lowerParsedInsn d st = StepResult.ok newStack newLocals ctrl) :
    (newStack.length : Int) = (st.stack.length : Int) + stackDelta d := by
  have hun : hasUnmodeledCMacro d = false := by
    cases h : hasUnmodeledCMacro d with
    | false => rfl
    | true =>
        have hfalse : isValidInsnDef d = false := by simp [isValidInsnDef, h]
        rw [hfalse] at hvalid
        cases hvalid
  cases hk : classifyInsn d.name with
  | optPlus =>
      have hcond : (d.pops.length == 2 && d.pushes.length == 1) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      have hpops : d.pops.length = 2 := by
        have hc := hcond
        simp at hc
        exact hc.1
      have hpushes : d.pushes.length = 1 := by
        have hc := hcond
        simp at hc
        exact hc.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons v vs =>
          cases v with
          | int b =>
              cases hvs : vs with
              | nil => simp [hstack, hvs] at hrun
              | cons v2 vs2 =>
                  cases v2 with
                  | int a =>
                      simp [hstack, hvs] at hrun
                      cases hrun
                      subst newStack
                      simp [stackDelta, hpops, hpushes]
                      omega
                  | bool _ => simp [hstack, hvs] at hrun
                  | str _ => simp [hstack, hvs] at hrun
                  | nilVal => simp [hstack, hvs] at hrun
                  | sym _ => simp [hstack, hvs] at hrun
          | bool _ => simp [hstack] at hrun
          | str _ => simp [hstack] at hrun
          | nilVal => simp [hstack] at hrun
          | sym _ => simp [hstack] at hrun
  | putobject =>
      have hcond : (d.pops.length == 0 && d.pushes.length == 1) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      have hc := hcond
      simp at hc
      have hpops : d.pops.length = 0 := by
        have heq : d.pops = [] := hc.1
        simp [heq]
      have hpushes : d.pushes.length = 1 := hc.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hrun
      subst newStack
      simp [stackDelta, hpops, hpushes]
  | getlocal =>
      have hcond : (d.pops.length == 0 && d.pushes.length == 1) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      have hc := hcond
      simp at hc
      have hpops : d.pops.length = 0 := by
        have heq : d.pops = [] := hc.1
        simp [heq]
      have hpushes : d.pushes.length = 1 := hc.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hloc : st.locals[st.localIndex]? with
      | none => simp [hloc] at hrun
      | some v =>
          simp [hloc] at hrun
          cases hrun
          subst newStack
          simp [stackDelta, hpops, hpushes]
  | branchunless =>
      have hcond : (d.pops.length == 1 && d.pushes.length == 0) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      have hc := hcond
      simp at hc
      have hpops : d.pops.length = 1 := hc.1
      have hpushes : d.pushes.length = 0 := by
        have heq : d.pushes = [] := hc.2
        simp [heq]
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons v rest =>
          simp [hstack] at hrun
          cases htruth : isTruthy v with
          | true =>
              simp [htruth] at hrun
              cases hrun
              subst newStack
              simp [stackDelta, hpops, hpushes]
              omega
          | false =>
              simp [htruth] at hrun
              cases hrun
              subst newStack
              simp [stackDelta, hpops, hpushes]
              omega
  | leave =>
      have hcond : (d.pops.length == 1 && d.pushes.length == 1) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      have hc := hcond
      simp at hc
      have hpops : d.pops.length = 1 := hc.1
      have hpushes : d.pushes.length = 1 := hc.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons v rest =>
          simp [hstack] at hrun
          cases hrun
          subst newStack
          simp [stackDelta, hpops, hpushes]
  | generic =>
      simp [lowerParsedInsn, hun, hk, lowerGeneric] at hrun
      have hnot : Not (st.stack.length < d.pops.length) := by omega
      simp [hnot] at hrun
      cases hrun
      subst newStack
      simp [stackDelta, List.length_drop, List.length_append, List.length_replicate]
      omega

theorem parsed_opt_plus_matches_cvm_semantics :
    And (parseDefineInsn optPlusTokens = .ok optPlusInsn)
    (And (stackDelta optPlusInsn = -1)
      (forall (a b : Int) (rest locals : List InsnVal) (pc : Nat),
        lowerParsedInsn optPlusInsn
          { pc := pc, stack := InsnVal.int b :: InsnVal.int a :: rest,
            locals := locals, argVal := InsnVal.nilVal, localIndex := 0,
            branchTarget := 0 } =
          StepResult.ok (InsnVal.int (a + b) :: rest) locals (StepControl.next (pc + 1)))) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  case refine_1 => rfl
  case refine_2 => rfl
  case refine_3 =>
    intro a b rest locals pc
    rfl

theorem parsed_putobject_and_getlocal_sound :
    And (parseDefineInsn putobjectTokens = .ok putobjectInsn)
    (And (parseDefineInsn getlocalTokens = .ok getlocalInsn)
    (And (stackDelta putobjectInsn = 1)
    (And (stackDelta getlocalInsn = 1)
    (And (forall (v : InsnVal) (stack locals : List InsnVal) (pc : Nat),
      lowerParsedInsn putobjectInsn
        { pc := pc, stack := stack, locals := locals, argVal := v,
          localIndex := 0, branchTarget := 0 } =
        StepResult.ok (v :: stack) locals (StepControl.next (pc + 1)))
    (forall (idx : Nat) (locals stack : List InsnVal) (pc : Nat) (v : InsnVal),
      locals[idx]? = some v ->
      lowerParsedInsn getlocalInsn
        { pc := pc, stack := stack, locals := locals, argVal := InsnVal.nilVal,
          localIndex := idx, branchTarget := 0 } =
        StepResult.ok (v :: stack) locals (StepControl.next (pc + 1))))))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  case refine_1 => rfl
  case refine_2 => rfl
  case refine_3 => rfl
  case refine_4 => rfl
  case refine_5 =>
    intro v stack locals pc
    rfl
  case refine_6 =>
    intro idx locals stack pc v hget
    simp [lowerParsedInsn, getlocalInsn, hasUnmodeledCMacro, bodyTokens,
      isUnmodeledToken, unmodeledMacros, classifyInsn, hget]

theorem parsed_branchunless_and_leave_sound :
    And (parseDefineInsn branchunlessTokens = .ok branchunlessInsn)
    (And (parseDefineInsn leaveTokens = .ok leaveInsn)
    (And (stackDelta branchunlessInsn = -1)
    (And (stackDelta leaveInsn = 0)
    (And (forall (v : InsnVal) (rest locals : List InsnVal) (pc target : Nat),
      lowerParsedInsn branchunlessInsn
        { pc := pc, stack := v :: rest, locals := locals, argVal := InsnVal.nilVal,
          localIndex := 0, branchTarget := target } =
        StepResult.ok rest locals
          (if isTruthy v then StepControl.next (pc + 1) else StepControl.jump target))
    (forall (v : InsnVal) (rest locals : List InsnVal) (pc : Nat),
      lowerParsedInsn leaveInsn
        { pc := pc, stack := v :: rest, locals := locals, argVal := InsnVal.nilVal,
          localIndex := 0, branchTarget := 0 } =
        StepResult.ok (v :: rest) locals StepControl.ret))))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  case refine_1 => rfl
  case refine_2 => rfl
  case refine_3 => rfl
  case refine_4 => rfl
  case refine_5 =>
    intro v rest locals pc target
    simp [lowerParsedInsn, branchunlessInsn, hasUnmodeledCMacro, bodyTokens,
      isUnmodeledToken, unmodeledMacros, classifyInsn]
  case refine_6 =>
    intro v rest locals pc
    simp [lowerParsedInsn, leaveInsn, hasUnmodeledCMacro, bodyTokens,
      isUnmodeledToken, unmodeledMacros, classifyInsn]

theorem malformed_insns_def_rejected :
    And (parseDefineInsn malformedMissingArrowTokens = .error .missingArrow)
        (parseDefineInsn malformedMissingBodyTokens = .error .missingBodyClose) := by
  constructor
  case left => rfl
  case right => rfl

theorem unmodeled_c_macro_in_insns_def_fails_closed :
    And (forall (d : InsnDef), hasUnmodeledCMacro d = true ->
      And (verifyParsedInsnDef d = InsnsDefVerdict.unknown)
          (verifyParsedInsnDef d != InsnsDefVerdict.proved))
        (And (parseDefineInsn unmodeledTokens = .ok unmodeledInsn)
             (And (hasUnmodeledCMacro unmodeledInsn = true)
                  (And (verifyParsedInsnDef unmodeledInsn = InsnsDefVerdict.unknown)
                       (verifyParsedInsnDef unmodeledInsn != InsnsDefVerdict.proved)))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  case refine_1 =>
    intro d h
    constructor
    case left => simp [verifyParsedInsnDef, h]
    case right =>
      simp [verifyParsedInsnDef, h]
      decide
  case refine_2 => rfl
  case refine_3 => rfl
  case refine_4 => rfl
  case refine_5 => rfl

end CrubyInsnsDefParser
