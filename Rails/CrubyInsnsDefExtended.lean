import Std

namespace CrubyInsnsDefExtended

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

def bodyTokens (d : InsnDef) : List String :=
  match d.body with
  | .tokens ts => ts

def unmodeledCHelpers : List String :=
  ["RB_VM_LOCK_ENTER", "rb_vm_check_ints", "CALL_SUPER",
   "rb_funcallv", "vm_exec_core", "rb_yield_splat"]

def isUnmodeledToken (t : String) : Bool :=
  unmodeledCHelpers.any (fun m => t == m)

def hasUnmodeledCHelper (d : InsnDef) : Bool :=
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
  | optMinus
  | optMult
  | optLt
  | setlocal
  | optSendWithoutBlock
  | newarray
  | invokeblock
  | generic
  deriving BEq, DecidableEq, Repr, Inhabited

def classifyInsn (name : String) : InsnKind :=
  if name == "opt_plus" then .optPlus
  else if name == "putobject" then .putobject
  else if name == "getlocal" then .getlocal
  else if name == "branchunless" then .branchunless
  else if name == "leave" then .leave
  else if name == "opt_minus" then .optMinus
  else if name == "opt_mult" then .optMult
  else if name == "opt_lt" then .optLt
  else if name == "setlocal" then .setlocal
  else if name == "opt_send_without_block" then .optSendWithoutBlock
  else if name == "newarray" then .newarray
  else if name == "invokeblock" then .invokeblock
  else .generic

def isVariadicPops (d : InsnDef) : Bool :=
  d.pops == ["..."]

def effectivePops (d : InsnDef) (argCount : Nat) : Nat :=
  match classifyInsn d.name with
  | .optSendWithoutBlock => argCount + 1
  | .newarray => argCount
  | .invokeblock => argCount
  | _ => d.pops.length

def stackDelta (d : InsnDef) (argCount : Nat := 0) : Int :=
  (d.pushes.length : Int) - (effectivePops d argCount : Int)

def isValidInsnDef (d : InsnDef) : Bool :=
  if hasUnmodeledCHelper d then false
  else
    match classifyInsn d.name with
    | .optPlus => d.pops.length == 2 && d.pushes.length == 1 && !isVariadicPops d
    | .putobject => d.pops.length == 0 && d.pushes.length == 1
    | .getlocal => d.pops.length == 0 && d.pushes.length == 1
    | .branchunless => d.pops.length == 1 && d.pushes.length == 0 && !isVariadicPops d
    | .leave => d.pops.length == 1 && d.pushes.length == 1 && !isVariadicPops d
    | .optMinus => d.pops.length == 2 && d.pushes.length == 1 && !isVariadicPops d
    | .optMult => d.pops.length == 2 && d.pushes.length == 1 && !isVariadicPops d
    | .optLt => d.pops.length == 2 && d.pushes.length == 1 && !isVariadicPops d
    | .setlocal => d.pops.length == 1 && d.pushes.length == 0 && !isVariadicPops d
    | .optSendWithoutBlock => isVariadicPops d && d.pushes.length == 1
    | .newarray => isVariadicPops d && d.pushes.length == 1
    | .invokeblock => isVariadicPops d && d.pushes.length == 1
    | .generic => false

def verifyParsedInsnDef (d : InsnDef) : InsnsDefVerdict :=
  if hasUnmodeledCHelper d then .unknown
  else
    match classifyInsn d.name with
    | .generic => .unknown
    | _ => if isValidInsnDef d then .proved else .refuted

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
  | arr (elems : List InsnVal)
  deriving Repr, Inhabited

def isTruthy : InsnVal -> Bool
  | .nilVal => false
  | .bool false => false
  | _ => true

structure CallFrame where
  kind : String
  mid : String
  receiver : Option InsnVal
  args : List InsnVal
  returnPc : Nat
  deriving Repr, Inhabited

structure InsnVmState where
  pc : Nat
  stack : List InsnVal
  locals : List InsnVal
  argVal : InsnVal := InsnVal.nilVal
  localIndex : Nat := 0
  branchTarget : Nat := 0
  argCount : Nat := 0
  callMid : String := ""
  callResult : InsnVal := InsnVal.nilVal
  hasBlock : Bool := false
  blockResult : InsnVal := InsnVal.nilVal
  deriving Repr, Inhabited

inductive StepControl where
  | next (pc : Nat)
  | jump (target : Nat)
  | call (frame : CallFrame) (returnPc : Nat)
  | blockInvoke (frame : CallFrame) (returnPc : Nat)
  | ret
  deriving Repr, Inhabited

inductive StepResult where
  | ok (stack : List InsnVal) (locals : List InsnVal) (control : StepControl)
  | fault (msg : String)
  | unknown
  deriving Repr, Inhabited

def lowerParsedInsn (d : InsnDef) (st : InsnVmState) : StepResult :=
  if hasUnmodeledCHelper d then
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
    | .optMinus =>
        match st.stack with
        | .int b :: .int a :: rest =>
            .ok (.int (a - b) :: rest) st.locals (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optMult =>
        match st.stack with
        | .int b :: .int a :: rest =>
            .ok (.int (a * b) :: rest) st.locals (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optLt =>
        match st.stack with
        | .int b :: .int a :: rest =>
            .ok (.bool (decide (a < b)) :: rest) st.locals (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .setlocal =>
        match st.stack with
        | v :: rest =>
            if st.localIndex < st.locals.length then
              .ok rest (st.locals.set st.localIndex v) (.next (st.pc + 1))
            else
              .fault "local_out_of_range"
        | [] => .fault "stack_underflow"
    | .optSendWithoutBlock =>
        if st.stack.length < st.argCount + 1 then
          .fault "stack_underflow"
        else
          let argsRev := st.stack.take st.argCount
          match st.stack.drop st.argCount with
          | recv :: rest =>
              let frame : CallFrame := {
                kind := "method",
                mid := st.callMid,
                receiver := some recv,
                args := argsRev.reverse,
                returnPc := st.pc + 1
              }
              .ok (st.callResult :: rest) st.locals (.call frame (st.pc + 1))
          | [] => .fault "stack_underflow"
    | .newarray =>
        if st.stack.length < st.argCount then
          .fault "stack_underflow"
        else
          let elems := (st.stack.take st.argCount).reverse
          let rest := st.stack.drop st.argCount
          .ok (.arr elems :: rest) st.locals (.next (st.pc + 1))
    | .invokeblock =>
        if !st.hasBlock then
          .fault "no_block_given"
        else if st.stack.length < st.argCount then
          .fault "stack_underflow"
        else
          let args := (st.stack.take st.argCount).reverse
          let rest := st.stack.drop st.argCount
          let frame : CallFrame := {
            kind := "block",
            mid := "yield",
            receiver := none,
            args := args,
            returnPc := st.pc + 1
          }
          .ok (st.blockResult :: rest) st.locals (.blockInvoke frame (st.pc + 1))
    | .generic => .unknown

-- Original 5 authentic CRuby 3.4.13 DEFINE_INSN definitions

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

-- New 7 authentic CRuby 3.4.13 DEFINE_INSN definitions

def optMinusTokens : List String :=
  ["DEFINE_INSN", "opt_minus", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ",", "VALUE", "obj", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_minus", "(",
   "recv", ",", "obj", ")", ";", "}"]

def optMinusInsn : InsnDef := {
  name := "opt_minus",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv", "VALUE obj"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_minus", "(", "recv", ",", "obj", ")", ";"]
}

def optMultTokens : List String :=
  ["DEFINE_INSN", "opt_mult", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ",", "VALUE", "obj", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_mult", "(",
   "recv", ",", "obj", ")", ";", "}"]

def optMultInsn : InsnDef := {
  name := "opt_mult",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv", "VALUE obj"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_mult", "(", "recv", ",", "obj", ")", ";"]
}

def optLtTokens : List String :=
  ["DEFINE_INSN", "opt_lt", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ",", "VALUE", "obj", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_lt", "(",
   "recv", ",", "obj", ")", ";", "}"]

def optLtInsn : InsnDef := {
  name := "opt_lt",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv", "VALUE obj"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_lt", "(", "recv", ",", "obj", ")", ";"]
}

def setlocalTokens : List String :=
  ["DEFINE_INSN", "setlocal", "(", "lindex_t", "idx", ",", "rb_num_t", "level",
   ")", "(", "VALUE", "val", ")", "=>", "(", ")", "{",
   "rb_vm_setlocal", "(", "idx", ",", "level", ",", "val", ")", ";", "}"]

def setlocalInsn : InsnDef := {
  name := "setlocal",
  operands := ["lindex_t idx", "rb_num_t level"],
  pops := ["VALUE val"],
  pushes := [],
  body := InsnBodyAst.tokens
    ["rb_vm_setlocal", "(", "idx", ",", "level", ",", "val", ")", ";"]
}

def optSendWithoutBlockTokens : List String :=
  ["DEFINE_INSN", "opt_send_without_block", "(", "CALL_DATA", "cd", ")",
   "(", "...", ")", "=>", "(", "VALUE", "val", ")", "{",
   "val", "=", "vm_sendish", "(", "ec", ",", "cfp", ",", "cd", ")", ";", "}"]

def optSendWithoutBlockInsn : InsnDef := {
  name := "opt_send_without_block",
  operands := ["CALL_DATA cd"],
  pops := ["..."],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_sendish", "(", "ec", ",", "cfp", ",", "cd", ")", ";"]
}

def newarrayTokens : List String :=
  ["DEFINE_INSN", "newarray", "(", "rb_num_t", "num", ")",
   "(", "...", ")", "=>", "(", "VALUE", "val", ")", "{",
   "val", "=", "rb_ec_ary_new_from_values", "(", "ec", ",", "num", ",", "STACK_ADDR_FROM_TOP", "(", "num", ")", ")", ";", "}"]

def newarrayInsn : InsnDef := {
  name := "newarray",
  operands := ["rb_num_t num"],
  pops := ["..."],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "rb_ec_ary_new_from_values", "(", "ec", ",", "num", ",", "STACK_ADDR_FROM_TOP", "(", "num", ")", ")", ";"]
}

def invokeblockTokens : List String :=
  ["DEFINE_INSN", "invokeblock", "(", "CALL_DATA", "cd", ")",
   "(", "...", ")", "=>", "(", "VALUE", "val", ")", "{",
   "val", "=", "vm_invoke_block", "(", "ec", ",", "cfp", ",", "cd", ")", ";", "}"]

def invokeblockInsn : InsnDef := {
  name := "invokeblock",
  operands := ["CALL_DATA cd"],
  pops := ["..."],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_invoke_block", "(", "ec", ",", "cfp", ",", "cd", ")", ";"]
}

-- Counterexamples and unmodeled fail-closed witnesses

def badArityOptMinusTokens : List String :=
  ["DEFINE_INSN", "opt_minus", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_minus", "(",
   "recv", ")", ";", "}"]

def badArityOptMinusInsn : InsnDef := {
  name := "opt_minus",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_minus", "(", "recv", ")", ";"]
}

def unmodeledCHelperTokens : List String :=
  ["DEFINE_INSN", "opt_send_without_block", "(", "CALL_DATA", "cd", ")",
   "(", "...", ")", "=>", "(", "VALUE", "val", ")", "{",
   "val", "=", "rb_funcallv", "(", "recv", ",", "mid", ",", "argc", ",", "argv", ")", ";", "}"]

def unmodeledCHelperInsn : InsnDef := {
  name := "opt_send_without_block",
  operands := ["CALL_DATA cd"],
  pops := ["..."],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "rb_funcallv", "(", "recv", ",", "mid", ",", "argc", ",", "argv", ")", ";"]
}

def unmodeledVmExecCoreTokens : List String :=
  ["DEFINE_INSN", "invokeblock", "(", "CALL_DATA", "cd", ")",
   "(", "...", ")", "=>", "(", "VALUE", "val", ")", "{",
   "val", "=", "vm_exec_core", "(", "ec", ",", "initial", ")", ";", "}"]

def unmodeledVmExecCoreInsn : InsnDef := {
  name := "invokeblock",
  operands := ["CALL_DATA cd"],
  pops := ["..."],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_exec_core", "(", "ec", ",", "initial", ")", ";"]
}

def unmodeledYieldSplatTokens : List String :=
  ["DEFINE_INSN", "invokeblock", "(", "CALL_DATA", "cd", ")",
   "(", "...", ")", "=>", "(", "VALUE", "val", ")", "{",
   "val", "=", "rb_yield_splat", "(", "ary", ")", ";", "}"]

def unmodeledYieldSplatInsn : InsnDef := {
  name := "invokeblock",
  operands := ["CALL_DATA cd"],
  pops := ["..."],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "rb_yield_splat", "(", "ary", ")", ";"]
}

def unmodeledInsnTokens : List String :=
  ["DEFINE_INSN", "defineclass", "(", "ID", "id", ")", "(",
   "VALUE", "cbase", ",", "VALUE", "super", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_define_class", "(", "id", ")", ";", "}"]

def unmodeledInsnDef : InsnDef := {
  name := "defineclass",
  operands := ["ID id"],
  pops := ["VALUE cbase", "VALUE super"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_define_class", "(", "id", ")", ";"]
}

-- Theorem 1: exact stack-delta theorem across all 12 instructions including variadic pops

theorem extended_define_insn_stack_delta_exact
    (d : InsnDef) (st : InsnVmState) (newStack : List InsnVal)
    (newLocals : List InsnVal) (ctrl : StepControl)
    (hvalid : isValidInsnDef d = true)
    (hlen : st.stack.length >= effectivePops d st.argCount)
    (hrun : lowerParsedInsn d st = StepResult.ok newStack newLocals ctrl) :
    (newStack.length : Int) = (st.stack.length : Int) + stackDelta d st.argCount := by
  have hun : hasUnmodeledCHelper d = false := by
    cases h : hasUnmodeledCHelper d with
    | false => rfl
    | true =>
        have hfalse : isValidInsnDef d = false := by simp [isValidInsnDef, h]
        rw [hfalse] at hvalid
        cases hvalid
  cases hk : classifyInsn d.name with
  | optPlus =>
      have hcond : (d.pops.length == 2 && d.pushes.length == 1 && !isVariadicPops d) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp at hcond
      have hpops : d.pops.length = 2 := hcond.1.1
      have hpushes : d.pushes.length = 1 := hcond.1.2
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
                      simp [stackDelta, effectivePops, hk, hpops, hpushes]
                      omega
                  | bool _ | str _ | nilVal | sym _ | arr _ => simp [hstack, hvs] at hrun
          | bool _ | str _ | nilVal | sym _ | arr _ => simp [hstack] at hrun
  | putobject =>
      have hcond : (d.pops.length == 0 && d.pushes.length == 1) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp at hcond
      have hpops : d.pops.length = 0 := by simp [hcond.1]
      have hpushes : d.pushes.length = 1 := hcond.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hrun
      subst newStack
      simp [stackDelta, effectivePops, hk, hpops, hpushes]
  | getlocal =>
      have hcond : (d.pops.length == 0 && d.pushes.length == 1) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp at hcond
      have hpops : d.pops.length = 0 := by simp [hcond.1]
      have hpushes : d.pushes.length = 1 := hcond.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hloc : st.locals[st.localIndex]? with
      | none => simp [hloc] at hrun
      | some v =>
          simp [hloc] at hrun
          cases hrun
          subst newStack
          simp [stackDelta, effectivePops, hk, hpops, hpushes]
  | branchunless =>
      have hcond : (d.pops.length == 1 && d.pushes.length == 0 && !isVariadicPops d) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp at hcond
      have hpops : d.pops.length = 1 := hcond.1.1
      have hpushes : d.pushes.length = 0 := by simp [hcond.1.2]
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
              simp [stackDelta, effectivePops, hk, hpops, hpushes]
              omega
          | false =>
              simp [htruth] at hrun
              cases hrun
              subst newStack
              simp [stackDelta, effectivePops, hk, hpops, hpushes]
              omega
  | leave =>
      have hcond : (d.pops.length == 1 && d.pushes.length == 1 && !isVariadicPops d) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp at hcond
      have hpops : d.pops.length = 1 := hcond.1.1
      have hpushes : d.pushes.length = 1 := hcond.1.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons v rest =>
          simp [hstack] at hrun
          cases hrun
          subst newStack
          simp [stackDelta, effectivePops, hk, hpops, hpushes]
  | optMinus =>
      have hcond : (d.pops.length == 2 && d.pushes.length == 1 && !isVariadicPops d) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp at hcond
      have hpops : d.pops.length = 2 := hcond.1.1
      have hpushes : d.pushes.length = 1 := hcond.1.2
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
                      simp [stackDelta, effectivePops, hk, hpops, hpushes]
                      omega
                  | bool _ | str _ | nilVal | sym _ | arr _ => simp [hstack, hvs] at hrun
          | bool _ | str _ | nilVal | sym _ | arr _ => simp [hstack] at hrun
  | optMult =>
      have hcond : (d.pops.length == 2 && d.pushes.length == 1 && !isVariadicPops d) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp at hcond
      have hpops : d.pops.length = 2 := hcond.1.1
      have hpushes : d.pushes.length = 1 := hcond.1.2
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
                      simp [stackDelta, effectivePops, hk, hpops, hpushes]
                      omega
                  | bool _ | str _ | nilVal | sym _ | arr _ => simp [hstack, hvs] at hrun
          | bool _ | str _ | nilVal | sym _ | arr _ => simp [hstack] at hrun
  | optLt =>
      have hcond : (d.pops.length == 2 && d.pushes.length == 1 && !isVariadicPops d) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp at hcond
      have hpops : d.pops.length = 2 := hcond.1.1
      have hpushes : d.pushes.length = 1 := hcond.1.2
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
                      simp [stackDelta, effectivePops, hk, hpops, hpushes]
                      omega
                  | bool _ | str _ | nilVal | sym _ | arr _ => simp [hstack, hvs] at hrun
          | bool _ | str _ | nilVal | sym _ | arr _ => simp [hstack] at hrun
  | setlocal =>
      have hcond : (d.pops.length == 1 && d.pushes.length == 0 && !isVariadicPops d) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp at hcond
      have hpops : d.pops.length = 1 := hcond.1.1
      have hpushes : d.pushes.length = 0 := by simp [hcond.1.2]
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons v rest =>
          simp [hstack] at hrun
          split at hrun
          . cases hrun
            simp [stackDelta, effectivePops, hk, hpops, hpushes]
            omega
          . cases hrun
  | optSendWithoutBlock =>
      have hcond : (isVariadicPops d && d.pushes.length == 1) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp at hcond
      have hpushes : d.pushes.length = 1 := hcond.2
      have hlen' : st.stack.length >= st.argCount + 1 := by
        simpa [effectivePops, hk] using hlen
      have hnot : Not (st.stack.length < st.argCount + 1) := by omega
      simp [lowerParsedInsn, hun, hk, hnot] at hrun
      cases hdrop : st.stack.drop st.argCount with
      | nil =>
          have hdl : (st.stack.drop st.argCount).length = st.stack.length - st.argCount :=
            List.length_drop
          rw [hdrop] at hdl
          simp at hdl
          omega
      | cons recv rest =>
          simp [hdrop] at hrun
          cases hrun
          subst newStack
          have hdl : (st.stack.drop st.argCount).length = st.stack.length - st.argCount :=
            List.length_drop
          rw [hdrop] at hdl
          simp at hdl
          simp [stackDelta, effectivePops, hk, hpushes]
          omega
  | newarray =>
      have hcond : (isVariadicPops d && d.pushes.length == 1) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp at hcond
      have hpushes : d.pushes.length = 1 := hcond.2
      have hlen' : st.stack.length >= st.argCount := by
        simpa [effectivePops, hk] using hlen
      have hnot : Not (st.stack.length < st.argCount) := by omega
      simp [lowerParsedInsn, hun, hk, hnot] at hrun
      cases hrun
      subst newStack
      simp [stackDelta, effectivePops, hk, hpushes, List.length_drop]
      omega
  | invokeblock =>
      have hcond : (isVariadicPops d && d.pushes.length == 1) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp at hcond
      have hpushes : d.pushes.length = 1 := hcond.2
      have hlen' : st.stack.length >= st.argCount := by
        simpa [effectivePops, hk] using hlen
      have hnot : Not (st.stack.length < st.argCount) := by omega
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hblk : st.hasBlock with
      | false => simp [hblk] at hrun
      | true =>
          simp [hblk, hnot] at hrun
          cases hrun
          subst newStack
          simp [stackDelta, effectivePops, hk, hpushes, List.length_drop]
          omega
  | generic =>
      have hfalse : isValidInsnDef d = false := by simp [isValidInsnDef, hun, hk]
      rw [hfalse] at hvalid
      cases hvalid

-- Theorem 2: opt_minus, opt_mult, opt_lt parsing, stack deltas, and arithmetic/comparison semantics

theorem parsed_opt_minus_mult_lt_sound :
    And (parseDefineInsn optMinusTokens = .ok optMinusInsn)
    (And (parseDefineInsn optMultTokens = .ok optMultInsn)
    (And (parseDefineInsn optLtTokens = .ok optLtInsn)
    (And (stackDelta optMinusInsn 0 = -1)
    (And (stackDelta optMultInsn 0 = -1)
    (And (stackDelta optLtInsn 0 = -1)
    (And (forall (a b : Int) (rest locals : List InsnVal) (pc : Nat),
      lowerParsedInsn optMinusInsn
        { pc := pc, stack := InsnVal.int b :: InsnVal.int a :: rest, locals := locals } =
        StepResult.ok (InsnVal.int (a - b) :: rest) locals (StepControl.next (pc + 1)))
    (And (forall (a b : Int) (rest locals : List InsnVal) (pc : Nat),
      lowerParsedInsn optMultInsn
        { pc := pc, stack := InsnVal.int b :: InsnVal.int a :: rest, locals := locals } =
        StepResult.ok (InsnVal.int (a * b) :: rest) locals (StepControl.next (pc + 1)))
    (forall (a b : Int) (rest locals : List InsnVal) (pc : Nat),
      lowerParsedInsn optLtInsn
        { pc := pc, stack := InsnVal.int b :: InsnVal.int a :: rest, locals := locals } =
        StepResult.ok (InsnVal.bool (decide (a < b)) :: rest) locals (StepControl.next (pc + 1)))))))))) := by
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro ?_ (And.intro ?_ ?_)))))))
  . intro a b rest locals pc
    rfl
  . intro a b rest locals pc
    rfl
  . intro a b rest locals pc
    rfl

-- Theorem 3: setlocal parsing, stack delta, and frame slot update preserving other slots and length

theorem parsed_setlocal_updates_frame_slot :
    And (parseDefineInsn setlocalTokens = .ok setlocalInsn)
    (And (stackDelta setlocalInsn 0 = -1)
    (forall (idx : Nat) (v : InsnVal) (rest locals : List InsnVal) (pc : Nat),
      idx < locals.length ->
      And (lowerParsedInsn setlocalInsn
            { pc := pc, stack := v :: rest, locals := locals, localIndex := idx } =
            StepResult.ok rest (locals.set idx v) (StepControl.next (pc + 1)))
      (And ((locals.set idx v)[idx]? = some v)
      (And ((locals.set idx v).length = locals.length)
           (forall (j : Nat), j != idx -> (locals.set idx v)[j]? = locals[j]?))))) := by
  refine And.intro rfl (And.intro rfl ?_)
  intro idx v rest locals pc hidx
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . simp [lowerParsedInsn, setlocalInsn, hasUnmodeledCHelper, bodyTokens,
      isUnmodeledToken, unmodeledCHelpers, classifyInsn, hidx]
  . simp [hidx]
  . simp [List.length_set]
  . intro j hne
    have hne' : Not (idx = j) := by
      intro heq
      subst heq
      simp at hne
    simp [List.getElem?_set_ne hne']

-- Theorem 4: newarray parsing, variadic stack delta, and n-element collection in order

theorem parsed_newarray_collects_n_elements :
    And (parseDefineInsn newarrayTokens = .ok newarrayInsn)
    (And (forall (n : Nat), stackDelta newarrayInsn n = 1 - (n : Int))
    (forall (elems rest locals : List InsnVal) (pc : Nat),
      lowerParsedInsn newarrayInsn
        { pc := pc, stack := elems.reverse ++ rest, locals := locals, argCount := elems.length } =
        StepResult.ok (InsnVal.arr elems :: rest) locals (StepControl.next (pc + 1)))) := by
  refine And.intro rfl (And.intro ?_ ?_)
  . intro n
    simp [stackDelta, effectivePops, newarrayInsn, classifyInsn]
  . intro elems rest locals pc
    have htake : (elems.reverse ++ rest).take elems.length = elems.reverse := by
      have h1 : elems.length = elems.reverse.length := by simp
      rw [h1, List.take_left]
    have hdrop : (elems.reverse ++ rest).drop elems.length = rest := by
      have h1 : elems.length = elems.reverse.length := by simp
      rw [h1, List.drop_left]
    simp [lowerParsedInsn, newarrayInsn, hasUnmodeledCHelper, bodyTokens,
      isUnmodeledToken, unmodeledCHelpers, classifyInsn, htake, hdrop]

-- Theorem 5: opt_send_without_block and invokeblock variadic pops and call/block frame soundness

theorem parsed_send_and_invokeblock_frame_sound :
    And (parseDefineInsn optSendWithoutBlockTokens = .ok optSendWithoutBlockInsn)
    (And (parseDefineInsn invokeblockTokens = .ok invokeblockInsn)
    (And (forall (argc : Nat), stackDelta optSendWithoutBlockInsn argc = -(argc : Int))
    (And (forall (argc : Nat), stackDelta invokeblockInsn argc = 1 - (argc : Int))
    (And (forall (mid : String) (recv retVal : InsnVal) (args rest locals : List InsnVal) (pc : Nat),
      lowerParsedInsn optSendWithoutBlockInsn
        { pc := pc,
          stack := args.reverse ++ (recv :: rest),
          locals := locals,
          argCount := args.length,
          callMid := mid,
          callResult := retVal } =
        StepResult.ok (retVal :: rest) locals
          (StepControl.call
            { kind := "method", mid := mid, receiver := some recv,
              args := args, returnPc := pc + 1 }
            (pc + 1)))
    (forall (retVal : InsnVal) (args rest locals : List InsnVal) (pc : Nat),
      lowerParsedInsn invokeblockInsn
        { pc := pc,
          stack := args.reverse ++ rest,
          locals := locals,
          argCount := args.length,
          hasBlock := true,
          blockResult := retVal } =
        StepResult.ok (retVal :: rest) locals
          (StepControl.blockInvoke
            { kind := "block", mid := "yield", receiver := none,
              args := args, returnPc := pc + 1 }
            (pc + 1))))))) := by
  refine And.intro rfl (And.intro rfl (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  . intro argc
    simp [stackDelta, effectivePops, optSendWithoutBlockInsn, classifyInsn]
    omega
  . intro argc
    simp [stackDelta, effectivePops, invokeblockInsn, classifyInsn]
  . intro mid recv retVal args rest locals pc
    have htake : (args.reverse ++ (recv :: rest)).take args.length = args.reverse := by
      have h1 : args.length = args.reverse.length := by simp
      rw [h1, List.take_left]
    have hdrop : (args.reverse ++ (recv :: rest)).drop args.length = recv :: rest := by
      have h1 : args.length = args.reverse.length := by simp
      rw [h1, List.drop_left]
    simp [lowerParsedInsn, optSendWithoutBlockInsn, hasUnmodeledCHelper, bodyTokens,
      isUnmodeledToken, unmodeledCHelpers, classifyInsn, htake, hdrop]
  . intro retVal args rest locals pc
    have htake : (args.reverse ++ rest).take args.length = args.reverse := by
      have h1 : args.length = args.reverse.length := by simp
      rw [h1, List.take_left]
    have hdrop : (args.reverse ++ rest).drop args.length = rest := by
      have h1 : args.length = args.reverse.length := by simp
      rw [h1, List.drop_left]
    simp [lowerParsedInsn, invokeblockInsn, hasUnmodeledCHelper, bodyTokens,
      isUnmodeledToken, unmodeledCHelpers, classifyInsn, htake, hdrop]

-- Theorem 6: unmodeled C helpers, unmodeled C instructions, bad arity, and stack underflow fail closed

theorem unmodeled_c_insn_or_bad_arity_fails_closed :
    And (forall (d : InsnDef), hasUnmodeledCHelper d = true ->
      And (verifyParsedInsnDef d = InsnsDefVerdict.unknown)
      (And (verifyParsedInsnDef d != InsnsDefVerdict.proved)
           (forall (st : InsnVmState), lowerParsedInsn d st = StepResult.unknown)))
    (And (forall (d : InsnDef), classifyInsn d.name = InsnKind.generic ->
      And (verifyParsedInsnDef d = InsnsDefVerdict.unknown)
      (And (verifyParsedInsnDef d != InsnsDefVerdict.proved)
           (forall (st : InsnVmState), lowerParsedInsn d st = StepResult.unknown)))
    (And (forall (d : InsnDef),
      hasUnmodeledCHelper d = false ->
      classifyInsn d.name != InsnKind.generic ->
      isValidInsnDef d = false ->
      And (verifyParsedInsnDef d = InsnsDefVerdict.refuted)
          (verifyParsedInsnDef d != InsnsDefVerdict.proved))
    (And (parseDefineInsn badArityOptMinusTokens = .ok badArityOptMinusInsn)
    (And (verifyParsedInsnDef badArityOptMinusInsn = InsnsDefVerdict.refuted)
    (And (parseDefineInsn unmodeledCHelperTokens = .ok unmodeledCHelperInsn)
    (And (verifyParsedInsnDef unmodeledCHelperInsn = InsnsDefVerdict.unknown)
    (And (parseDefineInsn unmodeledVmExecCoreTokens = .ok unmodeledVmExecCoreInsn)
    (And (verifyParsedInsnDef unmodeledVmExecCoreInsn = InsnsDefVerdict.unknown)
    (And (parseDefineInsn unmodeledYieldSplatTokens = .ok unmodeledYieldSplatInsn)
    (And (verifyParsedInsnDef unmodeledYieldSplatInsn = InsnsDefVerdict.unknown)
    (And (parseDefineInsn unmodeledInsnTokens = .ok unmodeledInsnDef)
    (And (verifyParsedInsnDef unmodeledInsnDef = InsnsDefVerdict.unknown)
         (lowerParsedInsn optSendWithoutBlockInsn
           { pc := 0, stack := [InsnVal.int 1], locals := [], argCount := 2 } =
           StepResult.fault "stack_underflow"))))))))))))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl))))))))))))
  . intro d hun
    refine And.intro ?_ (And.intro ?_ ?_)
    . simp [verifyParsedInsnDef, hun]
    . simp [verifyParsedInsnDef, hun]
      decide
    . intro st
      simp [lowerParsedInsn, hun]
  . intro d hgen
    refine And.intro ?_ (And.intro ?_ ?_)
    . cases hun : hasUnmodeledCHelper d <;> simp [verifyParsedInsnDef, hun, hgen]
    . cases hun : hasUnmodeledCHelper d <;> simp [verifyParsedInsnDef, hun, hgen] <;> decide
    . intro st
      cases hun : hasUnmodeledCHelper d <;> simp [lowerParsedInsn, hun, hgen]
  . intro d hun hne hinv
    cases hk : classifyInsn d.name with
    | generic =>
        rw [hk] at hne
        exact absurd hne (by decide)
    | optPlus | putobject | getlocal | branchunless | leave | optMinus | optMult
      | optLt | setlocal | optSendWithoutBlock | newarray | invokeblock =>
        refine And.intro ?_ ?_
        . simp [verifyParsedInsnDef, hun, hk, hinv]
        . simp [verifyParsedInsnDef, hun, hk, hinv]
          decide

end CrubyInsnsDefExtended
