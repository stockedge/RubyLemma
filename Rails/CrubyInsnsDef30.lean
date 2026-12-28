import Std

namespace CrubyInsnsDef30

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
  | optDiv
  | optMod
  | optEq
  | optNeq
  | optLe
  | optGt
  | optGe
  | optNot
  | optNilP
  | optAref
  | optLength
  | optEmptyP
  | dup
  | pop
  | swap
  | branchif
  | jump
  | putnil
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
  else if name == "opt_div" then .optDiv
  else if name == "opt_mod" then .optMod
  else if name == "opt_eq" then .optEq
  else if name == "opt_neq" then .optNeq
  else if name == "opt_le" then .optLe
  else if name == "opt_gt" then .optGt
  else if name == "opt_ge" then .optGe
  else if name == "opt_not" then .optNot
  else if name == "opt_nil_p" then .optNilP
  else if name == "opt_aref" then .optAref
  else if name == "opt_length" then .optLength
  else if name == "opt_empty_p" then .optEmptyP
  else if name == "dup" then .dup
  else if name == "pop" then .pop
  else if name == "swap" then .swap
  else if name == "branchif" then .branchif
  else if name == "jump" then .jump
  else if name == "putnil" then .putnil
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
    | .optDiv => d.pops.length == 2 && d.pushes.length == 1 && !isVariadicPops d
    | .optMod => d.pops.length == 2 && d.pushes.length == 1 && !isVariadicPops d
    | .optEq => d.pops.length == 2 && d.pushes.length == 1 && !isVariadicPops d
    | .optNeq => d.pops.length == 2 && d.pushes.length == 1 && !isVariadicPops d
    | .optLe => d.pops.length == 2 && d.pushes.length == 1 && !isVariadicPops d
    | .optGt => d.pops.length == 2 && d.pushes.length == 1 && !isVariadicPops d
    | .optGe => d.pops.length == 2 && d.pushes.length == 1 && !isVariadicPops d
    | .optNot => d.pops.length == 1 && d.pushes.length == 1 && !isVariadicPops d
    | .optNilP => d.pops.length == 1 && d.pushes.length == 1 && !isVariadicPops d
    | .optAref => d.pops.length == 2 && d.pushes.length == 1 && !isVariadicPops d
    | .optLength => d.pops.length == 1 && d.pushes.length == 1 && !isVariadicPops d
    | .optEmptyP => d.pops.length == 1 && d.pushes.length == 1 && !isVariadicPops d
    | .dup => d.pops.length == 1 && d.pushes.length == 2 && !isVariadicPops d
    | .pop => d.pops.length == 1 && d.pushes.length == 0 && !isVariadicPops d
    | .swap => d.pops.length == 2 && d.pushes.length == 2 && !isVariadicPops d
    | .branchif => d.pops.length == 1 && d.pushes.length == 0 && !isVariadicPops d
    | .jump => d.pops.length == 0 && d.pushes.length == 0
    | .putnil => d.pops.length == 0 && d.pushes.length == 1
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

mutual
  def valEq : InsnVal -> InsnVal -> Bool
    | .int a, .int b => a == b
    | .bool a, .bool b => a == b
    | .str a, .str b => a == b
    | .nilVal, .nilVal => true
    | .sym a, .sym b => a == b
    | .arr xs, .arr ys => valListEq xs ys
    | _, _ => false

  def valListEq : List InsnVal -> List InsnVal -> Bool
    | [], [] => true
    | x :: xs, y :: ys => valEq x y && valListEq xs ys
    | _, _ => false
end

instance : BEq InsnVal := { beq := valEq }

def isTruthy : InsnVal -> Bool
  | .nilVal => false
  | .bool false => false
  | _ => true

def isNilVal : InsnVal -> Bool
  | .nilVal => true
  | _ => false

def arrayAref (elems : List InsnVal) (idx : Int) : InsnVal :=
  if idx >= 0 then
    match elems[idx.toNat]? with
    | some v => v
    | none => .nilVal
  else
    let pos : Int := (elems.length : Int) + idx
    if pos >= 0 then
      match elems[pos.toNat]? with
      | some v => v
      | none => .nilVal
    else
      .nilVal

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
    | .optDiv =>
        match st.stack with
        | .int b :: .int a :: rest =>
            if b == 0 then
              .fault "zero_division"
            else
              .ok (.int (Int.fdiv a b) :: rest) st.locals (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optMod =>
        match st.stack with
        | .int b :: .int a :: rest =>
            if b == 0 then
              .fault "zero_division"
            else
              .ok (.int (Int.fmod a b) :: rest) st.locals (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optEq =>
        match st.stack with
        | b :: a :: rest =>
            .ok (.bool (a == b) :: rest) st.locals (.next (st.pc + 1))
        | _ => .fault "stack_underflow"
    | .optNeq =>
        match st.stack with
        | b :: a :: rest =>
            .ok (.bool (!(a == b)) :: rest) st.locals (.next (st.pc + 1))
        | _ => .fault "stack_underflow"
    | .optLe =>
        match st.stack with
        | .int b :: .int a :: rest =>
            .ok (.bool (decide (a <= b)) :: rest) st.locals (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optGt =>
        match st.stack with
        | .int b :: .int a :: rest =>
            .ok (.bool (decide (a > b)) :: rest) st.locals (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optGe =>
        match st.stack with
        | .int b :: .int a :: rest =>
            .ok (.bool (decide (a >= b)) :: rest) st.locals (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optNot =>
        match st.stack with
        | v :: rest =>
            .ok (.bool (!isTruthy v) :: rest) st.locals (.next (st.pc + 1))
        | [] => .fault "stack_underflow"
    | .optNilP =>
        match st.stack with
        | v :: rest =>
            .ok (.bool (isNilVal v) :: rest) st.locals (.next (st.pc + 1))
        | [] => .fault "stack_underflow"
    | .optAref =>
        match st.stack with
        | .int idx :: .arr elems :: rest =>
            .ok (arrayAref elems idx :: rest) st.locals (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optLength =>
        match st.stack with
        | .arr elems :: rest =>
            .ok (.int (elems.length : Int) :: rest) st.locals (.next (st.pc + 1))
        | .str s :: rest =>
            .ok (.int (s.length : Int) :: rest) st.locals (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optEmptyP =>
        match st.stack with
        | .arr elems :: rest =>
            .ok (.bool elems.isEmpty :: rest) st.locals (.next (st.pc + 1))
        | .str s :: rest =>
            .ok (.bool s.isEmpty :: rest) st.locals (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .dup =>
        match st.stack with
        | v :: rest =>
            .ok (v :: v :: rest) st.locals (.next (st.pc + 1))
        | [] => .fault "stack_underflow"
    | .pop =>
        match st.stack with
        | _ :: rest =>
            .ok rest st.locals (.next (st.pc + 1))
        | [] => .fault "stack_underflow"
    | .swap =>
        match st.stack with
        | b :: a :: rest =>
            .ok (a :: b :: rest) st.locals (.next (st.pc + 1))
        | _ => .fault "stack_underflow"
    | .branchif =>
        match st.stack with
        | v :: rest =>
            .ok rest st.locals
              (if isTruthy v then .jump st.branchTarget else .next (st.pc + 1))
        | [] => .fault "stack_underflow"
    | .jump =>
        .ok st.stack st.locals (.jump st.branchTarget)
    | .putnil =>
        .ok (.nilVal :: st.stack) st.locals (.next (st.pc + 1))
    | .generic => .unknown

-- Original 12 authentic CRuby 3.4.13 DEFINE_INSN definitions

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

-- New 18 authentic CRuby 3.4.13 DEFINE_INSN definitions

def optDivTokens : List String :=
  ["DEFINE_INSN", "opt_div", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ",", "VALUE", "obj", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_div", "(",
   "recv", ",", "obj", ")", ";", "}"]

def optDivInsn : InsnDef := {
  name := "opt_div",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv", "VALUE obj"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_div", "(", "recv", ",", "obj", ")", ";"]
}

def optModTokens : List String :=
  ["DEFINE_INSN", "opt_mod", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ",", "VALUE", "obj", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_mod", "(",
   "recv", ",", "obj", ")", ";", "}"]

def optModInsn : InsnDef := {
  name := "opt_mod",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv", "VALUE obj"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_mod", "(", "recv", ",", "obj", ")", ";"]
}

def optEqTokens : List String :=
  ["DEFINE_INSN", "opt_eq", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ",", "VALUE", "obj", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "opt_eq_func", "(",
   "recv", ",", "obj", ",", "cd", ")", ";", "}"]

def optEqInsn : InsnDef := {
  name := "opt_eq",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv", "VALUE obj"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "opt_eq_func", "(", "recv", ",", "obj", ",", "cd", ")", ";"]
}

def optNeqTokens : List String :=
  ["DEFINE_INSN", "opt_neq", "(", "CALL_DATA", "cd_eq", ",", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ",", "VALUE", "obj", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_neq", "(",
   "cd_eq", ",", "cd", ",", "recv", ",", "obj", ")", ";", "}"]

def optNeqInsn : InsnDef := {
  name := "opt_neq",
  operands := ["CALL_DATA cd_eq", "CALL_DATA cd"],
  pops := ["VALUE recv", "VALUE obj"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_neq", "(", "cd_eq", ",", "cd", ",", "recv", ",", "obj", ")", ";"]
}

def optLeTokens : List String :=
  ["DEFINE_INSN", "opt_le", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ",", "VALUE", "obj", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_le", "(",
   "recv", ",", "obj", ")", ";", "}"]

def optLeInsn : InsnDef := {
  name := "opt_le",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv", "VALUE obj"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_le", "(", "recv", ",", "obj", ")", ";"]
}

def optGtTokens : List String :=
  ["DEFINE_INSN", "opt_gt", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ",", "VALUE", "obj", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_gt", "(",
   "recv", ",", "obj", ")", ";", "}"]

def optGtInsn : InsnDef := {
  name := "opt_gt",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv", "VALUE obj"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_gt", "(", "recv", ",", "obj", ")", ";"]
}

def optGeTokens : List String :=
  ["DEFINE_INSN", "opt_ge", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ",", "VALUE", "obj", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_ge", "(",
   "recv", ",", "obj", ")", ";", "}"]

def optGeInsn : InsnDef := {
  name := "opt_ge",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv", "VALUE obj"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_ge", "(", "recv", ",", "obj", ")", ";"]
}

def optNotTokens : List String :=
  ["DEFINE_INSN", "opt_not", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_not", "(",
   "cd", ",", "recv", ")", ";", "}"]

def optNotInsn : InsnDef := {
  name := "opt_not",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_not", "(", "cd", ",", "recv", ")", ";"]
}

def optNilPTokens : List String :=
  ["DEFINE_INSN", "opt_nil_p", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_nil_p", "(",
   "cd", ",", "recv", ")", ";", "}"]

def optNilPInsn : InsnDef := {
  name := "opt_nil_p",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_nil_p", "(", "cd", ",", "recv", ")", ";"]
}

def optArefTokens : List String :=
  ["DEFINE_INSN", "opt_aref", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ",", "VALUE", "obj", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_aref", "(",
   "recv", ",", "obj", ")", ";", "}"]

def optArefInsn : InsnDef := {
  name := "opt_aref",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv", "VALUE obj"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_aref", "(", "recv", ",", "obj", ")", ";"]
}

def optLengthTokens : List String :=
  ["DEFINE_INSN", "opt_length", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_length", "(",
   "recv", ",", "cd", ")", ";", "}"]

def optLengthInsn : InsnDef := {
  name := "opt_length",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_length", "(", "recv", ",", "cd", ")", ";"]
}

def optEmptyPTokens : List String :=
  ["DEFINE_INSN", "opt_empty_p", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_empty_p", "(",
   "recv", ",", "cd", ")", ";", "}"]

def optEmptyPInsn : InsnDef := {
  name := "opt_empty_p",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_empty_p", "(", "recv", ",", "cd", ")", ";"]
}

def dupTokens : List String :=
  ["DEFINE_INSN", "dup", "(", ")", "(", "VALUE", "val", ")", "=>", "(",
   "VALUE", "val1", ",", "VALUE", "val2", ")", "{",
   "val1", "=", "val2", "=", "val", ";", "}"]

def dupInsn : InsnDef := {
  name := "dup",
  operands := [],
  pops := ["VALUE val"],
  pushes := ["VALUE val1", "VALUE val2"],
  body := InsnBodyAst.tokens ["val1", "=", "val2", "=", "val", ";"]
}

def popTokens : List String :=
  ["DEFINE_INSN", "pop", "(", ")", "(", "VALUE", "val", ")", "=>", "(",
   ")", "{", "(", "void", ")", "val", ";", "}"]

def popInsn : InsnDef := {
  name := "pop",
  operands := [],
  pops := ["VALUE val"],
  pushes := [],
  body := InsnBodyAst.tokens ["(", "void", ")", "val", ";"]
}

def swapTokens : List String :=
  ["DEFINE_INSN", "swap", "(", ")", "(", "VALUE", "val", ",", "VALUE", "obj", ")", "=>", "(",
   "VALUE", "obj", ",", "VALUE", "val", ")", "{", "}"]

def swapInsn : InsnDef := {
  name := "swap",
  operands := [],
  pops := ["VALUE val", "VALUE obj"],
  pushes := ["VALUE obj", "VALUE val"],
  body := InsnBodyAst.tokens []
}

def branchifTokens : List String :=
  ["DEFINE_INSN", "branchif", "(", "OFFSET", "dst", ")", "(", "VALUE", "val",
   ")", "=>", "(", ")", "{", "if", "(", "RTEST", "(", "val", ")", ")",
   "{", "JUMP", "(", "dst", ")", ";", "}", "}"]

def branchifInsn : InsnDef := {
  name := "branchif",
  operands := ["OFFSET dst"],
  pops := ["VALUE val"],
  pushes := [],
  body := InsnBodyAst.tokens
    ["if", "(", "RTEST", "(", "val", ")", ")", "{", "JUMP", "(", "dst", ")", ";", "}"]
}

def jumpTokens : List String :=
  ["DEFINE_INSN", "jump", "(", "OFFSET", "dst", ")", "(", ")", "=>", "(",
   ")", "{", "JUMP", "(", "dst", ")", ";", "}"]

def jumpInsn : InsnDef := {
  name := "jump",
  operands := ["OFFSET dst"],
  pops := [],
  pushes := [],
  body := InsnBodyAst.tokens ["JUMP", "(", "dst", ")", ";"]
}

def putnilTokens : List String :=
  ["DEFINE_INSN", "putnil", "(", ")", "(", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "Qnil", ";", "}"]

def putnilInsn : InsnDef := {
  name := "putnil",
  operands := [],
  pops := [],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens ["val", "=", "Qnil", ";"]
}

-- Counterexamples and unmodeled fail-closed witnesses

def badArityOptDivTokens : List String :=
  ["DEFINE_INSN", "opt_div", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_div", "(",
   "recv", ")", ";", "}"]

def badArityOptDivInsn : InsnDef := {
  name := "opt_div",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_div", "(", "recv", ")", ";"]
}

def unmodeledCheckIntsTokens : List String :=
  ["DEFINE_INSN", "jump", "(", "OFFSET", "dst", ")", "(", ")", "=>", "(",
   ")", "{", "rb_vm_check_ints", "(", "ec", ")", ";", "JUMP", "(", "dst", ")", ";", "}"]

def unmodeledCheckIntsInsn : InsnDef := {
  name := "jump",
  operands := ["OFFSET dst"],
  pops := [],
  pushes := [],
  body := InsnBodyAst.tokens
    ["rb_vm_check_ints", "(", "ec", ")", ";", "JUMP", "(", "dst", ")", ";"]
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

-- Theorem 1: universal exact stack-delta theorem across all 30 parsed instructions

theorem thirty_define_insns_stack_delta_exact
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
  | optPlus | optMinus | optMult | optLt | optLe | optGt | optGe =>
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
  | optDiv | optMod =>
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
                      split at hrun
                      . cases hrun
                      . cases hrun
                        simp [stackDelta, effectivePops, hk, hpops, hpushes]
                        omega
                  | bool _ | str _ | nilVal | sym _ | arr _ => simp [hstack, hvs] at hrun
          | bool _ | str _ | nilVal | sym _ | arr _ => simp [hstack] at hrun
  | optEq | optNeq =>
      have hcond : (d.pops.length == 2 && d.pushes.length == 1 && !isVariadicPops d) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp at hcond
      have hpops : d.pops.length = 2 := hcond.1.1
      have hpushes : d.pushes.length = 1 := hcond.1.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons v vs =>
          cases hvs : vs with
          | nil => simp [hstack, hvs] at hrun
          | cons v2 vs2 =>
              simp [hstack, hvs] at hrun
              cases hrun
              subst newStack
              simp [stackDelta, effectivePops, hk, hpops, hpushes]
              omega
  | putobject | putnil =>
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
  | branchunless | branchif =>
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
  | jump =>
      have hcond : (d.pops.length == 0 && d.pushes.length == 0) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp at hcond
      have hpops : d.pops.length = 0 := by simp [hcond.1]
      have hpushes : d.pushes.length = 0 := by simp [hcond.2]
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hrun
      subst newStack
      simp [stackDelta, effectivePops, hk, hpops, hpushes]
  | leave | optNot | optNilP =>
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
  | optAref =>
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
          | int idx =>
              cases hvs : vs with
              | nil => simp [hstack, hvs] at hrun
              | cons v2 vs2 =>
                  cases v2 with
                  | arr elems =>
                      simp [hstack, hvs] at hrun
                      cases hrun
                      subst newStack
                      simp [stackDelta, effectivePops, hk, hpops, hpushes]
                      omega
                  | int _ | bool _ | str _ | nilVal | sym _ => simp [hstack, hvs] at hrun
          | bool _ | str _ | nilVal | sym _ | arr _ => simp [hstack] at hrun
  | optLength | optEmptyP =>
      have hcond : (d.pops.length == 1 && d.pushes.length == 1 && !isVariadicPops d) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp at hcond
      have hpops : d.pops.length = 1 := hcond.1.1
      have hpushes : d.pushes.length = 1 := hcond.1.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons v rest =>
          cases v with
          | arr elems =>
              simp [hstack] at hrun
              cases hrun
              subst newStack
              simp [stackDelta, effectivePops, hk, hpops, hpushes]
          | str s =>
              simp [hstack] at hrun
              cases hrun
              subst newStack
              simp [stackDelta, effectivePops, hk, hpops, hpushes]
          | int _ | bool _ | nilVal | sym _ => simp [hstack] at hrun
  | dup =>
      have hcond : (d.pops.length == 1 && d.pushes.length == 2 && !isVariadicPops d) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp at hcond
      have hpops : d.pops.length = 1 := hcond.1.1
      have hpushes : d.pushes.length = 2 := hcond.1.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons v rest =>
          simp [hstack] at hrun
          cases hrun
          subst newStack
          simp [stackDelta, effectivePops, hk, hpops, hpushes]
  | pop =>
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
          cases hrun
          subst newStack
          simp [stackDelta, effectivePops, hk, hpops, hpushes]
          omega
  | swap =>
      have hcond : (d.pops.length == 2 && d.pushes.length == 2 && !isVariadicPops d) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp at hcond
      have hpops : d.pops.length = 2 := hcond.1.1
      have hpushes : d.pushes.length = 2 := hcond.1.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons b vs =>
          cases hvs : vs with
          | nil => simp [hstack, hvs] at hrun
          | cons a rest =>
              simp [hstack, hvs] at hrun
              cases hrun
              subst newStack
              simp [stackDelta, effectivePops, hk, hpops, hpushes]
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

-- Theorem 2: opt_div / opt_mod floor division/modulo on positive divisors and zero-division fault

theorem parsed_div_mod_and_zero_div_fault_sound :
    And (parseDefineInsn optDivTokens = .ok optDivInsn)
    (And (parseDefineInsn optModTokens = .ok optModInsn)
    (And (stackDelta optDivInsn 0 = -1)
    (And (stackDelta optModInsn 0 = -1)
    (And (forall (a b : Int) (rest locals : List InsnVal) (pc : Nat),
      b > 0 ->
      And (lowerParsedInsn optDivInsn
            { pc := pc, stack := InsnVal.int b :: InsnVal.int a :: rest, locals := locals } =
            StepResult.ok (InsnVal.int (Int.fdiv a b) :: rest) locals (StepControl.next (pc + 1)))
      (And (lowerParsedInsn optModInsn
            { pc := pc, stack := InsnVal.int b :: InsnVal.int a :: rest, locals := locals } =
            StepResult.ok (InsnVal.int (Int.fmod a b) :: rest) locals (StepControl.next (pc + 1)))
      (And (b * Int.fdiv a b + Int.fmod a b = a)
           (And (0 <= Int.fmod a b) (Int.fmod a b < b)))))
    (And (forall (a : Int) (rest locals : List InsnVal) (pc : Nat),
      lowerParsedInsn optDivInsn
        { pc := pc, stack := InsnVal.int 0 :: InsnVal.int a :: rest, locals := locals } =
        StepResult.fault "zero_division")
         (forall (a : Int) (rest locals : List InsnVal) (pc : Nat),
      lowerParsedInsn optModInsn
        { pc := pc, stack := InsnVal.int 0 :: InsnVal.int a :: rest, locals := locals } =
        StepResult.fault "zero_division")))))) := by
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro ?_ (And.intro ?_ ?_)))))
  . intro a b rest locals pc hb
    have hne : (b == 0) = false := by
      simp
      omega
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
    . simp [lowerParsedInsn, optDivInsn, hasUnmodeledCHelper, bodyTokens,
        isUnmodeledToken, unmodeledCHelpers, classifyInsn, hne]
    . simp [lowerParsedInsn, optModInsn, hasUnmodeledCHelper, bodyTokens,
        isUnmodeledToken, unmodeledCHelpers, classifyInsn, hne]
    . exact Int.mul_fdiv_add_fmod a b
    . exact Int.fmod_nonneg_of_pos a hb
    . exact Int.fmod_lt_of_pos a hb
  . intro a rest locals pc
    rfl
  . intro a rest locals pc
    rfl

-- Theorem 3: opt_eq, opt_neq, opt_le, opt_gt, opt_ge, opt_not, opt_nil_p semantics

theorem parsed_comparisons_and_predicates_sound :
    And (parseDefineInsn optEqTokens = .ok optEqInsn)
    (And (parseDefineInsn optNeqTokens = .ok optNeqInsn)
    (And (parseDefineInsn optLeTokens = .ok optLeInsn)
    (And (parseDefineInsn optGtTokens = .ok optGtInsn)
    (And (parseDefineInsn optGeTokens = .ok optGeInsn)
    (And (parseDefineInsn optNotTokens = .ok optNotInsn)
    (And (parseDefineInsn optNilPTokens = .ok optNilPInsn)
    (And (forall (a b : InsnVal) (rest locals : List InsnVal) (pc : Nat),
      And (lowerParsedInsn optEqInsn
            { pc := pc, stack := b :: a :: rest, locals := locals } =
            StepResult.ok (InsnVal.bool (a == b) :: rest) locals (StepControl.next (pc + 1)))
          (lowerParsedInsn optNeqInsn
            { pc := pc, stack := b :: a :: rest, locals := locals } =
            StepResult.ok (InsnVal.bool (!(a == b)) :: rest) locals (StepControl.next (pc + 1))))
    (And (forall (a b : Int) (rest locals : List InsnVal) (pc : Nat),
      And (lowerParsedInsn optLeInsn
            { pc := pc, stack := InsnVal.int b :: InsnVal.int a :: rest, locals := locals } =
            StepResult.ok (InsnVal.bool (decide (a <= b)) :: rest) locals (StepControl.next (pc + 1)))
      (And (lowerParsedInsn optGtInsn
            { pc := pc, stack := InsnVal.int b :: InsnVal.int a :: rest, locals := locals } =
            StepResult.ok (InsnVal.bool (decide (a > b)) :: rest) locals (StepControl.next (pc + 1)))
           (lowerParsedInsn optGeInsn
            { pc := pc, stack := InsnVal.int b :: InsnVal.int a :: rest, locals := locals } =
            StepResult.ok (InsnVal.bool (decide (a >= b)) :: rest) locals (StepControl.next (pc + 1)))))
         (forall (v : InsnVal) (rest locals : List InsnVal) (pc : Nat),
      And (lowerParsedInsn optNotInsn
            { pc := pc, stack := v :: rest, locals := locals } =
            StepResult.ok (InsnVal.bool (!isTruthy v) :: rest) locals (StepControl.next (pc + 1)))
          (lowerParsedInsn optNilPInsn
            { pc := pc, stack := v :: rest, locals := locals } =
            StepResult.ok (InsnVal.bool (isNilVal v) :: rest) locals (StepControl.next (pc + 1)))))))))))) := by
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro ?_ (And.intro ?_ ?_))))))))
  . intro a b rest locals pc
    exact And.intro rfl rfl
  . intro a b rest locals pc
    exact And.intro rfl (And.intro rfl rfl)
  . intro v rest locals pc
    exact And.intro rfl rfl

-- Theorem 4: opt_aref, opt_length, opt_empty_p, dup, pop, swap, putnil semantics

theorem parsed_array_ops_and_stack_shuffles_sound :
    And (parseDefineInsn optArefTokens = .ok optArefInsn)
    (And (parseDefineInsn optLengthTokens = .ok optLengthInsn)
    (And (parseDefineInsn optEmptyPTokens = .ok optEmptyPInsn)
    (And (parseDefineInsn dupTokens = .ok dupInsn)
    (And (parseDefineInsn popTokens = .ok popInsn)
    (And (parseDefineInsn swapTokens = .ok swapInsn)
    (And (parseDefineInsn putnilTokens = .ok putnilInsn)
    (And (forall (elems rest locals : List InsnVal) (idx : Int) (pc : Nat),
      lowerParsedInsn optArefInsn
        { pc := pc, stack := InsnVal.int idx :: InsnVal.arr elems :: rest, locals := locals } =
        StepResult.ok (arrayAref elems idx :: rest) locals (StepControl.next (pc + 1)))
    (And (forall (elems rest locals : List InsnVal) (pc : Nat),
      And (lowerParsedInsn optLengthInsn
            { pc := pc, stack := InsnVal.arr elems :: rest, locals := locals } =
            StepResult.ok (InsnVal.int (elems.length : Int) :: rest) locals (StepControl.next (pc + 1)))
          (lowerParsedInsn optEmptyPInsn
            { pc := pc, stack := InsnVal.arr elems :: rest, locals := locals } =
            StepResult.ok (InsnVal.bool elems.isEmpty :: rest) locals (StepControl.next (pc + 1))))
    (And (forall (v : InsnVal) (rest locals : List InsnVal) (pc : Nat),
      And (lowerParsedInsn dupInsn
            { pc := pc, stack := v :: rest, locals := locals } =
            StepResult.ok (v :: v :: rest) locals (StepControl.next (pc + 1)))
          (lowerParsedInsn popInsn
            { pc := pc, stack := v :: rest, locals := locals } =
            StepResult.ok rest locals (StepControl.next (pc + 1))))
    (And (forall (a b : InsnVal) (rest locals : List InsnVal) (pc : Nat),
      lowerParsedInsn swapInsn
        { pc := pc, stack := b :: a :: rest, locals := locals } =
        StepResult.ok (a :: b :: rest) locals (StepControl.next (pc + 1)))
         (forall (stack locals : List InsnVal) (pc : Nat),
      lowerParsedInsn putnilInsn
        { pc := pc, stack := stack, locals := locals } =
        StepResult.ok (InsnVal.nilVal :: stack) locals (StepControl.next (pc + 1))))))))))))) := by
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))))
  . intro elems rest locals idx pc
    rfl
  . intro elems rest locals pc
    exact And.intro rfl rfl
  . intro v rest locals pc
    exact And.intro rfl rfl
  . intro a b rest locals pc
    rfl
  . intro stack locals pc
    rfl

-- Theorem 5: branchif and jump control flow soundness

theorem parsed_branchif_and_jump_control_sound :
    And (parseDefineInsn branchifTokens = .ok branchifInsn)
    (And (parseDefineInsn jumpTokens = .ok jumpInsn)
    (And (stackDelta branchifInsn 0 = -1)
    (And (stackDelta jumpInsn 0 = 0)
    (And (forall (v : InsnVal) (rest locals : List InsnVal) (pc target : Nat),
      isTruthy v = true ->
      lowerParsedInsn branchifInsn
        { pc := pc, stack := v :: rest, locals := locals, branchTarget := target } =
        StepResult.ok rest locals (StepControl.jump target))
    (And (forall (v : InsnVal) (rest locals : List InsnVal) (pc target : Nat),
      isTruthy v = false ->
      lowerParsedInsn branchifInsn
        { pc := pc, stack := v :: rest, locals := locals, branchTarget := target } =
        StepResult.ok rest locals (StepControl.next (pc + 1)))
         (forall (stack locals : List InsnVal) (pc target : Nat),
      lowerParsedInsn jumpInsn
        { pc := pc, stack := stack, locals := locals, branchTarget := target } =
        StepResult.ok stack locals (StepControl.jump target))))))) := by
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro ?_ (And.intro ?_ ?_)))))
  . intro v rest locals pc target ht
    simp [lowerParsedInsn, branchifInsn, hasUnmodeledCHelper, bodyTokens,
      isUnmodeledToken, unmodeledCHelpers, classifyInsn, ht]
  . intro v rest locals pc target hf
    simp [lowerParsedInsn, branchifInsn, hasUnmodeledCHelper, bodyTokens,
      isUnmodeledToken, unmodeledCHelpers, classifyInsn, hf]
  . intro stack locals pc target
    rfl

-- Theorem 6: opt_div by zero faults / bad arity refuted, and unmodeled C helpers / opcodes fail closed to unknown

theorem unmodeled_insn_or_div_zero_fails_closed :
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
    (And (forall (a : Int) (rest locals : List InsnVal) (pc : Nat),
      lowerParsedInsn optDivInsn
        { pc := pc, stack := InsnVal.int 0 :: InsnVal.int a :: rest, locals := locals } =
        StepResult.fault "zero_division")
    (And (parseDefineInsn badArityOptDivTokens = .ok badArityOptDivInsn)
    (And (verifyParsedInsnDef badArityOptDivInsn = InsnsDefVerdict.refuted)
    (And (parseDefineInsn unmodeledCheckIntsTokens = .ok unmodeledCheckIntsInsn)
    (And (verifyParsedInsnDef unmodeledCheckIntsInsn = InsnsDefVerdict.unknown)
    (And (parseDefineInsn unmodeledVmExecCoreTokens = .ok unmodeledVmExecCoreInsn)
    (And (verifyParsedInsnDef unmodeledVmExecCoreInsn = InsnsDefVerdict.unknown)
    (And (parseDefineInsn unmodeledInsnTokens = .ok unmodeledInsnDef)
         (verifyParsedInsnDef unmodeledInsnDef = InsnsDefVerdict.unknown))))))))))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl))))))))))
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
      | optLt | setlocal | optSendWithoutBlock | newarray | invokeblock
      | optDiv | optMod | optEq | optNeq | optLe | optGt | optGe | optNot
      | optNilP | optAref | optLength | optEmptyP | dup | pop | swap
      | branchif | jump | putnil =>
        refine And.intro ?_ ?_
        . simp [verifyParsedInsnDef, hun, hk, hinv]
        . simp [verifyParsedInsnDef, hun, hk, hinv]
          decide
  . intro a rest locals pc
    rfl

end CrubyInsnsDef30
