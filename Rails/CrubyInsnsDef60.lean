import Std

namespace CrubyInsnsDef60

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
  -- Original 30 base opcodes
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
  -- New 30 authentic CRuby 3.4.13 base opcodes
  | nop
  | putself
  | putstring
  | duparray
  | duphash
  | newhash
  | newrange
  | concatstrings
  | toregexp
  | intern
  | optAnd
  | optOr
  | optSize
  | optSucc
  | optAset
  | optLtlt
  | optStrFreeze
  | optAryFreeze
  | optHashFreeze
  | optReverse
  | dupn
  | setn
  | topn
  | adjuststack
  | branchnil
  | getinstancevariable
  | setinstancevariable
  | getclassvariable
  | setclassvariable
  | checkkeyword
  -- Unmodeled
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
  else if name == "nop" then .nop
  else if name == "putself" then .putself
  else if name == "putstring" then .putstring
  else if name == "duparray" then .duparray
  else if name == "duphash" then .duphash
  else if name == "newhash" then .newhash
  else if name == "newrange" then .newrange
  else if name == "concatstrings" then .concatstrings
  else if name == "toregexp" then .toregexp
  else if name == "intern" then .intern
  else if name == "opt_and" then .optAnd
  else if name == "opt_or" then .optOr
  else if name == "opt_size" then .optSize
  else if name == "opt_succ" then .optSucc
  else if name == "opt_aset" then .optAset
  else if name == "opt_ltlt" then .optLtlt
  else if name == "opt_str_freeze" then .optStrFreeze
  else if name == "opt_ary_freeze" then .optAryFreeze
  else if name == "opt_hash_freeze" then .optHashFreeze
  else if name == "opt_reverse" then .optReverse
  else if name == "dupn" then .dupn
  else if name == "setn" then .setn
  else if name == "topn" then .topn
  else if name == "adjuststack" then .adjuststack
  else if name == "branchnil" then .branchnil
  else if name == "getinstancevariable" then .getinstancevariable
  else if name == "setinstancevariable" then .setinstancevariable
  else if name == "getclassvariable" then .getclassvariable
  else if name == "setclassvariable" then .setclassvariable
  else if name == "checkkeyword" then .checkkeyword
  else .generic

def hasEllipsis (xs : List String) : Bool :=
  xs.any (fun s => s == "...")

def isVariadicPops (d : InsnDef) : Bool :=
  hasEllipsis d.pops

def isVariadicPushes (d : InsnDef) : Bool :=
  hasEllipsis d.pushes

def effectivePops (d : InsnDef) (argCount : Nat) : Nat :=
  match classifyInsn d.name with
  | .optSendWithoutBlock => argCount + 1
  | .newarray => argCount
  | .invokeblock => argCount
  | .newhash => argCount
  | .concatstrings => argCount
  | .toregexp => argCount
  | .optReverse => argCount
  | .dupn => argCount
  | .setn => argCount + 1
  | .topn => argCount + 1
  | .adjuststack => argCount
  | _ => d.pops.length

def effectivePushes (d : InsnDef) (argCount : Nat) : Nat :=
  match classifyInsn d.name with
  | .optReverse => argCount
  | .dupn => 2 * argCount
  | .setn => argCount + 1
  | .topn => argCount + 2
  | .adjuststack => 0
  | _ => d.pushes.length

def stackDelta (d : InsnDef) (argCount : Nat := 0) : Int :=
  (effectivePushes d argCount : Int) - (effectivePops d argCount : Int)

def isFixedArity (d : InsnDef) (popsLen pushesLen : Nat) : Bool :=
  d.pops.length == popsLen && d.pushes.length == pushesLen &&
    !isVariadicPops d && !isVariadicPushes d

def isValidInsnDef (d : InsnDef) : Bool :=
  if hasUnmodeledCHelper d then false
  else
    match classifyInsn d.name with
    | .optPlus | .optMinus | .optMult | .optLt | .optDiv | .optMod
      | .optEq | .optNeq | .optLe | .optGt | .optGe | .optAref
      | .newrange | .optAnd | .optOr | .optLtlt =>
        isFixedArity d 2 1
    | .putobject | .getlocal | .putnil | .putself | .putstring
      | .duparray | .duphash | .optStrFreeze | .optAryFreeze | .optHashFreeze
      | .getinstancevariable | .getclassvariable | .checkkeyword =>
        isFixedArity d 0 1
    | .branchunless | .setlocal | .pop | .branchif
      | .branchnil | .setinstancevariable | .setclassvariable =>
        isFixedArity d 1 0
    | .leave | .optNot | .optNilP | .optLength | .optEmptyP
      | .intern | .optSize | .optSucc =>
        isFixedArity d 1 1
    | .dup => isFixedArity d 1 2
    | .swap => isFixedArity d 2 2
    | .jump | .nop => isFixedArity d 0 0
    | .optAset => isFixedArity d 3 1
    | .optSendWithoutBlock | .newarray | .invokeblock
      | .newhash | .concatstrings | .toregexp =>
        d.pops == ["..."] && d.pushes.length == 1 && !isVariadicPushes d
    | .optReverse | .dupn =>
        d.pops == ["..."] && d.pushes == ["..."]
    | .setn =>
        d.pops == ["...", "VALUE val"] && d.pushes == ["...", "VALUE val"]
    | .topn =>
        d.pops == ["..."] && d.pushes == ["...", "VALUE val"]
    | .adjuststack =>
        d.pops == ["..."] && d.pushes.length == 0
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
  | frozenStr (s : String)
  | nilVal
  | sym (s : String)
  | arr (elems : List InsnVal)
  | frozenArr (elems : List InsnVal)
  | hsh (pairs : List (Prod InsnVal InsnVal))
  | frozenHsh (pairs : List (Prod InsnVal InsnVal))
  | rng (lo : Int) (hi : Int) (excl : Bool)
  | re (pat : String)
  deriving Repr, Inhabited

mutual
  def valEq : InsnVal -> InsnVal -> Bool
    | .int a, .int b => a == b
    | .bool a, .bool b => a == b
    | .str a, .str b => a == b
    | .str a, .frozenStr b => a == b
    | .frozenStr a, .str b => a == b
    | .frozenStr a, .frozenStr b => a == b
    | .nilVal, .nilVal => true
    | .sym a, .sym b => a == b
    | .arr xs, .arr ys => valListEq xs ys
    | .arr xs, .frozenArr ys => valListEq xs ys
    | .frozenArr xs, .arr ys => valListEq xs ys
    | .frozenArr xs, .frozenArr ys => valListEq xs ys
    | .hsh xs, .hsh ys => valPairListEq xs ys
    | .hsh xs, .frozenHsh ys => valPairListEq xs ys
    | .frozenHsh xs, .hsh ys => valPairListEq xs ys
    | .frozenHsh xs, .frozenHsh ys => valPairListEq xs ys
    | .rng l1 h1 e1, .rng l2 h2 e2 => l1 == l2 && h1 == h2 && e1 == e2
    | .re a, .re b => a == b
    | _, _ => false

  def valListEq : List InsnVal -> List InsnVal -> Bool
    | [], [] => true
    | x :: xs, y :: ys => valEq x y && valListEq xs ys
    | _, _ => false

  def valPairListEq : List (Prod InsnVal InsnVal) -> List (Prod InsnVal InsnVal) -> Bool
    | [], [] => true
    | (k1, v1) :: xs, (k2, v2) :: ys => valEq k1 k2 && valEq v1 v2 && valPairListEq xs ys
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

-- Exact two's-complement bitwise AND / OR matching Ruby Integer#& and Integer#|
def intBitAnd : Int -> Int -> Int
  | .ofNat m, .ofNat n => .ofNat (m &&& n)
  | .ofNat m, .negSucc n => .ofNat (m - (m &&& n))
  | .negSucc m, .ofNat n => .ofNat (n - (n &&& m))
  | .negSucc m, .negSucc n => .negSucc (m ||| n)

def intBitOr : Int -> Int -> Int
  | .ofNat m, .ofNat n => .ofNat (m ||| n)
  | .ofNat m, .negSucc n => .negSucc (n - (n &&& m))
  | .negSucc m, .ofNat n => .negSucc (m - (m &&& n))
  | .negSucc m, .negSucc n => .negSucc (m &&& n)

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

def arrayAset (elems : List InsnVal) (idx : Int) (v : InsnVal) : Option (List InsnVal) :=
  if idx >= 0 then
    let i := idx.toNat
    if i < elems.length then
      some (elems.set i v)
    else
      let pad := List.replicate (i - elems.length) InsnVal.nilVal
      some (elems ++ pad ++ [v])
  else
    let pos : Int := (elems.length : Int) + idx
    if pos >= 0 then
      some (elems.set pos.toNat v)
    else
      none

def hashLookup (pairs : List (Prod InsnVal InsnVal)) (key : InsnVal) : InsnVal :=
  match pairs with
  | [] => .nilVal
  | (k, v) :: rest => if valEq k key then v else hashLookup rest key

def assocLookup (entries : List (Prod String InsnVal)) (key : String) : Option InsnVal :=
  match entries with
  | [] => none
  | (k, v) :: rest => if k == key then some v else assocLookup rest key

def assocSet (entries : List (Prod String InsnVal)) (key : String) (val : InsnVal) :
    List (Prod String InsnVal) :=
  match entries with
  | [] => [(key, val)]
  | (k, v) :: rest =>
      if k == key then (k, val) :: rest
      else (k, v) :: assocSet rest key val

def pairUp : List InsnVal -> List (Prod InsnVal InsnVal)
  | k :: v :: rest => (k, v) :: pairUp rest
  | _ => []

def joinStrings : List InsnVal -> Option String
  | [] => some ""
  | .str s :: rest => Option.map (fun tail => s ++ tail) (joinStrings rest)
  | .frozenStr s :: rest => Option.map (fun tail => s ++ tail) (joinStrings rest)
  | _ :: _ => none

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
  ivars : List (Prod String InsnVal) := []
  cvars : List (Prod String InsnVal) := []
  selfVal : InsnVal := InsnVal.sym "main"
  argVal : InsnVal := InsnVal.nilVal
  argStr : String := ""
  argArray : List InsnVal := []
  argHash : List (Prod InsnVal InsnVal) := []
  argSym : String := ""
  localIndex : Nat := 0
  branchTarget : Nat := 0
  argCount : Nat := 0
  rangeExclusive : Bool := false
  kwBits : Nat := 0
  kwIndex : Nat := 0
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
  | ok (stack : List InsnVal) (locals : List InsnVal)
      (ivars : List (Prod String InsnVal)) (cvars : List (Prod String InsnVal))
      (control : StepControl)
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
            .ok (.int (a + b) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .putobject =>
        .ok (st.argVal :: st.stack) st.locals st.ivars st.cvars (.next (st.pc + 1))
    | .getlocal =>
        match st.locals[st.localIndex]? with
        | some v => .ok (v :: st.stack) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | none => .fault "local_out_of_range"
    | .branchunless =>
        match st.stack with
        | v :: rest =>
            .ok rest st.locals st.ivars st.cvars
              (if isTruthy v then .next (st.pc + 1) else .jump st.branchTarget)
        | [] => .fault "stack_underflow"
    | .leave =>
        match st.stack with
        | v :: rest => .ok (v :: rest) st.locals st.ivars st.cvars .ret
        | [] => .fault "stack_underflow"
    | .optMinus =>
        match st.stack with
        | .int b :: .int a :: rest =>
            .ok (.int (a - b) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optMult =>
        match st.stack with
        | .int b :: .int a :: rest =>
            .ok (.int (a * b) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optLt =>
        match st.stack with
        | .int b :: .int a :: rest =>
            .ok (.bool (decide (a < b)) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .setlocal =>
        match st.stack with
        | v :: rest =>
            if st.localIndex < st.locals.length then
              .ok rest (st.locals.set st.localIndex v) st.ivars st.cvars (.next (st.pc + 1))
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
              .ok (st.callResult :: rest) st.locals st.ivars st.cvars (.call frame (st.pc + 1))
          | [] => .fault "stack_underflow"
    | .newarray =>
        if st.stack.length < st.argCount then
          .fault "stack_underflow"
        else
          let elems := (st.stack.take st.argCount).reverse
          let rest := st.stack.drop st.argCount
          .ok (.arr elems :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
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
          .ok (st.blockResult :: rest) st.locals st.ivars st.cvars (.blockInvoke frame (st.pc + 1))
    | .optDiv =>
        match st.stack with
        | .int b :: .int a :: rest =>
            if b == 0 then
              .fault "zero_division"
            else
              .ok (.int (Int.fdiv a b) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optMod =>
        match st.stack with
        | .int b :: .int a :: rest =>
            if b == 0 then
              .fault "zero_division"
            else
              .ok (.int (Int.fmod a b) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optEq =>
        match st.stack with
        | b :: a :: rest =>
            .ok (.bool (a == b) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ => .fault "stack_underflow"
    | .optNeq =>
        match st.stack with
        | b :: a :: rest =>
            .ok (.bool (!(a == b)) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ => .fault "stack_underflow"
    | .optLe =>
        match st.stack with
        | .int b :: .int a :: rest =>
            .ok (.bool (decide (a <= b)) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optGt =>
        match st.stack with
        | .int b :: .int a :: rest =>
            .ok (.bool (decide (a > b)) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optGe =>
        match st.stack with
        | .int b :: .int a :: rest =>
            .ok (.bool (decide (a >= b)) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optNot =>
        match st.stack with
        | v :: rest =>
            .ok (.bool (!isTruthy v) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | [] => .fault "stack_underflow"
    | .optNilP =>
        match st.stack with
        | v :: rest =>
            .ok (.bool (isNilVal v) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | [] => .fault "stack_underflow"
    | .optAref =>
        match st.stack with
        | .int idx :: .arr elems :: rest =>
            .ok (arrayAref elems idx :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | .int idx :: .frozenArr elems :: rest =>
            .ok (arrayAref elems idx :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | key :: .hsh pairs :: rest =>
            .ok (hashLookup pairs key :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | key :: .frozenHsh pairs :: rest =>
            .ok (hashLookup pairs key :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optLength =>
        match st.stack with
        | .arr elems :: rest | .frozenArr elems :: rest =>
            .ok (.int (elems.length : Int) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | .str s :: rest | .frozenStr s :: rest =>
            .ok (.int (s.length : Int) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | .hsh pairs :: rest | .frozenHsh pairs :: rest =>
            .ok (.int (pairs.length : Int) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optEmptyP =>
        match st.stack with
        | .arr elems :: rest | .frozenArr elems :: rest =>
            .ok (.bool elems.isEmpty :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | .str s :: rest | .frozenStr s :: rest =>
            .ok (.bool s.isEmpty :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | .hsh pairs :: rest | .frozenHsh pairs :: rest =>
            .ok (.bool pairs.isEmpty :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .dup =>
        match st.stack with
        | v :: rest =>
            .ok (v :: v :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | [] => .fault "stack_underflow"
    | .pop =>
        match st.stack with
        | _ :: rest =>
            .ok rest st.locals st.ivars st.cvars (.next (st.pc + 1))
        | [] => .fault "stack_underflow"
    | .swap =>
        match st.stack with
        | b :: a :: rest =>
            .ok (a :: b :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ => .fault "stack_underflow"
    | .branchif =>
        match st.stack with
        | v :: rest =>
            .ok rest st.locals st.ivars st.cvars
              (if isTruthy v then .jump st.branchTarget else .next (st.pc + 1))
        | [] => .fault "stack_underflow"
    | .jump =>
        .ok st.stack st.locals st.ivars st.cvars (.jump st.branchTarget)
    | .putnil =>
        .ok (.nilVal :: st.stack) st.locals st.ivars st.cvars (.next (st.pc + 1))
    -- New 30 authentic CRuby 3.4.13 opcodes
    | .nop =>
        .ok st.stack st.locals st.ivars st.cvars (.next (st.pc + 1))
    | .putself =>
        .ok (st.selfVal :: st.stack) st.locals st.ivars st.cvars (.next (st.pc + 1))
    | .putstring =>
        .ok (.str st.argStr :: st.stack) st.locals st.ivars st.cvars (.next (st.pc + 1))
    | .duparray =>
        .ok (.arr st.argArray :: st.stack) st.locals st.ivars st.cvars (.next (st.pc + 1))
    | .duphash =>
        .ok (.hsh st.argHash :: st.stack) st.locals st.ivars st.cvars (.next (st.pc + 1))
    | .newhash =>
        if st.argCount % 2 != 0 then
          .fault "odd_hash_arity"
        else if st.stack.length < st.argCount then
          .fault "stack_underflow"
        else
          let pairs := pairUp (st.stack.take st.argCount).reverse
          let rest := st.stack.drop st.argCount
          .ok (.hsh pairs :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
    | .newrange =>
        match st.stack with
        | .int hi :: .int lo :: rest =>
            .ok (.rng lo hi st.rangeExclusive :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .concatstrings =>
        if st.stack.length < st.argCount then
          .fault "stack_underflow"
        else
          match joinStrings (st.stack.take st.argCount).reverse with
          | some joined =>
              let rest := st.stack.drop st.argCount
              .ok (.str joined :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
          | none => .fault "type_error"
    | .toregexp =>
        if st.stack.length < st.argCount then
          .fault "stack_underflow"
        else
          match joinStrings (st.stack.take st.argCount).reverse with
          | some pat =>
              let rest := st.stack.drop st.argCount
              .ok (.re pat :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
          | none => .fault "type_error"
    | .intern =>
        match st.stack with
        | .str s :: rest | .frozenStr s :: rest =>
            .ok (.sym s :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optAnd =>
        match st.stack with
        | .int b :: .int a :: rest =>
            .ok (.int (intBitAnd a b) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optOr =>
        match st.stack with
        | .int b :: .int a :: rest =>
            .ok (.int (intBitOr a b) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optSize =>
        match st.stack with
        | .arr elems :: rest | .frozenArr elems :: rest =>
            .ok (.int (elems.length : Int) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | .str s :: rest | .frozenStr s :: rest =>
            .ok (.int (s.length : Int) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | .hsh pairs :: rest | .frozenHsh pairs :: rest =>
            .ok (.int (pairs.length : Int) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optSucc =>
        match st.stack with
        | .int a :: rest =>
            .ok (.int (a + 1) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
    | .optAset =>
        match st.stack with
        | setVal :: .int idx :: .arr elems :: rest =>
            match arrayAset elems idx setVal with
            | some _ =>
                .ok (setVal :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
            | none => .fault "index_out_of_range"
        | setVal :: _ :: .hsh _ :: rest =>
            .ok (setVal :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ :: _ :: .frozenArr _ :: _ => .fault "frozen_error"
        | _ :: _ :: .frozenHsh _ :: _ => .fault "frozen_error"
        | _ => .fault "type_error_or_underflow"
    | .optLtlt =>
        match st.stack with
        | obj :: .arr elems :: rest =>
            .ok (.arr (elems ++ [obj]) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | .str s2 :: .str s1 :: rest =>
            .ok (.str (s1 ++ s2) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | .frozenStr s2 :: .str s1 :: rest =>
            .ok (.str (s1 ++ s2) :: rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | _ :: .frozenArr _ :: _ => .fault "frozen_error"
        | _ :: .frozenStr _ :: _ => .fault "frozen_error"
        | _ => .fault "type_error_or_underflow"
    | .optStrFreeze =>
        .ok (.frozenStr st.argStr :: st.stack) st.locals st.ivars st.cvars (.next (st.pc + 1))
    | .optAryFreeze =>
        .ok (.frozenArr st.argArray :: st.stack) st.locals st.ivars st.cvars (.next (st.pc + 1))
    | .optHashFreeze =>
        .ok (.frozenHsh st.argHash :: st.stack) st.locals st.ivars st.cvars (.next (st.pc + 1))
    | .optReverse =>
        if st.stack.length < st.argCount then
          .fault "stack_underflow"
        else
          let revPrefix := (st.stack.take st.argCount).reverse
          let rest := st.stack.drop st.argCount
          .ok (revPrefix ++ rest) st.locals st.ivars st.cvars (.next (st.pc + 1))
    | .dupn =>
        if st.stack.length < st.argCount then
          .fault "stack_underflow"
        else
          let pref := st.stack.take st.argCount
          .ok (pref ++ st.stack) st.locals st.ivars st.cvars (.next (st.pc + 1))
    | .setn =>
        if st.stack.length < st.argCount + 1 then
          .fault "stack_underflow"
        else
          match st.stack with
          | v :: _ =>
              .ok (st.stack.set st.argCount v) st.locals st.ivars st.cvars (.next (st.pc + 1))
          | [] => .fault "stack_underflow"
    | .topn =>
        if st.stack.length < st.argCount + 1 then
          .fault "stack_underflow"
        else
          match st.stack[st.argCount]? with
          | some v =>
              .ok (v :: st.stack) st.locals st.ivars st.cvars (.next (st.pc + 1))
          | none => .fault "stack_underflow"
    | .adjuststack =>
        if st.stack.length < st.argCount then
          .fault "stack_underflow"
        else
          .ok (st.stack.drop st.argCount) st.locals st.ivars st.cvars (.next (st.pc + 1))
    | .branchnil =>
        match st.stack with
        | v :: rest =>
            .ok rest st.locals st.ivars st.cvars
              (if isNilVal v then .jump st.branchTarget else .next (st.pc + 1))
        | [] => .fault "stack_underflow"
    | .getinstancevariable =>
        let v := match assocLookup st.ivars st.argSym with
          | some found => found
          | none => .nilVal
        .ok (v :: st.stack) st.locals st.ivars st.cvars (.next (st.pc + 1))
    | .setinstancevariable =>
        match st.stack with
        | v :: rest =>
            .ok rest st.locals (assocSet st.ivars st.argSym v) st.cvars (.next (st.pc + 1))
        | [] => .fault "stack_underflow"
    | .getclassvariable =>
        match assocLookup st.cvars st.argSym with
        | some v =>
            .ok (v :: st.stack) st.locals st.ivars st.cvars (.next (st.pc + 1))
        | none => .fault "uninitialized_class_variable"
    | .setclassvariable =>
        match st.stack with
        | v :: rest =>
            .ok rest st.locals st.ivars (assocSet st.cvars st.argSym v) (.next (st.pc + 1))
        | [] => .fault "stack_underflow"
    | .checkkeyword =>
        let specified : Bool := ((st.kwBits >>> st.kwIndex) &&& 1) == 1
        .ok (.bool specified :: st.stack) st.locals st.ivars st.cvars (.next (st.pc + 1))
    | .generic => .unknown

-- Original 30 authentic CRuby 3.4.13 DEFINE_INSN definitions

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

-- New 30 authentic CRuby 3.4.13 DEFINE_INSN definitions

def nopTokens : List String :=
  ["DEFINE_INSN", "nop", "(", ")", "(", ")", "=>", "(", ")", "{", "}"]

def nopInsn : InsnDef := {
  name := "nop",
  operands := [],
  pops := [],
  pushes := [],
  body := InsnBodyAst.tokens []
}

def putselfTokens : List String :=
  ["DEFINE_INSN", "putself", "(", ")", "(", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "GET_SELF", "(", ")", ";", "}"]

def putselfInsn : InsnDef := {
  name := "putself",
  operands := [],
  pops := [],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens ["val", "=", "GET_SELF", "(", ")", ";"]
}

def putstringTokens : List String :=
  ["DEFINE_INSN", "putstring", "(", "VALUE", "str", ")", "(", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "rb_str_resurrect", "(", "str", ")", ";", "}"]

def putstringInsn : InsnDef := {
  name := "putstring",
  operands := ["VALUE str"],
  pops := [],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens ["val", "=", "rb_str_resurrect", "(", "str", ")", ";"]
}

def duparrayTokens : List String :=
  ["DEFINE_INSN", "duparray", "(", "VALUE", "ary", ")", "(", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "rb_ary_resurrect", "(", "ary", ")", ";", "}"]

def duparrayInsn : InsnDef := {
  name := "duparray",
  operands := ["VALUE ary"],
  pops := [],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens ["val", "=", "rb_ary_resurrect", "(", "ary", ")", ";"]
}

def duphashTokens : List String :=
  ["DEFINE_INSN", "duphash", "(", "VALUE", "hash", ")", "(", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "rb_hash_resurrect", "(", "hash", ")", ";", "}"]

def duphashInsn : InsnDef := {
  name := "duphash",
  operands := ["VALUE hash"],
  pops := [],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens ["val", "=", "rb_hash_resurrect", "(", "hash", ")", ";"]
}

def newhashTokens : List String :=
  ["DEFINE_INSN", "newhash", "(", "rb_num_t", "num", ")", "(", "...", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_newhash", "(", "num", ",",
   "STACK_ADDR_FROM_TOP", "(", "num", ")", ")", ";", "}"]

def newhashInsn : InsnDef := {
  name := "newhash",
  operands := ["rb_num_t num"],
  pops := ["..."],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_newhash", "(", "num", ",", "STACK_ADDR_FROM_TOP", "(", "num", ")", ")", ";"]
}

def newrangeTokens : List String :=
  ["DEFINE_INSN", "newrange", "(", "rb_num_t", "flag", ")", "(",
   "VALUE", "low", ",", "VALUE", "high", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "rb_range_new", "(",
   "low", ",", "high", ",", "flag", ")", ";", "}"]

def newrangeInsn : InsnDef := {
  name := "newrange",
  operands := ["rb_num_t flag"],
  pops := ["VALUE low", "VALUE high"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "rb_range_new", "(", "low", ",", "high", ",", "flag", ")", ";"]
}

def concatstringsTokens : List String :=
  ["DEFINE_INSN", "concatstrings", "(", "rb_num_t", "num", ")", "(", "...", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "rb_str_concat_literals", "(",
   "num", ",", "STACK_ADDR_FROM_TOP", "(", "num", ")", ")", ";", "}"]

def concatstringsInsn : InsnDef := {
  name := "concatstrings",
  operands := ["rb_num_t num"],
  pops := ["..."],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "rb_str_concat_literals", "(", "num", ",", "STACK_ADDR_FROM_TOP", "(", "num", ")", ")", ";"]
}

def toregexpTokens : List String :=
  ["DEFINE_INSN", "toregexp", "(", "rb_num_t", "opt", ",", "rb_num_t", "cnt", ")", "(", "...", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_toregexp", "(", "opt", ",", "cnt", ",",
   "STACK_ADDR_FROM_TOP", "(", "cnt", ")", ")", ";", "}"]

def toregexpInsn : InsnDef := {
  name := "toregexp",
  operands := ["rb_num_t opt", "rb_num_t cnt"],
  pops := ["..."],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_toregexp", "(", "opt", ",", "cnt", ",", "STACK_ADDR_FROM_TOP", "(", "cnt", ")", ")", ";"]
}

def internTokens : List String :=
  ["DEFINE_INSN", "intern", "(", ")", "(", "VALUE", "str", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "rb_str_intern", "(", "str", ")", ";", "}"]

def internInsn : InsnDef := {
  name := "intern",
  operands := [],
  pops := ["VALUE str"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens ["val", "=", "rb_str_intern", "(", "str", ")", ";"]
}

def optAndTokens : List String :=
  ["DEFINE_INSN", "opt_and", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ",", "VALUE", "obj", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_and", "(",
   "recv", ",", "obj", ")", ";", "}"]

def optAndInsn : InsnDef := {
  name := "opt_and",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv", "VALUE obj"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_and", "(", "recv", ",", "obj", ")", ";"]
}

def optOrTokens : List String :=
  ["DEFINE_INSN", "opt_or", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ",", "VALUE", "obj", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_or", "(",
   "recv", ",", "obj", ")", ";", "}"]

def optOrInsn : InsnDef := {
  name := "opt_or",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv", "VALUE obj"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_or", "(", "recv", ",", "obj", ")", ";"]
}

def optSizeTokens : List String :=
  ["DEFINE_INSN", "opt_size", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_size", "(",
   "recv", ",", "cd", ")", ";", "}"]

def optSizeInsn : InsnDef := {
  name := "opt_size",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_size", "(", "recv", ",", "cd", ")", ";"]
}

def optSuccTokens : List String :=
  ["DEFINE_INSN", "opt_succ", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_succ", "(",
   "recv", ",", "cd", ")", ";", "}"]

def optSuccInsn : InsnDef := {
  name := "opt_succ",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_succ", "(", "recv", ",", "cd", ")", ";"]
}

def optAsetTokens : List String :=
  ["DEFINE_INSN", "opt_aset", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ",", "VALUE", "obj", ",", "VALUE", "set", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_aset", "(",
   "recv", ",", "obj", ",", "set", ")", ";", "}"]

def optAsetInsn : InsnDef := {
  name := "opt_aset",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv", "VALUE obj", "VALUE set"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_aset", "(", "recv", ",", "obj", ",", "set", ")", ";"]
}

def optLtltTokens : List String :=
  ["DEFINE_INSN", "opt_ltlt", "(", "CALL_DATA", "cd", ")", "(",
   "VALUE", "recv", ",", "VALUE", "obj", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_ltlt", "(",
   "recv", ",", "obj", ")", ";", "}"]

def optLtltInsn : InsnDef := {
  name := "opt_ltlt",
  operands := ["CALL_DATA cd"],
  pops := ["VALUE recv", "VALUE obj"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_ltlt", "(", "recv", ",", "obj", ")", ";"]
}

def optStrFreezeTokens : List String :=
  ["DEFINE_INSN", "opt_str_freeze", "(", "VALUE", "str", ",", "CALL_DATA", "cd", ")", "(", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_str_freeze", "(", "str", ",", "cd", ")", ";", "}"]

def optStrFreezeInsn : InsnDef := {
  name := "opt_str_freeze",
  operands := ["VALUE str", "CALL_DATA cd"],
  pops := [],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_str_freeze", "(", "str", ",", "cd", ")", ";"]
}

def optAryFreezeTokens : List String :=
  ["DEFINE_INSN", "opt_ary_freeze", "(", "VALUE", "ary", ",", "CALL_DATA", "cd", ")", "(", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_ary_freeze", "(", "ary", ",", "cd", ")", ";", "}"]

def optAryFreezeInsn : InsnDef := {
  name := "opt_ary_freeze",
  operands := ["VALUE ary", "CALL_DATA cd"],
  pops := [],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_ary_freeze", "(", "ary", ",", "cd", ")", ";"]
}

def optHashFreezeTokens : List String :=
  ["DEFINE_INSN", "opt_hash_freeze", "(", "VALUE", "hash", ",", "CALL_DATA", "cd", ")", "(", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_opt_hash_freeze", "(", "hash", ",", "cd", ")", ";", "}"]

def optHashFreezeInsn : InsnDef := {
  name := "opt_hash_freeze",
  operands := ["VALUE hash", "CALL_DATA cd"],
  pops := [],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_opt_hash_freeze", "(", "hash", ",", "cd", ")", ";"]
}

def optReverseTokens : List String :=
  ["DEFINE_INSN", "opt_reverse", "(", "rb_num_t", "n", ")", "(", "...", ")", "=>", "(", "...", ")", "{",
   "vm_opt_reverse", "(", "n", ",", "STACK_ADDR_FROM_TOP", "(", "n", ")", ")", ";", "}"]

def optReverseInsn : InsnDef := {
  name := "opt_reverse",
  operands := ["rb_num_t n"],
  pops := ["..."],
  pushes := ["..."],
  body := InsnBodyAst.tokens
    ["vm_opt_reverse", "(", "n", ",", "STACK_ADDR_FROM_TOP", "(", "n", ")", ")", ";"]
}

def dupnTokens : List String :=
  ["DEFINE_INSN", "dupn", "(", "rb_num_t", "n", ")", "(", "...", ")", "=>", "(", "...", ")", "{",
   "vm_dupn", "(", "n", ",", "STACK_ADDR_FROM_TOP", "(", "n", ")", ")", ";", "}"]

def dupnInsn : InsnDef := {
  name := "dupn",
  operands := ["rb_num_t n"],
  pops := ["..."],
  pushes := ["..."],
  body := InsnBodyAst.tokens
    ["vm_dupn", "(", "n", ",", "STACK_ADDR_FROM_TOP", "(", "n", ")", ")", ";"]
}

def setnTokens : List String :=
  ["DEFINE_INSN", "setn", "(", "rb_num_t", "n", ")", "(", "...", ",", "VALUE", "val", ")", "=>", "(",
   "...", ",", "VALUE", "val", ")", "{", "TOPN", "(", "n", ")", "=", "val", ";", "}"]

def setnInsn : InsnDef := {
  name := "setn",
  operands := ["rb_num_t n"],
  pops := ["...", "VALUE val"],
  pushes := ["...", "VALUE val"],
  body := InsnBodyAst.tokens ["TOPN", "(", "n", ")", "=", "val", ";"]
}

def topnTokens : List String :=
  ["DEFINE_INSN", "topn", "(", "rb_num_t", "n", ")", "(", "...", ")", "=>", "(",
   "...", ",", "VALUE", "val", ")", "{", "val", "=", "TOPN", "(", "n", ")", ";", "}"]

def topnInsn : InsnDef := {
  name := "topn",
  operands := ["rb_num_t n"],
  pops := ["..."],
  pushes := ["...", "VALUE val"],
  body := InsnBodyAst.tokens ["val", "=", "TOPN", "(", "n", ")", ";"]
}

def adjuststackTokens : List String :=
  ["DEFINE_INSN", "adjuststack", "(", "rb_num_t", "n", ")", "(", "...", ")", "=>", "(", ")", "{",
   "DEC_SP", "(", "n", ")", ";", "}"]

def adjuststackInsn : InsnDef := {
  name := "adjuststack",
  operands := ["rb_num_t n"],
  pops := ["..."],
  pushes := [],
  body := InsnBodyAst.tokens ["DEC_SP", "(", "n", ")", ";"]
}

def branchnilTokens : List String :=
  ["DEFINE_INSN", "branchnil", "(", "OFFSET", "dst", ")", "(", "VALUE", "val", ")", "=>", "(", ")", "{",
   "if", "(", "NIL_P", "(", "val", ")", ")", "{", "JUMP", "(", "dst", ")", ";", "}", "}"]

def branchnilInsn : InsnDef := {
  name := "branchnil",
  operands := ["OFFSET dst"],
  pops := ["VALUE val"],
  pushes := [],
  body := InsnBodyAst.tokens
    ["if", "(", "NIL_P", "(", "val", ")", ")", "{", "JUMP", "(", "dst", ")", ";", "}"]
}

def getinstancevariableTokens : List String :=
  ["DEFINE_INSN", "getinstancevariable", "(", "ID", "id", ",", "IVC", "ic", ")", "(", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_getivar", "(", "GET_SELF", "(", ")", ",", "id", ",", "ic", ")", ";", "}"]

def getinstancevariableInsn : InsnDef := {
  name := "getinstancevariable",
  operands := ["ID id", "IVC ic"],
  pops := [],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_getivar", "(", "GET_SELF", "(", ")", ",", "id", ",", "ic", ")", ";"]
}

def setinstancevariableTokens : List String :=
  ["DEFINE_INSN", "setinstancevariable", "(", "ID", "id", ",", "IVC", "ic", ")", "(",
   "VALUE", "val", ")", "=>", "(", ")", "{",
   "vm_setivar", "(", "GET_SELF", "(", ")", ",", "id", ",", "val", ",", "ic", ")", ";", "}"]

def setinstancevariableInsn : InsnDef := {
  name := "setinstancevariable",
  operands := ["ID id", "IVC ic"],
  pops := ["VALUE val"],
  pushes := [],
  body := InsnBodyAst.tokens
    ["vm_setivar", "(", "GET_SELF", "(", ")", ",", "id", ",", "val", ",", "ic", ")", ";"]
}

def getclassvariableTokens : List String :=
  ["DEFINE_INSN", "getclassvariable", "(", "ID", "id", ",", "ICVARC", "ic", ")", "(", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_get_cvar_base", "(", "id", ",", "ic", ")", ";", "}"]

def getclassvariableInsn : InsnDef := {
  name := "getclassvariable",
  operands := ["ID id", "ICVARC ic"],
  pops := [],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_get_cvar_base", "(", "id", ",", "ic", ")", ";"]
}

def setclassvariableTokens : List String :=
  ["DEFINE_INSN", "setclassvariable", "(", "ID", "id", ",", "ICVARC", "ic", ")", "(",
   "VALUE", "val", ")", "=>", "(", ")", "{",
   "vm_set_cvar_base", "(", "id", ",", "val", ",", "ic", ")", ";", "}"]

def setclassvariableInsn : InsnDef := {
  name := "setclassvariable",
  operands := ["ID id", "ICVARC ic"],
  pops := ["VALUE val"],
  pushes := [],
  body := InsnBodyAst.tokens
    ["vm_set_cvar_base", "(", "id", ",", "val", ",", "ic", ")", ";"]
}

def checkkeywordTokens : List String :=
  ["DEFINE_INSN", "checkkeyword", "(", "lindex_t", "kw_bits_index", ",", "lindex_t", "keyword_index", ")",
   "(", ")", "=>", "(", "VALUE", "ret", ")", "{",
   "ret", "=", "vm_check_keyword", "(", "kw_bits_index", ",", "keyword_index", ")", ";", "}"]

def checkkeywordInsn : InsnDef := {
  name := "checkkeyword",
  operands := ["lindex_t kw_bits_index", "lindex_t keyword_index"],
  pops := [],
  pushes := ["VALUE ret"],
  body := InsnBodyAst.tokens
    ["ret", "=", "vm_check_keyword", "(", "kw_bits_index", ",", "keyword_index", ")", ";"]
}

-- Counterexamples and unmodeled fail-closed witnesses

def badVariadicNewhashTokens : List String :=
  ["DEFINE_INSN", "newhash", "(", "rb_num_t", "num", ")", "(", "VALUE", "k", ")", "=>", "(",
   "VALUE", "val", ")", "{", "val", "=", "vm_newhash", "(", "num", ",", "k", ")", ";", "}"]

def badVariadicNewhashInsn : InsnDef := {
  name := "newhash",
  operands := ["rb_num_t num"],
  pops := ["VALUE k"],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens
    ["val", "=", "vm_newhash", "(", "num", ",", "k", ")", ";"]
}

def badVariadicAdjuststackTokens : List String :=
  ["DEFINE_INSN", "adjuststack", "(", "rb_num_t", "n", ")", "(", "...", ")", "=>", "(",
   "VALUE", "val", ")", "{", "DEC_SP", "(", "n", ")", ";", "}"]

def badVariadicAdjuststackInsn : InsnDef := {
  name := "adjuststack",
  operands := ["rb_num_t n"],
  pops := ["..."],
  pushes := ["VALUE val"],
  body := InsnBodyAst.tokens ["DEC_SP", "(", "n", ")", ";"]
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

-- Helper lemma for assocLookup after assocSet

theorem assocLookup_assocSet_same (entries : List (Prod String InsnVal)) (key : String) (val : InsnVal) :
    assocLookup (assocSet entries key val) key = some val := by
  induction entries with
  | nil => simp [assocSet, assocLookup]
  | cons hd tl ih =>
      cases hd with
      | mk k v =>
      by_cases hk : k = key
      . subst hk
        simp [assocSet, assocLookup]
      . have hbeq : (k == key) = false := beq_false_of_ne hk
        simp [assocSet, assocLookup, hbeq, ih]

-- Theorem 1: universal exact stack-delta theorem across all 60 parsed instructions

theorem sixty_define_insns_stack_delta_exact
    (d : InsnDef) (st : InsnVmState) (newStack : List InsnVal)
    (newLocals : List InsnVal)
    (newIvars : List (Prod String InsnVal))
    (newCvars : List (Prod String InsnVal))
    (ctrl : StepControl)
    (hvalid : isValidInsnDef d = true)
    (hlen : st.stack.length >= effectivePops d st.argCount)
    (hrun : lowerParsedInsn d st = StepResult.ok newStack newLocals newIvars newCvars ctrl) :
    (newStack.length : Int) = (st.stack.length : Int) + stackDelta d st.argCount := by
  have hun : hasUnmodeledCHelper d = false := by
    cases h : hasUnmodeledCHelper d with
    | false => rfl
    | true =>
        have hfalse : isValidInsnDef d = false := by simp [isValidInsnDef, h]
        rw [hfalse] at hvalid
        cases hvalid
  cases hk : classifyInsn d.name with
  | optPlus | optMinus | optMult | optLt | optLe | optGt | optGe
    | newrange | optAnd | optOr =>
      have hcond : isFixedArity d 2 1 = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp [isFixedArity] at hcond
      have hpops : d.pops.length = 2 := hcond.1.1.1
      have hpushes : d.pushes.length = 1 := hcond.1.1.2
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
                      have hns := hrun.1; subst hns
                      simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
                      omega
                  | bool _ | str _ | frozenStr _ | nilVal | sym _ | arr _ | frozenArr _
                    | hsh _ | frozenHsh _ | rng _ _ _ | re _ => simp [hstack, hvs] at hrun
          | bool _ | str _ | frozenStr _ | nilVal | sym _ | arr _ | frozenArr _
            | hsh _ | frozenHsh _ | rng _ _ _ | re _ => simp [hstack] at hrun
  | optDiv | optMod =>
      have hcond : isFixedArity d 2 1 = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp [isFixedArity] at hcond
      have hpops : d.pops.length = 2 := hcond.1.1.1
      have hpushes : d.pushes.length = 1 := hcond.1.1.2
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
                        simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
                        omega
                  | bool _ | str _ | frozenStr _ | nilVal | sym _ | arr _ | frozenArr _
                    | hsh _ | frozenHsh _ | rng _ _ _ | re _ => simp [hstack, hvs] at hrun
          | bool _ | str _ | frozenStr _ | nilVal | sym _ | arr _ | frozenArr _
            | hsh _ | frozenHsh _ | rng _ _ _ | re _ => simp [hstack] at hrun
  | optEq | optNeq =>
      have hcond : isFixedArity d 2 1 = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp [isFixedArity] at hcond
      have hpops : d.pops.length = 2 := hcond.1.1.1
      have hpushes : d.pushes.length = 1 := hcond.1.1.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons v vs =>
          cases hvs : vs with
          | nil => simp [hstack, hvs] at hrun
          | cons v2 vs2 =>
              simp [hstack, hvs] at hrun
              have hns := hrun.1; subst hns
              simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
              omega
  | putobject | putnil | putself | putstring | duparray | duphash
    | optStrFreeze | optAryFreeze | optHashFreeze | getinstancevariable | checkkeyword =>
      have hcond : isFixedArity d 0 1 = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp [isFixedArity] at hcond
      have hpops : d.pops.length = 0 := by simp [hcond.1.1.1]
      have hpushes : d.pushes.length = 1 := hcond.1.1.2
      simp [lowerParsedInsn, hun, hk] at hrun
      have hns := hrun.1; subst hns
      simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
  | getlocal =>
      have hcond : isFixedArity d 0 1 = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp [isFixedArity] at hcond
      have hpops : d.pops.length = 0 := by simp [hcond.1.1.1]
      have hpushes : d.pushes.length = 1 := hcond.1.1.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hloc : st.locals[st.localIndex]? with
      | none => simp [hloc] at hrun
      | some v =>
          simp [hloc] at hrun
          have hns := hrun.1; subst hns
          simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
  | getclassvariable =>
      have hcond : isFixedArity d 0 1 = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp [isFixedArity] at hcond
      have hpops : d.pops.length = 0 := by simp [hcond.1.1.1]
      have hpushes : d.pushes.length = 1 := hcond.1.1.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hcv : assocLookup st.cvars st.argSym with
      | none => simp [hcv] at hrun
      | some v =>
          simp [hcv] at hrun
          have hns := hrun.1; subst hns
          simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
  | branchunless | branchif =>
      have hcond : isFixedArity d 1 0 = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp [isFixedArity] at hcond
      have hpops : d.pops.length = 1 := hcond.1.1.1
      have hpushes : d.pushes.length = 0 := by simp [hcond.1.1.2]
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons v rest =>
          simp [hstack] at hrun
          cases htruth : isTruthy v with
          | true =>
              simp [htruth] at hrun
              have hns := hrun.1; subst hns
              simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
              omega
          | false =>
              simp [htruth] at hrun
              have hns := hrun.1; subst hns
              simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
              omega
  | branchnil =>
      have hcond : isFixedArity d 1 0 = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp [isFixedArity] at hcond
      have hpops : d.pops.length = 1 := hcond.1.1.1
      have hpushes : d.pushes.length = 0 := by simp [hcond.1.1.2]
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons v rest =>
          simp [hstack] at hrun
          cases hnil : isNilVal v with
          | true =>
              simp [hnil] at hrun
              have hns := hrun.1; subst hns
              simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
              omega
          | false =>
              simp [hnil] at hrun
              have hns := hrun.1; subst hns
              simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
              omega
  | jump | nop =>
      have hcond : isFixedArity d 0 0 = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp [isFixedArity] at hcond
      have hpops : d.pops.length = 0 := by simp [hcond.1.1.1]
      have hpushes : d.pushes.length = 0 := by simp [hcond.1.1.2]
      simp [lowerParsedInsn, hun, hk] at hrun
      have hns := hrun.1; subst hns
      simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
  | leave | optNot | optNilP =>
      have hcond : isFixedArity d 1 1 = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp [isFixedArity] at hcond
      have hpops : d.pops.length = 1 := hcond.1.1.1
      have hpushes : d.pushes.length = 1 := hcond.1.1.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons v rest =>
          simp [hstack] at hrun
          have hns := hrun.1; subst hns
          simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
  | intern =>
      have hcond : isFixedArity d 1 1 = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp [isFixedArity] at hcond
      have hpops : d.pops.length = 1 := hcond.1.1.1
      have hpushes : d.pushes.length = 1 := hcond.1.1.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons v rest =>
          cases v <;> simp [hstack] at hrun
          all_goals
            have hns := hrun.1; subst hns
            simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
  | optSucc =>
      have hcond : isFixedArity d 1 1 = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp [isFixedArity] at hcond
      have hpops : d.pops.length = 1 := hcond.1.1.1
      have hpushes : d.pushes.length = 1 := hcond.1.1.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons v rest =>
          cases v <;> simp [hstack] at hrun
          have hns := hrun.1; subst hns
          simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
  | optAref =>
      have hcond : isFixedArity d 2 1 = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp [isFixedArity] at hcond
      have hpops : d.pops.length = 2 := hcond.1.1.1
      have hpushes : d.pushes.length = 1 := hcond.1.1.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons v vs =>
          cases hvs : vs with
          | nil => simp [hstack, hvs] at hrun
          | cons v2 vs2 =>
              cases v2 with
              | arr elems | frozenArr elems =>
                  cases v <;> simp [hstack, hvs] at hrun
                  have hns := hrun.1; subst hns
                  simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
                  omega
              | hsh pairs | frozenHsh pairs =>
                  simp [hstack, hvs] at hrun
                  have hns := hrun.1; subst hns
                  simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
                  omega
              | int _ | bool _ | str _ | frozenStr _ | nilVal | sym _ | rng _ _ _ | re _ =>
                  cases v <;> simp [hstack, hvs] at hrun
  | optLength | optEmptyP | optSize =>
      have hcond : isFixedArity d 1 1 = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp [isFixedArity] at hcond
      have hpops : d.pops.length = 1 := hcond.1.1.1
      have hpushes : d.pushes.length = 1 := hcond.1.1.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons v rest =>
          cases v <;> simp [hstack] at hrun
          all_goals
            have hns := hrun.1; subst hns
            simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
  | optAset =>
      have hcond : isFixedArity d 3 1 = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp [isFixedArity] at hcond
      have hpops : d.pops.length = 3 := hcond.1.1.1
      have hpushes : d.pushes.length = 1 := hcond.1.1.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons setVal s1 =>
          cases hs1 : s1 with
          | nil => simp [hstack, hs1] at hrun
          | cons idxVal s2 =>
              cases hs2 : s2 with
              | nil => simp [hstack, hs1, hs2] at hrun
              | cons recv rest =>
                  cases recv with
                  | arr elems =>
                      cases idxVal <;> simp [hstack, hs1, hs2] at hrun
                      split at hrun
                      . cases hrun
                        simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
                        omega
                      . cases hrun
                  | hsh pairs =>
                      simp [hstack, hs1, hs2] at hrun
                      have hns := hrun.1; subst hns
                      simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
                      omega
                  | int _ | bool _ | str _ | frozenStr _ | nilVal | sym _
                    | frozenArr _ | frozenHsh _ | rng _ _ _ | re _ =>
                      cases idxVal <;> simp [hstack, hs1, hs2] at hrun
  | optLtlt =>
      have hcond : isFixedArity d 2 1 = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp [isFixedArity] at hcond
      have hpops : d.pops.length = 2 := hcond.1.1.1
      have hpushes : d.pushes.length = 1 := hcond.1.1.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons obj vs =>
          cases hvs : vs with
          | nil => simp [hstack, hvs] at hrun
          | cons recv rest =>
              cases recv with
              | arr elems =>
                  simp [hstack, hvs] at hrun
                  have hns := hrun.1; subst hns
                  simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
                  omega
              | str s1 =>
                  cases obj <;> simp [hstack, hvs] at hrun
                  all_goals
                    have hns := hrun.1; subst hns
                    simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
                    omega
              | int _ | bool _ | frozenStr _ | nilVal | sym _ | frozenArr _
                | hsh _ | frozenHsh _ | rng _ _ _ | re _ =>
                  cases obj <;> simp [hstack, hvs] at hrun
  | dup =>
      have hcond : isFixedArity d 1 2 = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp [isFixedArity] at hcond
      have hpops : d.pops.length = 1 := hcond.1.1.1
      have hpushes : d.pushes.length = 2 := hcond.1.1.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons v rest =>
          simp [hstack] at hrun
          have hns := hrun.1; subst hns
          simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
  | pop | setinstancevariable | setclassvariable =>
      have hcond : isFixedArity d 1 0 = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp [isFixedArity] at hcond
      have hpops : d.pops.length = 1 := hcond.1.1.1
      have hpushes : d.pushes.length = 0 := by simp [hcond.1.1.2]
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons v rest =>
          simp [hstack] at hrun
          have hns := hrun.1; subst hns
          simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
          omega
  | swap =>
      have hcond : isFixedArity d 2 2 = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp [isFixedArity] at hcond
      have hpops : d.pops.length = 2 := hcond.1.1.1
      have hpushes : d.pushes.length = 2 := hcond.1.1.2
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons b vs =>
          cases hvs : vs with
          | nil => simp [hstack, hvs] at hrun
          | cons a rest =>
              simp [hstack, hvs] at hrun
              have hns := hrun.1; subst hns
              simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
  | setlocal =>
      have hcond : isFixedArity d 1 0 = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp [isFixedArity] at hcond
      have hpops : d.pops.length = 1 := hcond.1.1.1
      have hpushes : d.pushes.length = 0 := by simp [hcond.1.1.2]
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons v rest =>
          simp [hstack] at hrun
          split at hrun
          . cases hrun
            simp [stackDelta, effectivePops, effectivePushes, hk, hpops, hpushes]
            omega
          . cases hrun
  | optSendWithoutBlock =>
      have hcond : (d.pops == ["..."] && d.pushes.length == 1 && !isVariadicPushes d) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp at hcond
      have hpushes : d.pushes.length = 1 := hcond.1.2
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
          have hns := hrun.1; subst hns
          have hdl : (st.stack.drop st.argCount).length = st.stack.length - st.argCount :=
            List.length_drop
          rw [hdrop] at hdl
          simp at hdl
          simp [stackDelta, effectivePops, effectivePushes, hk, hpushes]
          omega
  | newarray =>
      have hcond : (d.pops == ["..."] && d.pushes.length == 1 && !isVariadicPushes d) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp at hcond
      have hpushes : d.pushes.length = 1 := hcond.1.2
      have hlen' : st.stack.length >= st.argCount := by
        simpa [effectivePops, hk] using hlen
      have hnot : Not (st.stack.length < st.argCount) := by omega
      simp [lowerParsedInsn, hun, hk, hnot] at hrun
      have hns := hrun.1; subst hns
      simp [stackDelta, effectivePops, effectivePushes, hk, hpushes]
      omega
  | invokeblock =>
      have hcond : (d.pops == ["..."] && d.pushes.length == 1 && !isVariadicPushes d) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp at hcond
      have hpushes : d.pushes.length = 1 := hcond.1.2
      have hlen' : st.stack.length >= st.argCount := by
        simpa [effectivePops, hk] using hlen
      have hnot : Not (st.stack.length < st.argCount) := by omega
      simp [lowerParsedInsn, hun, hk] at hrun
      cases hblk : st.hasBlock with
      | false => simp [hblk] at hrun
      | true =>
          simp [hblk, hnot] at hrun
          have hns := hrun.1; subst hns
          simp [stackDelta, effectivePops, effectivePushes, hk, hpushes]
          omega
  | newhash =>
      have hcond : (d.pops == ["..."] && d.pushes.length == 1 && !isVariadicPushes d) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp at hcond
      have hpushes : d.pushes.length = 1 := hcond.1.2
      have hlen' : st.stack.length >= st.argCount := by
        simpa [effectivePops, hk] using hlen
      have hnot : Not (st.stack.length < st.argCount) := by omega
      simp [lowerParsedInsn, hun, hk, hnot] at hrun
      split at hrun
      . cases hrun
      . cases hrun
        simp [stackDelta, effectivePops, effectivePushes, hk, hpushes]
        omega
  | concatstrings | toregexp =>
      have hcond : (d.pops == ["..."] && d.pushes.length == 1 && !isVariadicPushes d) = true := by
        simpa [isValidInsnDef, hun, hk] using hvalid
      simp at hcond
      have hpushes : d.pushes.length = 1 := hcond.1.2
      have hlen' : st.stack.length >= st.argCount := by
        simpa [effectivePops, hk] using hlen
      have hnot : Not (st.stack.length < st.argCount) := by omega
      simp [lowerParsedInsn, hun, hk, hnot] at hrun
      cases hjoin : joinStrings (st.stack.take st.argCount).reverse with
      | none => simp [hjoin] at hrun
      | some s =>
          simp [hjoin] at hrun
          have hns := hrun.1; subst hns
          simp [stackDelta, effectivePops, effectivePushes, hk, hpushes]
          omega
  | optReverse =>
      have hlen' : st.stack.length >= st.argCount := by
        simpa [effectivePops, hk] using hlen
      have hnot : Not (st.stack.length < st.argCount) := by omega
      simp [lowerParsedInsn, hun, hk, hnot] at hrun
      have hns := hrun.1; subst hns
      simp [stackDelta, effectivePops, effectivePushes, hk]
      omega
  | dupn =>
      have hlen' : st.stack.length >= st.argCount := by
        simpa [effectivePops, hk] using hlen
      have hnot : Not (st.stack.length < st.argCount) := by omega
      simp [lowerParsedInsn, hun, hk, hnot] at hrun
      have hns := hrun.1; subst hns
      simp [stackDelta, effectivePops, effectivePushes, hk]
      omega
  | setn =>
      have hlen' : st.stack.length >= st.argCount + 1 := by
        simpa [effectivePops, hk] using hlen
      have hnot : Not (st.stack.length < st.argCount + 1) := by omega
      simp [lowerParsedInsn, hun, hk, hnot] at hrun
      cases hstack : st.stack with
      | nil => simp [hstack] at hrun
      | cons v rest =>
          simp [hstack] at hrun
          have hns := hrun.1; subst hns
          simp [stackDelta, effectivePops, effectivePushes, hk]
  | topn =>
      have hlen' : st.stack.length >= st.argCount + 1 := by
        simpa [effectivePops, hk] using hlen
      have hnot : Not (st.stack.length < st.argCount + 1) := by omega
      simp [lowerParsedInsn, hun, hk, hnot] at hrun
      cases hget : st.stack[st.argCount]? with
      | none => simp [hget] at hrun
      | some v =>
          simp [hget] at hrun
          have hns := hrun.1; subst hns
          simp [stackDelta, effectivePops, effectivePushes, hk]
          omega
  | adjuststack =>
      have hlen' : st.stack.length >= st.argCount := by
        simpa [effectivePops, hk] using hlen
      have hnot : Not (st.stack.length < st.argCount) := by omega
      simp [lowerParsedInsn, hun, hk, hnot] at hrun
      have hns := hrun.1; subst hns
      simp [stackDelta, effectivePops, effectivePushes, hk]
      omega
  | generic =>
      have hfalse : isValidInsnDef d = false := by simp [isValidInsnDef, hun, hk]
      rw [hfalse] at hvalid
      cases hvalid

-- Theorem 2: opt_and, opt_or, opt_succ, opt_size semantics

theorem parsed_bitwise_and_succ_sound :
    And (parseDefineInsn optAndTokens = .ok optAndInsn)
    (And (parseDefineInsn optOrTokens = .ok optOrInsn)
    (And (parseDefineInsn optSuccTokens = .ok optSuccInsn)
    (And (parseDefineInsn optSizeTokens = .ok optSizeInsn)
    (And (stackDelta optAndInsn 0 = -1)
    (And (stackDelta optOrInsn 0 = -1)
    (And (stackDelta optSuccInsn 0 = 0)
    (And (stackDelta optSizeInsn 0 = 0)
    (And (forall (a b : Int) (rest locals : List InsnVal)
            (iv cv : List (Prod String InsnVal)) (pc : Nat),
      And (lowerParsedInsn optAndInsn
            { pc := pc, stack := InsnVal.int b :: InsnVal.int a :: rest,
              locals := locals, ivars := iv, cvars := cv } =
            StepResult.ok (InsnVal.int (intBitAnd a b) :: rest) locals iv cv (StepControl.next (pc + 1)))
          (lowerParsedInsn optOrInsn
            { pc := pc, stack := InsnVal.int b :: InsnVal.int a :: rest,
              locals := locals, ivars := iv, cvars := cv } =
            StepResult.ok (InsnVal.int (intBitOr a b) :: rest) locals iv cv (StepControl.next (pc + 1))))
    (And (forall (a : Int) (rest locals : List InsnVal)
            (iv cv : List (Prod String InsnVal)) (pc : Nat),
      lowerParsedInsn optSuccInsn
        { pc := pc, stack := InsnVal.int a :: rest,
          locals := locals, ivars := iv, cvars := cv } =
        StepResult.ok (InsnVal.int (a + 1) :: rest) locals iv cv (StepControl.next (pc + 1)))
         (forall (elems rest locals : List InsnVal) (s : String)
            (pairs : List (Prod InsnVal InsnVal))
            (iv cv : List (Prod String InsnVal)) (pc : Nat),
      And (lowerParsedInsn optSizeInsn
            { pc := pc, stack := InsnVal.arr elems :: rest,
              locals := locals, ivars := iv, cvars := cv } =
            StepResult.ok (InsnVal.int (elems.length : Int) :: rest) locals iv cv (StepControl.next (pc + 1)))
      (And (lowerParsedInsn optSizeInsn
            { pc := pc, stack := InsnVal.str s :: rest,
              locals := locals, ivars := iv, cvars := cv } =
            StepResult.ok (InsnVal.int (s.length : Int) :: rest) locals iv cv (StepControl.next (pc + 1)))
           (lowerParsedInsn optSizeInsn
            { pc := pc, stack := InsnVal.hsh pairs :: rest,
              locals := locals, ivars := iv, cvars := cv } =
            StepResult.ok (InsnVal.int (pairs.length : Int) :: rest) locals iv cv (StepControl.next (pc + 1)))))))))))))) := by
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro ?_ (And.intro ?_ ?_)))))))))
  . intro a b rest locals iv cv pc
    exact And.intro rfl rfl
  . intro a rest locals iv cv pc
    rfl
  . intro elems rest locals s pairs iv cv pc
    exact And.intro rfl (And.intro rfl rfl)

-- Theorem 3: putstring, concatstrings, newhash, newrange, intern, opt_str_freeze, opt_ary_freeze, opt_hash_freeze semantics

theorem parsed_string_hash_range_ops_sound :
    And (parseDefineInsn putstringTokens = .ok putstringInsn)
    (And (parseDefineInsn concatstringsTokens = .ok concatstringsInsn)
    (And (parseDefineInsn newhashTokens = .ok newhashInsn)
    (And (parseDefineInsn newrangeTokens = .ok newrangeInsn)
    (And (parseDefineInsn internTokens = .ok internInsn)
    (And (parseDefineInsn optStrFreezeTokens = .ok optStrFreezeInsn)
    (And (parseDefineInsn optAryFreezeTokens = .ok optAryFreezeInsn)
    (And (parseDefineInsn optHashFreezeTokens = .ok optHashFreezeInsn)
    (And (forall (s : String) (stack locals : List InsnVal)
            (iv cv : List (Prod String InsnVal)) (pc : Nat),
      And (lowerParsedInsn putstringInsn
            { pc := pc, stack := stack, locals := locals, ivars := iv, cvars := cv, argStr := s } =
            StepResult.ok (InsnVal.str s :: stack) locals iv cv (StepControl.next (pc + 1)))
          (lowerParsedInsn optStrFreezeInsn
            { pc := pc, stack := stack, locals := locals, ivars := iv, cvars := cv, argStr := s } =
            StepResult.ok (InsnVal.frozenStr s :: stack) locals iv cv (StepControl.next (pc + 1))))
    (And (forall (s1 s2 : String) (rest locals : List InsnVal)
            (iv cv : List (Prod String InsnVal)) (pc : Nat),
      lowerParsedInsn concatstringsInsn
        { pc := pc, stack := InsnVal.str s2 :: InsnVal.str s1 :: rest,
          locals := locals, ivars := iv, cvars := cv, argCount := 2 } =
        StepResult.ok (InsnVal.str (s1 ++ s2) :: rest) locals iv cv (StepControl.next (pc + 1)))
    (And (forall (k1 v1 k2 v2 : InsnVal) (rest locals : List InsnVal)
            (iv cv : List (Prod String InsnVal)) (pc : Nat),
      lowerParsedInsn newhashInsn
        { pc := pc, stack := v2 :: k2 :: v1 :: k1 :: rest,
          locals := locals, ivars := iv, cvars := cv, argCount := 4 } =
        StepResult.ok (InsnVal.hsh [(k1, v1), (k2, v2)] :: rest) locals iv cv (StepControl.next (pc + 1)))
    (And (forall (lo hi : Int) (excl : Bool) (rest locals : List InsnVal)
            (iv cv : List (Prod String InsnVal)) (pc : Nat),
      lowerParsedInsn newrangeInsn
        { pc := pc, stack := InsnVal.int hi :: InsnVal.int lo :: rest,
          locals := locals, ivars := iv, cvars := cv, rangeExclusive := excl } =
        StepResult.ok (InsnVal.rng lo hi excl :: rest) locals iv cv (StepControl.next (pc + 1)))
    (And (forall (s : String) (rest locals : List InsnVal)
            (iv cv : List (Prod String InsnVal)) (pc : Nat),
      lowerParsedInsn internInsn
        { pc := pc, stack := InsnVal.str s :: rest,
          locals := locals, ivars := iv, cvars := cv } =
        StepResult.ok (InsnVal.sym s :: rest) locals iv cv (StepControl.next (pc + 1)))
         (forall (elems stack locals : List InsnVal) (pairs : List (Prod InsnVal InsnVal))
            (iv cv : List (Prod String InsnVal)) (pc : Nat),
      And (lowerParsedInsn optAryFreezeInsn
            { pc := pc, stack := stack, locals := locals, ivars := iv, cvars := cv, argArray := elems } =
            StepResult.ok (InsnVal.frozenArr elems :: stack) locals iv cv (StepControl.next (pc + 1)))
          (lowerParsedInsn optHashFreezeInsn
            { pc := pc, stack := stack, locals := locals, ivars := iv, cvars := cv, argHash := pairs } =
            StepResult.ok (InsnVal.frozenHsh pairs :: stack) locals iv cv (StepControl.next (pc + 1)))))))))))))))) := by
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))))))
  . intro s stack locals iv cv pc
    exact And.intro rfl rfl
  . intro s1 s2 rest locals iv cv pc
    simp [lowerParsedInsn, concatstringsInsn, hasUnmodeledCHelper, bodyTokens,
      isUnmodeledToken, unmodeledCHelpers, classifyInsn, joinStrings]
  . intro k1 v1 k2 v2 rest locals iv cv pc
    simp [lowerParsedInsn, newhashInsn, hasUnmodeledCHelper, bodyTokens,
      isUnmodeledToken, unmodeledCHelpers, classifyInsn, pairUp]
  . intro lo hi excl rest locals iv cv pc
    rfl
  . intro s rest locals iv cv pc
    rfl
  . intro elems stack locals pairs iv cv pc
    exact And.intro rfl rfl

-- Theorem 4: dupn, setn, topn, adjuststack, nop, branchnil semantics

theorem parsed_stack_dupn_setn_topn_adjuststack_sound :
    And (parseDefineInsn dupnTokens = .ok dupnInsn)
    (And (parseDefineInsn setnTokens = .ok setnInsn)
    (And (parseDefineInsn topnTokens = .ok topnInsn)
    (And (parseDefineInsn adjuststackTokens = .ok adjuststackInsn)
    (And (parseDefineInsn nopTokens = .ok nopInsn)
    (And (parseDefineInsn branchnilTokens = .ok branchnilInsn)
    (And (forall (n : Nat) (stack locals : List InsnVal)
            (iv cv : List (Prod String InsnVal)) (pc : Nat),
      stack.length >= n ->
      And (lowerParsedInsn dupnInsn
            { pc := pc, stack := stack, locals := locals, ivars := iv, cvars := cv, argCount := n } =
            StepResult.ok (stack.take n ++ stack) locals iv cv (StepControl.next (pc + 1)))
          (lowerParsedInsn adjuststackInsn
            { pc := pc, stack := stack, locals := locals, ivars := iv, cvars := cv, argCount := n } =
            StepResult.ok (stack.drop n) locals iv cv (StepControl.next (pc + 1))))
    (And (forall (v0 v1 v2 : InsnVal) (rest locals : List InsnVal)
            (iv cv : List (Prod String InsnVal)) (pc : Nat),
      And (lowerParsedInsn setnInsn
            { pc := pc, stack := v0 :: v1 :: v2 :: rest,
              locals := locals, ivars := iv, cvars := cv, argCount := 2 } =
            StepResult.ok (v0 :: v1 :: v0 :: rest) locals iv cv (StepControl.next (pc + 1)))
          (lowerParsedInsn topnInsn
            { pc := pc, stack := v0 :: v1 :: v2 :: rest,
              locals := locals, ivars := iv, cvars := cv, argCount := 1 } =
            StepResult.ok (v1 :: v0 :: v1 :: v2 :: rest) locals iv cv (StepControl.next (pc + 1))))
    (And (forall (stack locals : List InsnVal)
            (iv cv : List (Prod String InsnVal)) (pc : Nat),
      lowerParsedInsn nopInsn
        { pc := pc, stack := stack, locals := locals, ivars := iv, cvars := cv } =
        StepResult.ok stack locals iv cv (StepControl.next (pc + 1)))
    (And (forall (rest locals : List InsnVal)
            (iv cv : List (Prod String InsnVal)) (pc target : Nat),
      lowerParsedInsn branchnilInsn
        { pc := pc, stack := InsnVal.nilVal :: rest,
          locals := locals, ivars := iv, cvars := cv, branchTarget := target } =
        StepResult.ok rest locals iv cv (StepControl.jump target))
         (forall (v : InsnVal) (rest locals : List InsnVal)
            (iv cv : List (Prod String InsnVal)) (pc target : Nat),
      isNilVal v = false ->
      lowerParsedInsn branchnilInsn
        { pc := pc, stack := v :: rest,
          locals := locals, ivars := iv, cvars := cv, branchTarget := target } =
        StepResult.ok rest locals iv cv (StepControl.next (pc + 1)))))))))))) := by
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro rfl (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))))
  . intro n stack locals iv cv pc hlen
    have hnot : Not (stack.length < n) := by omega
    refine And.intro ?_ ?_
    . simp [lowerParsedInsn, dupnInsn, hasUnmodeledCHelper, bodyTokens,
        isUnmodeledToken, unmodeledCHelpers, classifyInsn, hnot]
    . simp [lowerParsedInsn, adjuststackInsn, hasUnmodeledCHelper, bodyTokens,
        isUnmodeledToken, unmodeledCHelpers, classifyInsn, hnot]
  . intro v0 v1 v2 rest locals iv cv pc
    refine And.intro ?_ ?_
    . simp [lowerParsedInsn, setnInsn, hasUnmodeledCHelper, bodyTokens,
        isUnmodeledToken, unmodeledCHelpers, classifyInsn]
    . simp [lowerParsedInsn, topnInsn, hasUnmodeledCHelper, bodyTokens,
        isUnmodeledToken, unmodeledCHelpers, classifyInsn]
  . intro stack locals iv cv pc
    rfl
  . intro rest locals iv cv pc target
    rfl
  . intro v rest locals iv cv pc target hnotnil
    simp [lowerParsedInsn, branchnilInsn, hasUnmodeledCHelper, bodyTokens,
      isUnmodeledToken, unmodeledCHelpers, classifyInsn, hnotnil]

-- Theorem 5: getinstancevariable, setinstancevariable, getclassvariable, setclassvariable,
-- opt_aset, opt_ltlt, opt_reverse, checkkeyword semantics

theorem parsed_ivar_cvar_and_aset_ltlt_sound :
    And (parseDefineInsn getinstancevariableTokens = .ok getinstancevariableInsn)
    (And (parseDefineInsn setinstancevariableTokens = .ok setinstancevariableInsn)
    (And (parseDefineInsn getclassvariableTokens = .ok getclassvariableInsn)
    (And (parseDefineInsn setclassvariableTokens = .ok setclassvariableInsn)
    (And (parseDefineInsn optAsetTokens = .ok optAsetInsn)
    (And (parseDefineInsn optLtltTokens = .ok optLtltInsn)
    (And (parseDefineInsn optReverseTokens = .ok optReverseInsn)
    (And (parseDefineInsn checkkeywordTokens = .ok checkkeywordInsn)
    (And (forall (k : String) (v : InsnVal) (rest locals : List InsnVal)
            (iv cv : List (Prod String InsnVal)) (pc : Nat),
      And (lowerParsedInsn setinstancevariableInsn
            { pc := pc, stack := v :: rest, locals := locals,
              ivars := iv, cvars := cv, argSym := k } =
            StepResult.ok rest locals (assocSet iv k v) cv (StepControl.next (pc + 1)))
          (lowerParsedInsn getinstancevariableInsn
            { pc := pc + 1, stack := rest, locals := locals,
              ivars := assocSet iv k v, cvars := cv, argSym := k } =
            StepResult.ok (v :: rest) locals (assocSet iv k v) cv (StepControl.next (pc + 2))))
    (And (forall (k : String) (v : InsnVal) (rest locals : List InsnVal)
            (iv cv : List (Prod String InsnVal)) (pc : Nat),
      And (lowerParsedInsn setclassvariableInsn
            { pc := pc, stack := v :: rest, locals := locals,
              ivars := iv, cvars := cv, argSym := k } =
            StepResult.ok rest locals iv (assocSet cv k v) (StepControl.next (pc + 1)))
          (lowerParsedInsn getclassvariableInsn
            { pc := pc + 1, stack := rest, locals := locals,
              ivars := iv, cvars := assocSet cv k v, argSym := k } =
            StepResult.ok (v :: rest) locals iv (assocSet cv k v) (StepControl.next (pc + 2))))
    (And (forall (elems rest locals : List InsnVal) (idx : Nat) (setVal : InsnVal)
            (iv cv : List (Prod String InsnVal)) (pc : Nat),
      lowerParsedInsn optAsetInsn
        { pc := pc, stack := setVal :: InsnVal.int (idx : Int) :: InsnVal.arr elems :: rest,
          locals := locals, ivars := iv, cvars := cv } =
        StepResult.ok (setVal :: rest) locals iv cv (StepControl.next (pc + 1)))
    (And (forall (elems rest locals : List InsnVal) (obj : InsnVal)
            (iv cv : List (Prod String InsnVal)) (pc : Nat),
      lowerParsedInsn optLtltInsn
        { pc := pc, stack := obj :: InsnVal.arr elems :: rest,
          locals := locals, ivars := iv, cvars := cv } =
        StepResult.ok (InsnVal.arr (elems ++ [obj]) :: rest) locals iv cv (StepControl.next (pc + 1)))
    (And (forall (n : Nat) (stack locals : List InsnVal)
            (iv cv : List (Prod String InsnVal)) (pc : Nat),
      stack.length >= n ->
      lowerParsedInsn optReverseInsn
        { pc := pc, stack := stack, locals := locals, ivars := iv, cvars := cv, argCount := n } =
        StepResult.ok ((stack.take n).reverse ++ stack.drop n) locals iv cv (StepControl.next (pc + 1)))
         (forall (bits idx : Nat) (stack locals : List InsnVal)
            (iv cv : List (Prod String InsnVal)) (pc : Nat),
      lowerParsedInsn checkkeywordInsn
        { pc := pc, stack := stack, locals := locals, ivars := iv, cvars := cv,
          kwBits := bits, kwIndex := idx } =
        StepResult.ok (InsnVal.bool (((bits >>> idx) &&& 1) == 1) :: stack) locals iv cv
          (StepControl.next (pc + 1))))))))))))))) := by
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))))))
  . intro k v rest locals iv cv pc
    refine And.intro rfl ?_
    simp [lowerParsedInsn, getinstancevariableInsn, hasUnmodeledCHelper, bodyTokens,
      isUnmodeledToken, unmodeledCHelpers, classifyInsn, assocLookup_assocSet_same]
  . intro k v rest locals iv cv pc
    refine And.intro rfl ?_
    simp [lowerParsedInsn, getclassvariableInsn, hasUnmodeledCHelper, bodyTokens,
      isUnmodeledToken, unmodeledCHelpers, classifyInsn, assocLookup_assocSet_same]
  . intro elems rest locals idx setVal iv cv pc
    by_cases hlt : idx < elems.length <;>
      simp [lowerParsedInsn, optAsetInsn, hasUnmodeledCHelper, bodyTokens,
        isUnmodeledToken, unmodeledCHelpers, classifyInsn, arrayAset, hlt]
  . intro elems rest locals obj iv cv pc
    rfl
  . intro n stack locals iv cv pc hlen
    have hnot : Not (stack.length < n) := by omega
    simp [lowerParsedInsn, optReverseInsn, hasUnmodeledCHelper, bodyTokens,
      isUnmodeledToken, unmodeledCHelpers, classifyInsn, hnot]
  . intro bits idx stack locals iv cv pc
    rfl

-- Theorem 6: bad variadic arity / stack underflow refuted/fault, and unmodeled C helpers / opcodes fail closed to unknown

theorem unmodeled_insn_or_bad_variadic_fails_closed :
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
    (And (forall (n : Nat) (stack locals : List InsnVal)
            (iv cv : List (Prod String InsnVal)) (pc : Nat),
      stack.length < n ->
      And (lowerParsedInsn dupnInsn
            { pc := pc, stack := stack, locals := locals, ivars := iv, cvars := cv, argCount := n } =
            StepResult.fault "stack_underflow")
      (And (lowerParsedInsn adjuststackInsn
            { pc := pc, stack := stack, locals := locals, ivars := iv, cvars := cv, argCount := n } =
            StepResult.fault "stack_underflow")
           (lowerParsedInsn concatstringsInsn
            { pc := pc, stack := stack, locals := locals, ivars := iv, cvars := cv, argCount := n } =
            StepResult.fault "stack_underflow")))
    (And (forall (k : Nat) (stack locals : List InsnVal)
            (iv cv : List (Prod String InsnVal)) (pc : Nat),
      lowerParsedInsn newhashInsn
        { pc := pc, stack := stack, locals := locals, ivars := iv, cvars := cv, argCount := 2 * k + 1 } =
        StepResult.fault "odd_hash_arity")
    (And (parseDefineInsn badVariadicNewhashTokens = .ok badVariadicNewhashInsn)
    (And (verifyParsedInsnDef badVariadicNewhashInsn = InsnsDefVerdict.refuted)
    (And (parseDefineInsn badVariadicAdjuststackTokens = .ok badVariadicAdjuststackInsn)
    (And (verifyParsedInsnDef badVariadicAdjuststackInsn = InsnsDefVerdict.refuted)
    (And (parseDefineInsn unmodeledCheckIntsTokens = .ok unmodeledCheckIntsInsn)
    (And (verifyParsedInsnDef unmodeledCheckIntsInsn = InsnsDefVerdict.unknown)
    (And (parseDefineInsn unmodeledVmExecCoreTokens = .ok unmodeledVmExecCoreInsn)
    (And (verifyParsedInsnDef unmodeledVmExecCoreInsn = InsnsDefVerdict.unknown)
    (And (parseDefineInsn unmodeledInsnTokens = .ok unmodeledInsnDef)
         (verifyParsedInsnDef unmodeledInsnDef = InsnsDefVerdict.unknown)))))))))))))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro rfl rfl)))))))))))))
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
      | branchif | jump | putnil
      | nop | putself | putstring | duparray | duphash | newhash | newrange
      | concatstrings | toregexp | intern | optAnd | optOr | optSize | optSucc
      | optAset | optLtlt | optStrFreeze | optAryFreeze | optHashFreeze
      | optReverse | dupn | setn | topn | adjuststack | branchnil
      | getinstancevariable | setinstancevariable | getclassvariable
      | setclassvariable | checkkeyword =>
        refine And.intro ?_ ?_
        . simp [verifyParsedInsnDef, hun, hk, hinv]
        . simp [verifyParsedInsnDef, hun, hk, hinv]
          decide
  . intro n stack locals iv cv pc hlt
    refine And.intro ?_ (And.intro ?_ ?_)
    . simp [lowerParsedInsn, dupnInsn, hasUnmodeledCHelper, bodyTokens,
        isUnmodeledToken, unmodeledCHelpers, classifyInsn, hlt]
    . simp [lowerParsedInsn, adjuststackInsn, hasUnmodeledCHelper, bodyTokens,
        isUnmodeledToken, unmodeledCHelpers, classifyInsn, hlt]
    . simp [lowerParsedInsn, concatstringsInsn, hasUnmodeledCHelper, bodyTokens,
        isUnmodeledToken, unmodeledCHelpers, classifyInsn, hlt]
  . intro k stack locals iv cv pc
    simp [lowerParsedInsn, newhashInsn, hasUnmodeledCHelper, bodyTokens,
      isUnmodeledToken, unmodeledCHelpers, classifyInsn]

end CrubyInsnsDef60
