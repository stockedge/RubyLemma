import Std

namespace GenOpcodeStruct

/-- Values in the pure/structured W85 subset. -/
inductive Val where
  | nil
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | sym (s : String)
  | ary (xs : List Val)
  | hash (entries : List (String × Val))
  | regex (pat : String)
  | blk (fnTag : Nat)
  | selfObj
  deriving Repr

def valEq : Val → Val → Bool
  | .nil, .nil => true
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .str a, .str b => a == b
  | .sym a, .sym b => a == b
  | .ary a, .ary b => a.length == b.length
  | .hash a, .hash b => a.length == b.length
  | .regex a, .regex b => a == b
  | .blk a, .blk b => a == b
  | .selfObj, .selfObj => true
  | _, _ => false

/-- Call metadata.  The flag is part of the fail-closed check. -/
structure CallMeta where
  mid : String
  flag : Nat
  argc : Nat
  deriving Repr, BEq, DecidableEq

def checkMeta (m : CallMeta) (mid : String) (flag argc : Nat) : Bool :=
  m.flag == flag && m.mid == mid && m.argc == argc

def checkCall (m : CallMeta) (mid : String) (argc : Nat) : Bool :=
  checkMeta m mid 16 argc

def checkInvokeBlock (m : CallMeta) : Bool :=
  m.flag == 16 && m.argc == 1

theorem checkMeta_true_iff (m : CallMeta) (mid : String) (flag argc : Nat) :
    checkMeta m mid flag argc = true ↔
      ((m.flag = flag ∧ m.mid = mid) ∧ m.argc = argc) := by
  simp [checkMeta]

theorem checkCall_true_iff (m : CallMeta) (mid : String) (argc : Nat) :
    checkCall m mid argc = true ↔
      ((m.flag = 16 ∧ m.mid = mid) ∧ m.argc = argc) := by
  simp [checkCall, checkMeta]

theorem checkInvokeBlock_true_iff (m : CallMeta) :
    checkInvokeBlock m = true ↔ m.flag = 16 ∧ m.argc = 1 := by
  simp [checkInvokeBlock]

def validSendMeta (m : CallMeta) : Bool :=
  (m.mid == "times" && m.flag == 0 && m.argc == 0) ||
  (m.mid == "proc" && m.flag == 4 && m.argc == 0)

def checkSendForward (m : CallMeta) : Bool :=
  (m.flag == 8196 || m.flag == 8192) && m.argc == 0

def truthy : Val → Bool
  | .nil => false
  | .bool false => false
  | _ => true

def valToStr : Val → String
  | .nil => ""
  | .bool b => if b then "true" else "false"
  | .int n => toString n
  | .str s => s
  | .sym s => s
  | .ary _ => "[...]"
  | .hash _ => "{...}"
  | .regex p => p
  | .blk _ => "<block>"
  | .selfObj => "self"

def containsVal : List Val → Val → Bool
  | [], _ => false
  | y :: ys, x => if valEq y x then true else containsVal ys x

def isPrefixAt (needle hay : List Char) (i : Nat) : Bool :=
  (hay.drop i).take needle.length == needle

def findAux (needle hay : List Char) (fuel i : Nat) : Option Nat :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      if isPrefixAt needle hay i then some i
      else findAux needle hay fuel (i + 1)

/-- Leftmost substring match position for a literal/dynamic regexp body. -/
def findSubstr (hay needle : String) : Option Nat :=
  findAux needle.toList hay.toList (hay.toList.length + 1) 0

def regexOutcome (hay needle : String) : Val :=
  match findSubstr hay needle with
  | some i => .int (i : Int)
  | none => .nil

/-- A pure block `blk tag` adds `tag` to an integer argument. -/
def applyBlock : Val → Val → Option Val
  | .blk tag, .int n => some (.int (n + (tag : Int)))
  | _, _ => none

def getLocalAt : List Val → Nat → Option Val
  | v :: _, 0 => some v
  | _ :: rest, n + 1 => getLocalAt rest n
  | [], _ => none

def getElemAt : List Val → Nat → Option Val
  | v :: _, 0 => some v
  | _ :: rest, n + 1 => getElemAt rest n
  | [], _ => none

def setAt {α : Type} : List α → Nat → α → Option (List α)
  | [], _, _ => none
  | _ :: xs, 0, v => some (v :: xs)
  | x :: xs, n + 1, v =>
      match setAt xs n v with
      | some ys => some (x :: ys)
      | none => none

def setLocalAt (xs : List Val) (slot : Nat) (v : Val) : Option (List Val) :=
  setAt xs slot v

/-- Structured stack/lexical/block state. -/
structure State where
  stack : List Val
  locals : List Val
  block : Option Val
  deriving Repr

inductive ExecRes where
  | ok (st : State)
  | thrown (tag : Nat) (v : Val)
  | err
  deriving Repr

/-- Instructions for the W85 subset: the 15 new opcodes plus helpers. -/
inductive Op where
  | pushNil
  | pushBool (b : Bool)
  | pushInt (n : Int)
  | pushStr (s : String)
  | pushSym (s : String)
  | pushRegex (pat : String)
  | pushAry (xs : List Val)
  | pushHash (entries : List (String × Val))
  | putSelf
  | getLocal (slot : Nat)
  | setLocal (slot : Nat)
  | dup
  | pop
  | swap
  | newArray (n : Nat)
  | concatStrings (n : Nat)
  | intern
  | objToString (m : CallMeta)
  | anyToString
  | toRegexp (opt n : Nat)
  | getBlockParam (slot : Nat)
  | getBlockParamProxy (slot : Nat)
  | setBlockParam (slot : Nat)
  | invokeblock (m : CallMeta)
  | optPlus (m : CallMeta)
  | optRegexpMatch2 (m : CallMeta)
  | optLength (m : CallMeta)
  | optEq (m : CallMeta)
  | optAref (m : CallMeta)
  | optSendWithoutBlock (m : CallMeta)
  | send (m : CallMeta) (block : Option (List Op))
  | sendForward (m : CallMeta)
  | throw (tag : Nat)
  | checkMatch (flag : Nat)
  | checkType (typ : Nat)
  | adjustStack (n : Nat)
  | splatArray (flag : Bool)
  | pushToArrayKwSplat
  | branchIf (skip : Nat)
  | branchUnless (skip : Nat)
  | leave

def blockOffset : List Op → Option Nat
  | [.getLocal _, .leave] => some 0
  | [.getLocal _, .pushInt k, .optPlus m, .leave] =>
      if k ≥ 0 then
        if checkCall m "+" 1 then some k.toNat else none
      else none
  | _ => none

def typeTag : Val → Nat
  | .str _ => 5
  | .regex _ => 6
  | .ary _ => 7
  | _ => 0

def applyTarget (mid : String) (args : List Val) : Option Val :=
  if mid == "fwd_target" then
    match args with
    | [.int a, .int b] => some (.int (a + b))
    | _ => none
  else none

def joinStrings : List Val → Option String
  | [] => some ""
  | .str s :: rest =>
      match joinStrings rest with
      | some acc => some (acc ++ s)
      | none => none
  | _ => none

/-- Pure single-instruction step.  Control-flow/send ops are handled in `execFuel`. -/
def step (st : State) : Op → ExecRes
  | .pushNil => .ok { st with stack := .nil :: st.stack }
  | .pushBool b => .ok { st with stack := .bool b :: st.stack }
  | .pushInt n => .ok { st with stack := .int n :: st.stack }
  | .pushStr s => .ok { st with stack := .str s :: st.stack }
  | .pushSym s => .ok { st with stack := .sym s :: st.stack }
  | .pushRegex p => .ok { st with stack := .regex p :: st.stack }
  | .pushAry xs => .ok { st with stack := .ary xs :: st.stack }
  | .pushHash es => .ok { st with stack := .hash es :: st.stack }
  | .putSelf => .ok { st with stack := .selfObj :: st.stack }
  | .getLocal slot =>
      match getLocalAt st.locals slot with
      | some v => .ok { st with stack := v :: st.stack }
      | none => .err
  | .setLocal slot =>
      match st.stack with
      | v :: rest =>
          match setLocalAt st.locals slot v with
          | some ls => .ok { st with stack := rest, locals := ls }
          | none => .err
      | [] => .err
  | .dup =>
      match st.stack with
      | v :: _ => .ok { st with stack := v :: st.stack }
      | [] => .err
  | .pop =>
      match st.stack with
      | _ :: rest => .ok { st with stack := rest }
      | [] => .err
  | .swap =>
      match st.stack with
      | a :: b :: rest => .ok { st with stack := b :: a :: rest }
      | _ => .err
  | .newArray n =>
      if st.stack.length < n then .err
      else
        let vals := st.stack.take n
        .ok { st with stack := .ary vals.reverse :: st.stack.drop n }
  | .concatStrings n =>
      if n == 0 then .ok { st with stack := .str "" :: st.stack }
      else if st.stack.length < n then .err
      else
        match joinStrings (st.stack.take n) with
        | some s => .ok { st with stack := .str s :: st.stack.drop n }
        | none => .err
  | .intern =>
      match st.stack with
      | .str s :: rest => .ok { st with stack := .sym s :: rest }
      | _ => .err
  | .objToString m =>
      if checkMeta m "to_s" 20 0 then
        match st.stack with
        | v :: rest => .ok { st with stack := .str (valToStr v) :: rest }
        | [] => .err
      else .err
  | .anyToString =>
      match st.stack with
      | .str s :: _orig :: rest => .ok { st with stack := .str s :: rest }
      | _ => .err
  | .toRegexp opt n =>
      if opt == 0 && n == 2 then
        match st.stack with
        | .str p :: .str pre :: rest =>
            .ok { st with stack := .regex (pre ++ p) :: rest }
        | _ => .err
      else .err
  | .getBlockParam _slot =>
      let v := st.block.getD .nil
      .ok { st with stack := v :: st.stack }
  | .getBlockParamProxy _slot =>
      let v := st.block.getD .nil
      .ok { st with stack := v :: st.stack }
  | .setBlockParam _slot =>
      match st.stack with
      | v :: rest => .ok { st with stack := rest, block := some v }
      | [] => .err
  | .invokeblock m =>
      if checkInvokeBlock m then
        match st.stack, st.block with
        | arg :: rest, some f =>
            match applyBlock f arg with
            | some v => .ok { st with stack := v :: rest }
            | none => .err
        | _, _ => .err
      else .err
  | .optPlus m =>
      if checkCall m "+" 1 then
        match st.stack with
        | .int b :: .int a :: rest =>
            .ok { st with stack := .int (a + b) :: rest }
        | _ => .err
      else .err
  | .optRegexpMatch2 m =>
      if checkCall m "=~" 1 then
        match st.stack with
        | .str hay :: .regex pat :: rest =>
            .ok { st with stack := regexOutcome hay pat :: rest }
        | _ => .err
      else .err
  | .optLength m =>
      if checkCall m "length" 0 then
        match st.stack with
        | .ary xs :: rest =>
            .ok { st with stack := .int (xs.length : Int) :: rest }
        | _ => .err
      else .err
  | .optEq m =>
      if checkCall m "==" 1 then
        match st.stack with
        | .int b :: .int a :: rest =>
            .ok { st with stack := .bool (a == b) :: rest }
        | _ => .err
      else .err
  | .optAref m =>
      if checkCall m "[]" 1 then
        match st.stack with
        | .int i :: .ary xs :: rest =>
            if i < 0 then .err
            else
              match getElemAt xs i.toNat with
              | some v => .ok { st with stack := v :: rest }
              | none => .err
        | _ => .err
      else .err
  | .optSendWithoutBlock m =>
      if checkCall m "call" 1 then
        match st.stack with
        | arg :: f :: rest =>
            match applyBlock f arg with
            | some v => .ok { st with stack := v :: rest }
            | none => .err
        | _ => .err
      else .err
  | .send m _block =>
      if validSendMeta m then .ok st else .err
  | .sendForward m =>
      if checkSendForward m then
        match st.stack with
        | .int y :: .int x :: .selfObj :: rest =>
            match applyTarget m.mid [.int x, .int y] with
            | some v => .ok { st with stack := v :: rest }
            | none => .err
        | _ => .err
      else .err
  | .throw tag =>
      match st.stack with
      | v :: _ => .thrown tag v
      | [] => .err
  | .checkMatch flag =>
      match st.stack with
      | .ary pats :: target :: rest =>
          if flag == 6 then
            .ok { st with stack := .bool (containsVal pats target) :: rest }
          else .err
      | _ => .err
  | .checkType typ =>
      match st.stack with
      | v :: rest => .ok { st with stack := .bool (typeTag v == typ) :: rest }
      | [] => .err
  | .adjustStack n =>
      if st.stack.length < n then .err
      else .ok { st with stack := st.stack.drop n }
  | .splatArray _flag =>
      match st.stack with
      | .ary _ :: _ => .ok st
      | .nil :: rest => .ok { st with stack := .ary [] :: rest }
      | _ => .err
  | .pushToArrayKwSplat =>
      match st.stack with
      | .hash es :: .ary xs :: rest =>
          if es.isEmpty then .ok { st with stack := .ary xs :: rest }
          else .ok { st with stack := .ary (xs ++ [.hash es]) :: rest }
      | _ => .err
  | .branchIf _ => .err
  | .branchUnless _ => .err
  | .leave =>
      match st.stack with
      | v :: _ => .ok { st with stack := [v] }
      | [] => .err

def execFuel : Nat → State → List Op → ExecRes
  | 0, _, _ => .err
  | _ + 1, st, [] => .ok st
  | _ + 1, st, .leave :: _ => step st .leave
  | _ + 1, st, .throw tag :: _ => step st (.throw tag)
  | fuel + 1, st, .branchIf skip :: rest =>
      match st.stack with
      | v :: tail =>
          if truthy v then
            execFuel fuel { st with stack := tail } (rest.drop skip)
          else
            execFuel fuel { st with stack := tail } rest
      | [] => .err
  | fuel + 1, st, .branchUnless skip :: rest =>
      match st.stack with
      | v :: tail =>
          if truthy v then
            execFuel fuel { st with stack := tail } rest
          else
            execFuel fuel { st with stack := tail } (rest.drop skip)
      | [] => .err
  | fuel + 1, st, .send m block :: rest =>
      if validSendMeta m then
        if m.mid == "proc" then
          match st.stack with
          | _recv :: tail =>
              match block with
              | some bops =>
                  match blockOffset bops with
                  | some tag =>
                      execFuel fuel { st with stack := .blk tag :: tail } rest
                  | none => .err
              | none => .err
          | [] => .err
        else if m.mid == "times" then
          match st.stack with
          | .int 1 :: tail =>
              match block with
              | some bops =>
                  match execFuel fuel { st with stack := [] } bops with
                  | .ok _ => execFuel fuel { st with stack := .int 1 :: tail } rest
                  | .thrown 2 v => execFuel fuel { st with stack := v :: tail } rest
                  | .thrown tag v => .thrown tag v
                  | .err => .err
              | none => .err
          | _ => .err
        else .err
      else .err
  | fuel + 1, st, op :: rest =>
      match step st op with
      | .ok st' => execFuel fuel st' rest
      | .thrown tag v => .thrown tag v
      | .err => .err

def exec (st : State) (ops : List Op) : ExecRes :=
  execFuel (ops.length * 32 + 32) st ops

def runOk (st : State) (ops : List Op) : Option State :=
  match exec st ops with
  | .ok s => some s
  | _ => none

def procMeta : CallMeta := { mid := "proc", flag := 4, argc := 0 }

def blockParamProg (mc : CallMeta) : List Op :=
  [ .getBlockParamProxy 0, .branchIf 3, .putSelf,
    .send procMeta (some [.getLocal 0, .leave]), .setBlockParam 0,
    .getBlockParamProxy 0, .getLocal 0, .optSendWithoutBlock mc ]

def breakProg (k : Int) (mp mt : CallMeta) : List Op :=
  [ .pushInt 1,
    .send mt (some [.getLocal 0, .pushInt k, .optPlus mp, .throw 2]),
    .leave ]

def internProg (mto : CallMeta) : List Op :=
  [ .pushStr "k_", .getLocal 0, .dup, .objToString mto, .anyToString,
    .concatStrings 2, .intern, .leave ]

def dynRegexProg (mto mr : CallMeta) : List Op :=
  [ .pushStr "", .getLocal 0, .dup, .objToString mto, .anyToString,
    .toRegexp 0 2, .getLocal 1, .optRegexpMatch2 mr, .leave ]

def litRegexProg (mr : CallMeta) : List Op :=
  [ .pushRegex "abc", .getLocal 0, .optRegexpMatch2 mr, .leave ]

def caseSplatProg : List Op :=
  [ .getLocal 0, .dup, .getLocal 1, .splatArray true, .checkMatch 6,
    .branchIf 3, .pop, .pushInt 0, .leave, .pop, .pushInt 1, .leave ]

def patPairProg (mlen meq maref mplus : CallMeta) : List Op :=
  [ .getLocal 0, .dup, .checkType 7, .branchUnless 19,
    .dup, .optLength mlen, .pushInt 2, .optEq meq, .branchUnless 14,
    .dup, .pushInt 0, .optAref maref, .setLocal 1,
    .dup, .pushInt 1, .optAref maref, .setLocal 2,
    .dup, .adjustStack 2,
    .getLocal 1, .getLocal 2, .optPlus mplus,
    .leave,
    .dup, .adjustStack 2, .pushInt 0, .leave ]

def fwdProg (m : CallMeta) : List Op :=
  [ .putSelf, .getLocal 0, .getLocal 1, .sendForward m, .leave ]

def kwSplatProg (xs : List Val) (entries : List (String × Val)) : List Op :=
  [ .pushAry xs, .pushHash entries, .pushToArrayKwSplat, .leave ]

def kwSplatOneProg (entries : List (String × Val)) : List Op :=
  [ .pushInt 1, .newArray 1, .pushHash entries, .pushToArrayKwSplat, .leave ]

theorem invokeblock_preserves (x k : Int) (tag : Nat) (mp mi : CallMeta)
    (hp : checkCall mp "+" 1 = true) (hi : checkInvokeBlock mi = true) :
    exec { stack := [], locals := [.int x], block := some (.blk tag) }
        [.getLocal 0, .pushInt k, .optPlus mp, .invokeblock mi]
      = .ok { stack := [.int (x + k + (tag : Int))], locals := [.int x],
              block := some (.blk tag) } ∧
    exec { stack := [], locals := [.int x], block := some (.blk 0) }
        [.getLocal 0, .pushInt k, .optPlus mp, .invokeblock mi]
      = .ok { stack := [.int (x + k)], locals := [.int x],
              block := some (.blk 0) } := by
  have hp' : ((mp.flag = 16 ∧ mp.mid = "+") ∧ mp.argc = 1) :=
    (checkCall_true_iff mp "+" 1).mp hp
  have hi' : mi.flag = 16 ∧ mi.argc = 1 :=
    (checkInvokeBlock_true_iff mi).mp hi
  constructor <;>
  simp [exec, execFuel, step, getLocalAt, applyBlock, checkInvokeBlock,
        checkCall, checkMeta, hp', hi']

theorem blockparam_proxy_and_default_preserves
    (x : Int) (tag : Nat) (mc : CallMeta)
    (hc : checkCall mc "call" 1 = true) :
    exec { stack := [], locals := [.int x], block := some (.blk tag) }
        [.getBlockParam 0, .leave]
      = .ok { stack := [.blk tag], locals := [.int x],
              block := some (.blk tag) } ∧
    exec { stack := [], locals := [.int x], block := none }
        [.getBlockParam 0, .leave]
      = .ok { stack := [.nil], locals := [.int x], block := none } ∧
    exec { stack := [], locals := [.int x], block := some (.blk tag) }
        (blockParamProg mc)
      = .ok { stack := [.int (x + (tag : Int))], locals := [.int x],
              block := some (.blk tag) } ∧
    exec { stack := [], locals := [.int x], block := none }
        (blockParamProg mc)
      = .ok { stack := [.int x], locals := [.int x],
              block := some (.blk 0) } := by
  have hc' : ((mc.flag = 16 ∧ mc.mid = "call") ∧ mc.argc = 1) :=
    (checkCall_true_iff mc "call" 1).mp hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [exec, execFuel, step]
  · simp [exec, execFuel, step]
  · simp [exec, execFuel, step, blockParamProg, procMeta,
          applyBlock, truthy, checkCall, checkMeta, hc',
          getLocalAt]
  · simp [exec, execFuel, step, blockParamProg, procMeta, blockOffset,
          applyBlock, validSendMeta, truthy, checkCall, checkMeta, hc',
          getLocalAt]

theorem throw_break_exits_send_block (x k : Int) (mp mt : CallMeta)
    (hp : checkCall mp "+" 1 = true)
    (ht : checkMeta mt "times" 0 0 = true) :
    exec { stack := [], locals := [.int x], block := none }
        (breakProg k mp mt)
      = .ok { stack := [.int (x + k)], locals := [.int x], block := none } := by
  have hp' : ((mp.flag = 16 ∧ mp.mid = "+") ∧ mp.argc = 1) :=
    (checkCall_true_iff mp "+" 1).mp hp
  have ht' : ((mt.flag = 0 ∧ mt.mid = "times") ∧ mt.argc = 0) :=
    (checkMeta_true_iff mt "times" 0 0).mp ht
  have hmid : mt.mid = "times" := ht'.1.2
  have hval : validSendMeta mt = true := by
    simp [validSendMeta, ht'.1.1, ht'.1.2, ht'.2]
  simp [exec, execFuel, step, breakProg, getLocalAt,
        validSendMeta, checkCall, checkMeta, hp', ht']

theorem intern_and_regex_match_preserves
    (s hay needle : String) (mto mr : CallMeta)
    (hto : checkMeta mto "to_s" 20 0 = true)
    (hr : checkCall mr "=~" 1 = true) :
    exec { stack := [], locals := [.str s], block := none } (internProg mto)
      = .ok { stack := [.sym ("k_" ++ s)], locals := [.str s], block := none } ∧
    exec { stack := [], locals := [.str needle, .str hay], block := none }
        (dynRegexProg mto mr)
      = .ok { stack := [regexOutcome hay needle],
              locals := [.str needle, .str hay], block := none } ∧
    exec { stack := [], locals := [.str hay], block := none } (litRegexProg mr)
      = .ok { stack := [regexOutcome hay "abc"], locals := [.str hay],
              block := none } := by
  have hto' : ((mto.flag = 20 ∧ mto.mid = "to_s") ∧ mto.argc = 0) :=
    (checkMeta_true_iff mto "to_s" 20 0).mp hto
  have hr' : ((mr.flag = 16 ∧ mr.mid = "=~") ∧ mr.argc = 1) :=
    (checkCall_true_iff mr "=~" 1).mp hr
  refine ⟨?_, ?_, ?_⟩
  · simp [exec, execFuel, step, internProg, joinStrings, valToStr,
          checkMeta, hto', getLocalAt]
  · simp [exec, execFuel, step, dynRegexProg, valToStr,
          checkMeta, checkCall, hto', hr', getLocalAt]
  · simp [exec, execFuel, step, litRegexProg, checkMeta, checkCall,
          hr', getLocalAt]

theorem checkmatch_and_pattern_checktype_adjuststack_preserves
    (mlen meq maref mplus : CallMeta)
    (hlen : checkCall mlen "length" 0 = true)
    (heq : checkCall meq "==" 1 = true)
    (href : checkCall maref "[]" 1 = true)
    (hplus : checkCall mplus "+" 1 = true)
    (a : List Val) (x : Val) :
    (exec { stack := [], locals := [x, .ary a], block := none } caseSplatProg
      = .ok { stack := [if containsVal a x then .int 1 else .int 0],
              locals := [x, .ary a], block := none }) ∧
    (∀ (a b : Int),
      exec { stack := [], locals := [.ary [.int a, .int b], .nil, .nil],
             block := none } (patPairProg mlen meq maref mplus)
        = .ok { stack := [.int (a + b)],
                locals := [.ary [.int a, .int b], .int a, .int b],
                block := none }) ∧
    (∀ (v : Val), typeTag v ≠ 7 →
      exec { stack := [], locals := [v, .nil, .nil], block := none }
          (patPairProg mlen meq maref mplus)
        = .ok { stack := [.int 0], locals := [v, .nil, .nil], block := none }) ∧
    (∀ (xs : List Val), xs.length ≠ 2 →
      exec { stack := [], locals := [.ary xs, .nil, .nil], block := none }
          (patPairProg mlen meq maref mplus)
        = .ok { stack := [.int 0], locals := [.ary xs, .nil, .nil],
                block := none }) := by
  have hlen' : ((mlen.flag = 16 ∧ mlen.mid = "length") ∧ mlen.argc = 0) :=
    (checkCall_true_iff mlen "length" 0).mp hlen
  have heq' : ((meq.flag = 16 ∧ meq.mid = "==") ∧ meq.argc = 1) :=
    (checkCall_true_iff meq "==" 1).mp heq
  have href' : ((maref.flag = 16 ∧ maref.mid = "[]") ∧ maref.argc = 1) :=
    (checkCall_true_iff maref "[]" 1).mp href
  have hplus' : ((mplus.flag = 16 ∧ mplus.mid = "+") ∧ mplus.argc = 1) :=
    (checkCall_true_iff mplus "+" 1).mp hplus
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hc : containsVal a x <;>
      simp [hc, exec, execFuel, step, caseSplatProg, truthy, getLocalAt]
  · intro a b
    simp [exec, execFuel, step, patPairProg, typeTag, truthy,
          checkCall, checkMeta, hlen', heq', href', hplus',
          getLocalAt, setLocalAt, setAt, getElemAt]
  · intro v hv
    have htype : (typeTag v == 7) = false := by
      simp [hv]
    simp [exec, execFuel, step, patPairProg, truthy, htype, getLocalAt]
  · intro xs hxs
    have hne : (xs.length : Int) ≠ 2 := by omega
    have hbeq : (((xs.length : Int) == 2)) = false := by
      simp [hne]
    simp [exec, execFuel, step, patPairProg, typeTag, truthy,
          checkCall, checkMeta, hlen', heq', hbeq, getLocalAt]

theorem sendforward_and_kwsplat_preserves
    (m : CallMeta) (x y : Int) (v : Val)
    (hm : checkSendForward m = true)
    (hv : applyTarget m.mid [.int x, .int y] = some v)
    (xs : List Val) (entries : List (String × Val)) :
    exec { stack := [], locals := [.int x, .int y], block := none }
        (fwdProg m)
      = .ok { stack := [v], locals := [.int x, .int y], block := none } ∧
    exec { stack := [], locals := [], block := none }
        (kwSplatProg xs entries)
      = .ok { stack := [.ary (if entries.isEmpty then xs
                              else xs ++ [.hash entries])],
              locals := [], block := none } ∧
    exec { stack := [], locals := [], block := none }
        (kwSplatOneProg [])
      = .ok { stack := [.ary [.int 1]], locals := [], block := none } ∧
    exec { stack := [], locals := [], block := none }
        (kwSplatOneProg [("a", .int 2)])
      = .ok { stack := [.ary [.int 1, .hash [("a", .int 2)]]],
              locals := [], block := none } := by
  have hm' : (m.flag = 8196 ∨ m.flag = 8192) ∧ m.argc = 0 := by
    simpa [checkSendForward] using hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [exec, execFuel, step, fwdProg, getLocalAt, checkSendForward, hm', hv]
  · cases h : entries.isEmpty <;>
      simp [h, exec, execFuel, step, kwSplatProg]
  · simp [exec, execFuel, step, kwSplatOneProg]
  · simp [exec, execFuel, step, kwSplatOneProg]

theorem struct_rejects_bad_flag (st : State) (m : CallMeta)
    (hm : m.flag ≠ 16) (hsm : validSendMeta m = false)
    (hfm : checkSendForward m = false) :
    step st (.optPlus m) = .err ∧
    step st (.optRegexpMatch2 m) = .err ∧
    step st (.optLength m) = .err ∧
    step st (.optEq m) = .err ∧
    step st (.optAref m) = .err ∧
    step st (.optSendWithoutBlock m) = .err ∧
    step st (.invokeblock m) = .err ∧
    step st (.send m none) = .err ∧
    step st (.sendForward m) = .err := by
  have hm' : m.flag ≠ 16 := hm
  have hflag : (m.flag == 16) = false := by
    simp [hm']
  simp [step, checkCall, checkMeta, checkInvokeBlock, hflag, hsm, hfm]

end GenOpcodeStruct
