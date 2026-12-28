import Std

namespace CrubyInsnsDef110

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

-- All 110 authentic CRuby 3.4.13 base instructions + generic unmodeled sentinel
inductive InsnKind where
  -- Previous 60 base opcodes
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
  -- Final 50 authentic CRuby 3.4.13 base opcodes
  -- 1. Specialized locals/literals (6)
  | getlocalWC0
  | getlocalWC1
  | setlocalWC0
  | setlocalWC1
  | putobjectInt2fix0
  | putobjectInt2fix1
  -- 2. Block params, specials, constants, globals, defined? (13)
  | getblockparam
  | setblockparam
  | getblockparamproxy
  | getspecial
  | setspecial
  | optGetconstantPath
  | getconstant
  | setconstant
  | getglobal
  | setglobal
  | putspecialobject
  | defined
  | definedivar
  -- 3. String/array/splat/kw/pattern (14)
  | putchilledstring
  | anytostring
  | objtostring
  | optStrUminus
  | pushtoarraykwsplat
  | expandarray
  | concatarray
  | concattoarray
  | pushtoarray
  | splatarray
  | splatkw
  | checkmatch
  | checktype
  | optRegexpmatch2
  -- 4. Optimized aref/aset/array/case/once (6)
  | optDuparraySend
  | optNewarraySend
  | optCaseDispatch
  | optAsetWith
  | optArefWith
  | once
  -- 5. Class/method/send/super/throw/builtin (11)
  | defineclass
  | definemethod
  | definesmethod
  | send
  | sendforward
  | invokesuper
  | invokesuperforward
  | throwInsn
  | invokebuiltin
  | optInvokebuiltinDelegate
  | optInvokebuiltinDelegateLeave
  -- Unmodeled sentinel
  | generic
  deriving BEq, Repr, Inhabited

def classifyInsn : String -> InsnKind
  | "opt_plus" => .optPlus
  | "putobject" => .putobject
  | "getlocal" => .getlocal
  | "branchunless" => .branchunless
  | "leave" => .leave
  | "opt_minus" => .optMinus
  | "opt_mult" => .optMult
  | "opt_lt" => .optLt
  | "setlocal" => .setlocal
  | "opt_send_without_block" => .optSendWithoutBlock
  | "newarray" => .newarray
  | "invokeblock" => .invokeblock
  | "opt_div" => .optDiv
  | "opt_mod" => .optMod
  | "opt_eq" => .optEq
  | "opt_neq" => .optNeq
  | "opt_le" => .optLe
  | "opt_gt" => .optGt
  | "opt_ge" => .optGe
  | "opt_not" => .optNot
  | "opt_nil_p" => .optNilP
  | "opt_aref" => .optAref
  | "opt_length" => .optLength
  | "opt_empty_p" => .optEmptyP
  | "dup" => .dup
  | "pop" => .pop
  | "swap" => .swap
  | "branchif" => .branchif
  | "jump" => .jump
  | "putnil" => .putnil
  | "nop" => .nop
  | "putself" => .putself
  | "putstring" => .putstring
  | "duparray" => .duparray
  | "duphash" => .duphash
  | "newhash" => .newhash
  | "newrange" => .newrange
  | "concatstrings" => .concatstrings
  | "toregexp" => .toregexp
  | "intern" => .intern
  | "opt_and" => .optAnd
  | "opt_or" => .optOr
  | "opt_size" => .optSize
  | "opt_succ" => .optSucc
  | "opt_aset" => .optAset
  | "opt_ltlt" => .optLtlt
  | "opt_str_freeze" => .optStrFreeze
  | "opt_ary_freeze" => .optAryFreeze
  | "opt_hash_freeze" => .optHashFreeze
  | "opt_reverse" => .optReverse
  | "dupn" => .dupn
  | "setn" => .setn
  | "topn" => .topn
  | "adjuststack" => .adjuststack
  | "branchnil" => .branchnil
  | "getinstancevariable" => .getinstancevariable
  | "setinstancevariable" => .setinstancevariable
  | "getclassvariable" => .getclassvariable
  | "setclassvariable" => .setclassvariable
  | "checkkeyword" => .checkkeyword
  | "getlocal_WC_0" => .getlocalWC0
  | "getlocal_WC_1" => .getlocalWC1
  | "setlocal_WC_0" => .setlocalWC0
  | "setlocal_WC_1" => .setlocalWC1
  | "putobject_INT2FIX_0_" => .putobjectInt2fix0
  | "putobject_INT2FIX_1_" => .putobjectInt2fix1
  | "getblockparam" => .getblockparam
  | "setblockparam" => .setblockparam
  | "getblockparamproxy" => .getblockparamproxy
  | "getspecial" => .getspecial
  | "setspecial" => .setspecial
  | "opt_getconstant_path" => .optGetconstantPath
  | "getconstant" => .getconstant
  | "setconstant" => .setconstant
  | "getglobal" => .getglobal
  | "setglobal" => .setglobal
  | "putspecialobject" => .putspecialobject
  | "defined" => .defined
  | "definedivar" => .definedivar
  | "putchilledstring" => .putchilledstring
  | "anytostring" => .anytostring
  | "objtostring" => .objtostring
  | "opt_str_uminus" => .optStrUminus
  | "pushtoarraykwsplat" => .pushtoarraykwsplat
  | "expandarray" => .expandarray
  | "concatarray" => .concatarray
  | "concattoarray" => .concattoarray
  | "pushtoarray" => .pushtoarray
  | "splatarray" => .splatarray
  | "splatkw" => .splatkw
  | "checkmatch" => .checkmatch
  | "checktype" => .checktype
  | "opt_regexpmatch2" => .optRegexpmatch2
  | "opt_duparray_send" => .optDuparraySend
  | "opt_newarray_send" => .optNewarraySend
  | "opt_case_dispatch" => .optCaseDispatch
  | "opt_aset_with" => .optAsetWith
  | "opt_aref_with" => .optArefWith
  | "once" => .once
  | "defineclass" => .defineclass
  | "definemethod" => .definemethod
  | "definesmethod" => .definesmethod
  | "send" => .send
  | "sendforward" => .sendforward
  | "invokesuper" => .invokesuper
  | "invokesuperforward" => .invokesuperforward
  | "throw" => .throwInsn
  | "invokebuiltin" => .invokebuiltin
  | "opt_invokebuiltin_delegate" => .optInvokebuiltinDelegate
  | "opt_invokebuiltin_delegate_leave" => .optInvokebuiltinDelegateLeave
  | _ => .generic

inductive ArityClass where
  | fixed (pops pushes : Nat)
  | varPopToOne (extraPops : Nat)
  | pushToArrayVar
  | expandArrayVar
  | optReverseVar
  | dupnVar
  | setnVar
  | topnVar
  | adjuststackVar
  | generic
  deriving BEq, DecidableEq, Repr, Inhabited

def arityClassOf : InsnKind -> ArityClass
  | .jump | .nop | .definemethod => .fixed 0 0
  | .putobject | .getlocal | .putnil | .putself | .putstring
    | .duparray | .duphash | .optStrFreeze | .optAryFreeze | .optHashFreeze
    | .getinstancevariable | .getclassvariable | .checkkeyword
    | .getlocalWC0 | .getlocalWC1 | .putobjectInt2fix0 | .putobjectInt2fix1
    | .getblockparam | .getblockparamproxy | .getspecial
    | .optGetconstantPath | .getglobal | .putspecialobject | .definedivar
    | .putchilledstring | .optStrUminus | .once
    | .optInvokebuiltinDelegate | .optInvokebuiltinDelegateLeave => .fixed 0 1
  | .branchunless | .setlocal | .pop | .branchif | .branchnil
    | .setinstancevariable | .setclassvariable
    | .setlocalWC0 | .setlocalWC1 | .setblockparam | .setspecial
    | .setglobal | .optCaseDispatch | .definesmethod => .fixed 1 0
  | .leave | .optNot | .optNilP | .optLength | .optEmptyP
    | .intern | .optSize | .optSucc
    | .defined | .objtostring | .splatarray | .checktype
    | .optArefWith | .throwInsn => .fixed 1 1
  | .dup => .fixed 1 2
  | .setconstant => .fixed 2 0
  | .optPlus | .optMinus | .optMult | .optLt | .optDiv | .optMod
    | .optEq | .optNeq | .optLe | .optGt | .optGe | .optAref
    | .newrange | .optAnd | .optOr | .optLtlt
    | .getconstant | .anytostring | .pushtoarraykwsplat | .concatarray
    | .concattoarray | .checkmatch | .optRegexpmatch2 | .optAsetWith
    | .defineclass => .fixed 2 1
  | .swap | .splatkw => .fixed 2 2
  | .optAset => .fixed 3 1
  | .optSendWithoutBlock | .send | .sendforward
    | .invokesuper | .invokesuperforward => .varPopToOne 1
  | .newarray | .invokeblock | .newhash | .concatstrings | .toregexp
    | .optDuparraySend | .optNewarraySend | .invokebuiltin => .varPopToOne 0
  | .pushtoarray => .pushToArrayVar
  | .expandarray => .expandArrayVar
  | .optReverse => .optReverseVar
  | .dupn => .dupnVar
  | .setn => .setnVar
  | .topn => .topnVar
  | .adjuststack => .adjuststackVar
  | .generic => .generic

def hasEllipsis (xs : List String) : Bool :=
  xs.any (fun s => s == "...")

def isVariadicPops (d : InsnDef) : Bool :=
  hasEllipsis d.pops

def isVariadicPushes (d : InsnDef) : Bool :=
  hasEllipsis d.pushes

def effectivePopsByClass (ac : ArityClass) (d : InsnDef) (argCount : Nat) : Nat :=
  match ac with
  | .fixed _ _ => d.pops.length
  | .varPopToOne extra => argCount + extra
  | .pushToArrayVar => argCount + 1
  | .expandArrayVar => 1
  | .optReverseVar => argCount
  | .dupnVar => argCount
  | .setnVar => argCount + 1
  | .topnVar => argCount + 1
  | .adjuststackVar => argCount
  | .generic => d.pops.length

def effectivePushesByClass (ac : ArityClass) (d : InsnDef) (argCount : Nat) : Nat :=
  match ac with
  | .fixed _ _ => d.pushes.length
  | .varPopToOne _ => d.pushes.length
  | .pushToArrayVar => d.pushes.length
  | .expandArrayVar => argCount
  | .optReverseVar => argCount
  | .dupnVar => 2 * argCount
  | .setnVar => argCount + 1
  | .topnVar => argCount + 2
  | .adjuststackVar => 0
  | .generic => d.pushes.length

def effectivePops (d : InsnDef) (argCount : Nat) : Nat :=
  effectivePopsByClass (arityClassOf (classifyInsn d.name)) d argCount

def effectivePushes (d : InsnDef) (argCount : Nat) : Nat :=
  effectivePushesByClass (arityClassOf (classifyInsn d.name)) d argCount

def stackDelta (d : InsnDef) (argCount : Nat := 0) : Int :=
  (effectivePushes d argCount : Int) - (effectivePops d argCount : Int)

def isFixedArity (d : InsnDef) (popsLen pushesLen : Nat) : Bool :=
  d.pops.length == popsLen && d.pushes.length == pushesLen &&
    !isVariadicPops d && !isVariadicPushes d

def isValidArity (ac : ArityClass) (d : InsnDef) : Bool :=
  match ac with
  | .fixed p q => isFixedArity d p q
  | .varPopToOne _ =>
      d.pops == ["..."] && d.pushes.length == 1 && !isVariadicPushes d
  | .pushToArrayVar =>
      d.pops == ["VALUE ary", "..."] && d.pushes == ["VALUE ary"]
  | .expandArrayVar =>
      d.pops == ["VALUE ary"] && d.pushes == ["..."]
  | .optReverseVar | .dupnVar =>
      d.pops == ["..."] && d.pushes == ["..."]
  | .setnVar =>
      d.pops == ["...", "VALUE val"] && d.pushes == ["...", "VALUE val"]
  | .topnVar =>
      d.pops == ["..."] && d.pushes == ["...", "VALUE val"]
  | .adjuststackVar =>
      d.pops == ["..."] && d.pushes.length == 0
  | .generic => false

def isValidInsnDef (d : InsnDef) : Bool :=
  if hasUnmodeledCHelper d then false
  else isValidArity (arityClassOf (classifyInsn d.name)) d

def verifyParsedInsnDef (d : InsnDef) : InsnsDefVerdict :=
  if hasUnmodeledCHelper d then .unknown
  else if classifyInsn d.name == .generic then .unknown
  else if isValidInsnDef d then .proved else .refuted

def verifyTokens (tokens : List String) : InsnsDefVerdict :=
  match parseDefineInsn tokens with
  | .error _ => .refuted
  | .ok d => verifyParsedInsnDef d

-- 1:1 trace_<base> bijection definitions

def tracePrefixChars : List Char := ['t', 'r', 'a', 'c', 'e', '_']

def traceName (name : String) : String :=
  "trace_" ++ name

def stripTraceChars : List Char -> Option (List Char)
  | 't' :: 'r' :: 'a' :: 'c' :: 'e' :: '_' :: rest => some rest
  | _ => none

def stripTraceName (name : String) : Option String :=
  match stripTraceChars name.toList with
  | some rest => some (String.ofList rest)
  | none => none

def startsWithTrace (name : String) : Bool :=
  (stripTraceName name).isSome

def listContains (xs : List String) (s : String) : Bool :=
  xs.any (fun x => x == s)

def hasNoDuplicates : List String -> Bool
  | [] => true
  | x :: rest => !listContains rest x && hasNoDuplicates rest

theorem traceName_toList (s : String) :
    (traceName s).toList = 't' :: 'r' :: 'a' :: 'c' :: 'e' :: '_' :: s.toList := by
  simp [traceName, String.toList_append]

theorem stripTraceName_traceName (s : String) :
    stripTraceName (traceName s) = some s := by
  simp [stripTraceName, traceName_toList, stripTraceChars, String.ofList_toList]

theorem traceName_injective (s1 s2 : String) (h : traceName s1 = traceName s2) :
    s1 = s2 := by
  have h1 := congrArg stripTraceName h
  rw [stripTraceName_traceName, stripTraceName_traceName] at h1
  exact Option.some.inj h1

theorem startsWithTrace_traceName (s : String) :
    startsWithTrace (traceName s) = true := by
  simp [startsWithTrace, stripTraceName_traceName]

theorem listContains_map_traceName (xs : List String) (s : String) :
    listContains (xs.map traceName) (traceName s) = listContains xs s := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.map_cons, listContains, List.any_cons]
      by_cases h : x = s
      . subst h
        simp
      . have h1 : (x == s) = false := beq_false_of_ne h
        have h2 : (traceName x == traceName s) = false := by
          apply beq_false_of_ne
          intro heq
          exact h (traceName_injective x s heq)
        simp only [h1, h2, Bool.false_or]
        exact ih

theorem listContains_append (xs ys : List String) (s : String) :
    listContains (xs ++ ys) s = (listContains xs s || listContains ys s) := by
  simp [listContains, List.any_append]

theorem listContains_trace_false_of_not_trace (xs : List String) (s : String)
    (hs : startsWithTrace s = false) :
    listContains (xs.map traceName) s = false := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.map_cons, listContains, List.any_cons]
      have hne : Not (traceName x = s) := by
        intro heq
        rw [Eq.symm heq] at hs
        have ht := startsWithTrace_traceName x
        rw [ht] at hs
        cases hs
      have hbf : (traceName x == s) = false := beq_false_of_ne hne
      simp only [hbf, Bool.false_or]
      exact ih

theorem hasNoDuplicates_map_traceName (xs : List String) (h : hasNoDuplicates xs = true) :
    hasNoDuplicates (xs.map traceName) = true := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [hasNoDuplicates, Bool.and_eq_true, Bool.not_eq_true'] at h
      simp only [List.map_cons, hasNoDuplicates, Bool.and_eq_true, Bool.not_eq_true']
      exact And.intro
        (by rw [listContains_map_traceName]; exact h.1)
        (ih h.2)

theorem hasNoDuplicates_append_trace_aux (xs ys : List String)
    (hnodup : hasNoDuplicates xs = true)
    (hnotrace : xs.all (fun s => !startsWithTrace s) = true)
    (hy : hasNoDuplicates (ys.map traceName) = true) :
    hasNoDuplicates (xs ++ ys.map traceName) = true := by
  induction xs with
  | nil => simpa using hy
  | cons x rest ih =>
      simp only [hasNoDuplicates, Bool.and_eq_true, Bool.not_eq_true'] at hnodup
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hnotrace
      simp only [List.cons_append, hasNoDuplicates, Bool.and_eq_true, Bool.not_eq_true']
      refine And.intro ?_ (ih hnodup.2 hnotrace.2)
      rw [listContains_append, hnodup.1, listContains_trace_false_of_not_trace ys x hnotrace.1]
      rfl

theorem hasNoDuplicates_base_append_trace (xs : List String)
    (hnodup : hasNoDuplicates xs = true)
    (hnotrace : xs.all (fun s => !startsWithTrace s) = true) :
    hasNoDuplicates (xs ++ xs.map traceName) = true :=
  hasNoDuplicates_append_trace_aux xs xs hnodup hnotrace (hasNoDuplicates_map_traceName xs hnodup)

-- Value domain and operational semantics

inductive InsnVal where
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  | frozenStr (s : String)
  | chilledStr (s : String)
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
    | .str a, .chilledStr b => a == b
    | .frozenStr a, .str b => a == b
    | .frozenStr a, .frozenStr b => a == b
    | .frozenStr a, .chilledStr b => a == b
    | .chilledStr a, .str b => a == b
    | .chilledStr a, .frozenStr b => a == b
    | .chilledStr a, .chilledStr b => a == b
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

def natAssocLookup (entries : List (Prod Nat InsnVal)) (key : Nat) : Option InsnVal :=
  match entries with
  | [] => none
  | (k, v) :: rest => if k == key then some v else natAssocLookup rest key

def natAssocSet (entries : List (Prod Nat InsnVal)) (key : Nat) (val : InsnVal) :
    List (Prod Nat InsnVal) :=
  match entries with
  | [] => [(key, val)]
  | (k, v) :: rest =>
      if k == key then (k, val) :: rest
      else (k, v) :: natAssocSet rest key val

def caseTableLookup (entries : List (Prod InsnVal Nat)) (key : InsnVal) : Option Nat :=
  match entries with
  | [] => none
  | (k, target) :: rest => if valEq k key then some target else caseTableLookup rest key

def pairUp : List InsnVal -> List (Prod InsnVal InsnVal)
  | k :: v :: rest => (k, v) :: pairUp rest
  | _ => []

def joinStrings : List InsnVal -> Option String
  | [] => some ""
  | .str s :: rest => Option.map (fun tail => s ++ tail) (joinStrings rest)
  | .frozenStr s :: rest => Option.map (fun tail => s ++ tail) (joinStrings rest)
  | .chilledStr s :: rest => Option.map (fun tail => s ++ tail) (joinStrings rest)
  | _ :: _ => none

def valToString : InsnVal -> String
  | .str s => s
  | .frozenStr s => s
  | .chilledStr s => s
  | .int n => toString n
  | .bool true => "true"
  | .bool false => "false"
  | .nilVal => ""
  | .sym s => s
  | .re pat => pat
  | .rng lo hi excl => toString lo ++ (if excl then "..." else "..") ++ toString hi
  | .arr _ => "Array"
  | .frozenArr _ => "Array"
  | .hsh _ => "Hash"
  | .frozenHsh _ => "Hash"

def toSplatList : InsnVal -> List InsnVal
  | .arr xs => xs
  | .frozenArr xs => xs
  | v => [v]

def padOrTake (xs : List InsnVal) (n : Nat) : List InsnVal :=
  xs.take n ++ List.replicate (n - xs.length) InsnVal.nilVal

theorem padOrTake_length (xs : List InsnVal) (n : Nat) :
    (padOrTake xs n).length = n := by
  simp [padOrTake]
  omega

def expandList (xs : List InsnVal) (count : Nat) (splat : Bool) : List InsnVal :=
  if !splat then
    padOrTake xs count
  else
    match count with
    | 0 => []
    | k + 1 => padOrTake xs k ++ [InsnVal.arr (xs.drop k)]

theorem expandList_length (xs : List InsnVal) (count : Nat) (splat : Bool) :
    (expandList xs count splat).length = count := by
  cases splat with
  | false =>
      simp [expandList, padOrTake_length]
  | true =>
      cases count with
      | zero => rfl
      | succ k =>
          simp [expandList, padOrTake_length]

def specialObjectName : Nat -> String
  | 1 => "vmcore"
  | 2 => "cbase"
  | 3 => "const_base"
  | _ => "special"

def checkValType (tag : Nat) (v : InsnVal) : Bool :=
  match tag, v with
  | 1, .arr _ | 1, .frozenArr _ => true
  | 2, .hsh _ | 2, .frozenHsh _ => true
  | 3, .str _ | 3, .frozenStr _ | 3, .chilledStr _ => true
  | 4, .int _ => true
  | 5, .sym _ => true
  | _, _ => false

def isPrefixChars : List Char -> List Char -> Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, h :: hs => p == h && isPrefixChars ps hs

def findSublistIdx : List Char -> List Char -> Nat -> Option Nat
  | [], [], idx => some idx
  | [], _ :: _, idx => some idx
  | _ :: _, [], _ => none
  | p :: ps, h :: hs, idx =>
      if isPrefixChars (p :: ps) (h :: hs) then some idx
      else findSublistIdx (p :: ps) hs (idx + 1)

def regexpMatchIndex (pat hay : String) : Option Nat :=
  findSublistIdx pat.toList hay.toList 0

def valMatch (pattern target : InsnVal) : Bool :=
  match pattern, target with
  | .rng lo hi false, .int x => decide (lo <= x && x <= hi)
  | .rng lo hi true, .int x => decide (lo <= x && x < hi)
  | .re pat, .str s | .re pat, .frozenStr s | .re pat, .chilledStr s =>
      (regexpMatchIndex pat s).isSome
  | p, t => valEq p t

def minIntVals : List InsnVal -> Option Int
  | [] => none
  | [.int x] => some x
  | .int x :: rest =>
      match minIntVals rest with
      | some m => some (if x <= m then x else m)
      | none => none
  | _ => none

def maxIntVals : List InsnVal -> Option Int
  | [] => none
  | [.int x] => some x
  | .int x :: rest =>
      match maxIntVals rest with
      | some m => some (if x >= m then x else m)
      | none => none
  | _ => none

structure CallFrame where
  kind : String
  mid : String
  receiver : Option InsnVal
  args : List InsnVal
  returnPc : Nat
  deriving Repr, Inhabited

structure VmEnv where
  locals : List InsnVal := []
  outerLocals : List InsnVal := []
  ivars : List (Prod String InsnVal) := []
  cvars : List (Prod String InsnVal) := []
  consts : List (Prod String InsnVal) := []
  globals : List (Prod String InsnVal) := []
  specials : List (Prod Nat InsnVal) := []
  blockParam : InsnVal := InsnVal.nilVal
  onceCache : List (Prod Nat InsnVal) := []
  methods : List String := []
  smethods : List String := []
  classes : List String := []
  deriving Repr, Inhabited

structure InsnVmState where
  pc : Nat := 0
  stack : List InsnVal := []
  env : VmEnv := {}
  selfVal : InsnVal := InsnVal.sym "main"
  argVal : InsnVal := InsnVal.nilVal
  argStr : String := ""
  argArray : List InsnVal := []
  argHash : List (Prod InsnVal InsnVal) := []
  argSym : String := ""
  localIndex : Nat := 0
  localLevel : Nat := 0
  branchTarget : Nat := 0
  argCount : Nat := 0
  rangeExclusive : Bool := false
  kwBits : Nat := 0
  kwIndex : Nat := 0
  callMid : String := ""
  callResult : InsnVal := InsnVal.nilVal
  hasBlock : Bool := false
  blockResult : InsnVal := InsnVal.nilVal
  specialKey : Nat := 0
  specialObjType : Nat := 1
  expandSplat : Bool := false
  typeTag : Nat := 1
  caseTable : List (Prod InsnVal Nat) := []
  onceKey : Nat := 0
  throwState : Nat := 0
  builtinOpaque : Bool := false
  deriving Repr, Inhabited

inductive StepControl where
  | next (pc : Nat)
  | jump (target : Nat)
  | call (frame : CallFrame) (returnPc : Nat)
  | blockInvoke (frame : CallFrame) (returnPc : Nat)
  | throwCtrl (state : Nat) (obj : InsnVal)
  | ret
  deriving Repr, Inhabited

inductive StepResult where
  | ok (stack : List InsnVal) (env : VmEnv) (control : StepControl)
  | fault (msg : String)
  | unknown
  deriving Repr, Inhabited

def stepGetLocalAt (level idx : Nat) (st : InsnVmState) : StepResult :=
  if level == 0 then
    match st.env.locals[idx]? with
    | some v => .ok (v :: st.stack) st.env (.next (st.pc + 1))
    | none => .fault "local_out_of_range"
  else if level == 1 then
    match st.env.outerLocals[idx]? with
    | some v => .ok (v :: st.stack) st.env (.next (st.pc + 1))
    | none => .fault "local_out_of_range"
  else
    .fault "local_level_out_of_range"

def stepSetLocalAt (level idx : Nat) (st : InsnVmState) : StepResult :=
  match st.stack with
  | v :: rest =>
      if level == 0 then
        if idx < st.env.locals.length then
          .ok rest { st.env with locals := st.env.locals.set idx v } (.next (st.pc + 1))
        else
          .fault "local_out_of_range"
      else if level == 1 then
        if idx < st.env.outerLocals.length then
          .ok rest { st.env with outerLocals := st.env.outerLocals.set idx v } (.next (st.pc + 1))
        else
          .fault "local_out_of_range"
      else
        .fault "local_level_out_of_range"
  | [] => .fault "stack_underflow"

def stepSendKind (kindName : String) (st : InsnVmState) : StepResult :=
  if st.stack.length < st.argCount + 1 then
    .fault "stack_underflow"
  else
    let argsRev := st.stack.take st.argCount
    match st.stack.drop st.argCount with
    | recv :: rest =>
        let frame : CallFrame := {
          kind := kindName,
          mid := st.callMid,
          receiver := some recv,
          args := argsRev.reverse,
          returnPc := st.pc + 1
        }
        .ok (st.callResult :: rest) st.env (.call frame (st.pc + 1))
    | [] => .fault "stack_underflow"

def lowerByKind (k : InsnKind) (st : InsnVmState) : StepResult :=
  match k with
  -- Previous 60 opcodes
  | .optPlus =>
      match st.stack with
      | .int b :: .int a :: rest => .ok (.int (a + b) :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "type_error_or_underflow"
  | .putobject =>
      .ok (st.argVal :: st.stack) st.env (.next (st.pc + 1))
  | .getlocal =>
      stepGetLocalAt st.localLevel st.localIndex st
  | .branchunless =>
      match st.stack with
      | v :: rest =>
          .ok rest st.env (if isTruthy v then .next (st.pc + 1) else .jump st.branchTarget)
      | [] => .fault "stack_underflow"
  | .leave =>
      match st.stack with
      | v :: rest => .ok (v :: rest) st.env .ret
      | [] => .fault "stack_underflow"
  | .optMinus =>
      match st.stack with
      | .int b :: .int a :: rest => .ok (.int (a - b) :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "type_error_or_underflow"
  | .optMult =>
      match st.stack with
      | .int b :: .int a :: rest => .ok (.int (a * b) :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "type_error_or_underflow"
  | .optLt =>
      match st.stack with
      | .int b :: .int a :: rest =>
          .ok (.bool (decide (a < b)) :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "type_error_or_underflow"
  | .setlocal =>
      stepSetLocalAt st.localLevel st.localIndex st
  | .optSendWithoutBlock =>
      stepSendKind "method" st
  | .newarray =>
      if st.stack.length < st.argCount then .fault "stack_underflow"
      else
        let elems := (st.stack.take st.argCount).reverse
        .ok (.arr elems :: st.stack.drop st.argCount) st.env (.next (st.pc + 1))
  | .invokeblock =>
      if !st.hasBlock then .fault "no_block_given"
      else if st.stack.length < st.argCount then .fault "stack_underflow"
      else
        let args := (st.stack.take st.argCount).reverse
        let frame : CallFrame := {
          kind := "block", mid := "yield", receiver := none,
          args := args, returnPc := st.pc + 1
        }
        .ok (st.blockResult :: st.stack.drop st.argCount) st.env (.blockInvoke frame (st.pc + 1))
  | .optDiv =>
      match st.stack with
      | .int b :: .int a :: rest =>
          if b == 0 then .fault "zero_division"
          else .ok (.int (Int.fdiv a b) :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "type_error_or_underflow"
  | .optMod =>
      match st.stack with
      | .int b :: .int a :: rest =>
          if b == 0 then .fault "zero_division"
          else .ok (.int (Int.fmod a b) :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "type_error_or_underflow"
  | .optEq =>
      match st.stack with
      | b :: a :: rest => .ok (.bool (a == b) :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "stack_underflow"
  | .optNeq =>
      match st.stack with
      | b :: a :: rest => .ok (.bool (!(a == b)) :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "stack_underflow"
  | .optLe =>
      match st.stack with
      | .int b :: .int a :: rest =>
          .ok (.bool (decide (a <= b)) :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "type_error_or_underflow"
  | .optGt =>
      match st.stack with
      | .int b :: .int a :: rest =>
          .ok (.bool (decide (a > b)) :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "type_error_or_underflow"
  | .optGe =>
      match st.stack with
      | .int b :: .int a :: rest =>
          .ok (.bool (decide (a >= b)) :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "type_error_or_underflow"
  | .optNot =>
      match st.stack with
      | v :: rest => .ok (.bool (!isTruthy v) :: rest) st.env (.next (st.pc + 1))
      | [] => .fault "stack_underflow"
  | .optNilP =>
      match st.stack with
      | v :: rest => .ok (.bool (isNilVal v) :: rest) st.env (.next (st.pc + 1))
      | [] => .fault "stack_underflow"
  | .optAref =>
      match st.stack with
      | .int idx :: .arr elems :: rest | .int idx :: .frozenArr elems :: rest =>
          .ok (arrayAref elems idx :: rest) st.env (.next (st.pc + 1))
      | key :: .hsh pairs :: rest | key :: .frozenHsh pairs :: rest =>
          .ok (hashLookup pairs key :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "type_error_or_underflow"
  | .optLength | .optSize =>
      match st.stack with
      | .arr elems :: rest | .frozenArr elems :: rest =>
          .ok (.int (elems.length : Int) :: rest) st.env (.next (st.pc + 1))
      | .str s :: rest | .frozenStr s :: rest | .chilledStr s :: rest =>
          .ok (.int (s.length : Int) :: rest) st.env (.next (st.pc + 1))
      | .hsh pairs :: rest | .frozenHsh pairs :: rest =>
          .ok (.int (pairs.length : Int) :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "type_error_or_underflow"
  | .optEmptyP =>
      match st.stack with
      | .arr elems :: rest | .frozenArr elems :: rest =>
          .ok (.bool elems.isEmpty :: rest) st.env (.next (st.pc + 1))
      | .str s :: rest | .frozenStr s :: rest | .chilledStr s :: rest =>
          .ok (.bool s.isEmpty :: rest) st.env (.next (st.pc + 1))
      | .hsh pairs :: rest | .frozenHsh pairs :: rest =>
          .ok (.bool pairs.isEmpty :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "type_error_or_underflow"
  | .dup =>
      match st.stack with
      | v :: rest => .ok (v :: v :: rest) st.env (.next (st.pc + 1))
      | [] => .fault "stack_underflow"
  | .pop =>
      match st.stack with
      | _ :: rest => .ok rest st.env (.next (st.pc + 1))
      | [] => .fault "stack_underflow"
  | .swap =>
      match st.stack with
      | b :: a :: rest => .ok (a :: b :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "stack_underflow"
  | .branchif =>
      match st.stack with
      | v :: rest =>
          .ok rest st.env (if isTruthy v then .jump st.branchTarget else .next (st.pc + 1))
      | [] => .fault "stack_underflow"
  | .jump =>
      .ok st.stack st.env (.jump st.branchTarget)
  | .putnil =>
      .ok (.nilVal :: st.stack) st.env (.next (st.pc + 1))
  | .nop =>
      .ok st.stack st.env (.next (st.pc + 1))
  | .putself =>
      .ok (st.selfVal :: st.stack) st.env (.next (st.pc + 1))
  | .putstring =>
      .ok (.str st.argStr :: st.stack) st.env (.next (st.pc + 1))
  | .duparray =>
      .ok (.arr st.argArray :: st.stack) st.env (.next (st.pc + 1))
  | .duphash =>
      .ok (.hsh st.argHash :: st.stack) st.env (.next (st.pc + 1))
  | .newhash =>
      if st.argCount % 2 != 0 then .fault "odd_hash_arity"
      else if st.stack.length < st.argCount then .fault "stack_underflow"
      else
        let pairs := pairUp (st.stack.take st.argCount).reverse
        .ok (.hsh pairs :: st.stack.drop st.argCount) st.env (.next (st.pc + 1))
  | .newrange =>
      match st.stack with
      | .int hi :: .int lo :: rest =>
          .ok (.rng lo hi st.rangeExclusive :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "type_error_or_underflow"
  | .concatstrings =>
      if st.stack.length < st.argCount then .fault "stack_underflow"
      else
        match joinStrings (st.stack.take st.argCount).reverse with
        | some joined => .ok (.str joined :: st.stack.drop st.argCount) st.env (.next (st.pc + 1))
        | none => .fault "type_error"
  | .toregexp =>
      if st.stack.length < st.argCount then .fault "stack_underflow"
      else
        match joinStrings (st.stack.take st.argCount).reverse with
        | some pat => .ok (.re pat :: st.stack.drop st.argCount) st.env (.next (st.pc + 1))
        | none => .fault "type_error"
  | .intern =>
      match st.stack with
      | .str s :: rest | .frozenStr s :: rest | .chilledStr s :: rest =>
          .ok (.sym s :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "type_error_or_underflow"
  | .optAnd =>
      match st.stack with
      | .int b :: .int a :: rest =>
          .ok (.int (intBitAnd a b) :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "type_error_or_underflow"
  | .optOr =>
      match st.stack with
      | .int b :: .int a :: rest =>
          .ok (.int (intBitOr a b) :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "type_error_or_underflow"
  | .optSucc =>
      match st.stack with
      | .int a :: rest => .ok (.int (a + 1) :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "type_error_or_underflow"
  | .optAset =>
      match st.stack with
      | setVal :: .int idx :: .arr elems :: rest =>
          match arrayAset elems idx setVal with
          | some _ => .ok (setVal :: rest) st.env (.next (st.pc + 1))
          | none => .fault "index_out_of_range"
      | setVal :: _ :: .hsh _ :: rest =>
          .ok (setVal :: rest) st.env (.next (st.pc + 1))
      | _ :: _ :: .frozenArr _ :: _ => .fault "frozen_error"
      | _ :: _ :: .frozenHsh _ :: _ => .fault "frozen_error"
      | _ => .fault "type_error_or_underflow"
  | .optLtlt =>
      match st.stack with
      | obj :: .arr elems :: rest =>
          .ok (.arr (elems ++ [obj]) :: rest) st.env (.next (st.pc + 1))
      | .str s2 :: .str s1 :: rest | .frozenStr s2 :: .str s1 :: rest
        | .chilledStr s2 :: .str s1 :: rest =>
          .ok (.str (s1 ++ s2) :: rest) st.env (.next (st.pc + 1))
      | _ :: .frozenArr _ :: _ => .fault "frozen_error"
      | _ :: .frozenStr _ :: _ => .fault "frozen_error"
      | _ => .fault "type_error_or_underflow"
  | .optStrFreeze =>
      .ok (.frozenStr st.argStr :: st.stack) st.env (.next (st.pc + 1))
  | .optAryFreeze =>
      .ok (.frozenArr st.argArray :: st.stack) st.env (.next (st.pc + 1))
  | .optHashFreeze =>
      .ok (.frozenHsh st.argHash :: st.stack) st.env (.next (st.pc + 1))
  | .optReverse =>
      if st.stack.length < st.argCount then .fault "stack_underflow"
      else
        .ok ((st.stack.take st.argCount).reverse ++ st.stack.drop st.argCount)
          st.env (.next (st.pc + 1))
  | .dupn =>
      if st.stack.length < st.argCount then .fault "stack_underflow"
      else .ok (st.stack.take st.argCount ++ st.stack) st.env (.next (st.pc + 1))
  | .setn =>
      if st.stack.length < st.argCount + 1 then .fault "stack_underflow"
      else
        match st.stack with
        | v :: _ => .ok (st.stack.set st.argCount v) st.env (.next (st.pc + 1))
        | [] => .fault "stack_underflow"
  | .topn =>
      if st.stack.length < st.argCount + 1 then .fault "stack_underflow"
      else
        match st.stack[st.argCount]? with
        | some v => .ok (v :: st.stack) st.env (.next (st.pc + 1))
        | none => .fault "stack_underflow"
  | .adjuststack =>
      if st.stack.length < st.argCount then .fault "stack_underflow"
      else .ok (st.stack.drop st.argCount) st.env (.next (st.pc + 1))
  | .branchnil =>
      match st.stack with
      | v :: rest =>
          .ok rest st.env (if isNilVal v then .jump st.branchTarget else .next (st.pc + 1))
      | [] => .fault "stack_underflow"
  | .getinstancevariable =>
      let v := match assocLookup st.env.ivars st.argSym with
        | some found => found
        | none => .nilVal
      .ok (v :: st.stack) st.env (.next (st.pc + 1))
  | .setinstancevariable =>
      match st.stack with
      | v :: rest =>
          .ok rest { st.env with ivars := assocSet st.env.ivars st.argSym v } (.next (st.pc + 1))
      | [] => .fault "stack_underflow"
  | .getclassvariable =>
      match assocLookup st.env.cvars st.argSym with
      | some v => .ok (v :: st.stack) st.env (.next (st.pc + 1))
      | none => .fault "uninitialized_class_variable"
  | .setclassvariable =>
      match st.stack with
      | v :: rest =>
          .ok rest { st.env with cvars := assocSet st.env.cvars st.argSym v } (.next (st.pc + 1))
      | [] => .fault "stack_underflow"
  | .checkkeyword =>
      let specified : Bool := ((st.kwBits >>> st.kwIndex) &&& 1) == 1
      .ok (.bool specified :: st.stack) st.env (.next (st.pc + 1))
  -- Final 50 opcodes
  -- 1. Specialized locals/literals (6)
  | .getlocalWC0 => stepGetLocalAt 0 st.localIndex st
  | .getlocalWC1 => stepGetLocalAt 1 st.localIndex st
  | .setlocalWC0 => stepSetLocalAt 0 st.localIndex st
  | .setlocalWC1 => stepSetLocalAt 1 st.localIndex st
  | .putobjectInt2fix0 => .ok (.int 0 :: st.stack) st.env (.next (st.pc + 1))
  | .putobjectInt2fix1 => .ok (.int 1 :: st.stack) st.env (.next (st.pc + 1))
  -- 2. Block params, specials, constants, globals, defined? (13)
  | .getblockparam =>
      .ok (st.env.blockParam :: st.stack) st.env (.next (st.pc + 1))
  | .setblockparam =>
      match st.stack with
      | v :: rest => .ok rest { st.env with blockParam := v } (.next (st.pc + 1))
      | [] => .fault "stack_underflow"
  | .getblockparamproxy =>
      .ok (st.env.blockParam :: st.stack) st.env (.next (st.pc + 1))
  | .getspecial =>
      let v := match natAssocLookup st.env.specials st.specialKey with
        | some found => found
        | none => .nilVal
      .ok (v :: st.stack) st.env (.next (st.pc + 1))
  | .setspecial =>
      match st.stack with
      | v :: rest =>
          .ok rest { st.env with specials := natAssocSet st.env.specials st.specialKey v }
            (.next (st.pc + 1))
      | [] => .fault "stack_underflow"
  | .optGetconstantPath =>
      match assocLookup st.env.consts st.argSym with
      | some v => .ok (v :: st.stack) st.env (.next (st.pc + 1))
      | none => .fault "uninitialized_constant"
  | .getconstant =>
      match st.stack with
      | allowNil :: _ :: rest =>
          match assocLookup st.env.consts st.argSym with
          | some v => .ok (v :: rest) st.env (.next (st.pc + 1))
          | none =>
              if isTruthy allowNil then .ok (.nilVal :: rest) st.env (.next (st.pc + 1))
              else .fault "uninitialized_constant"
      | _ => .fault "stack_underflow"
  | .setconstant =>
      match st.stack with
      | _ :: val :: rest =>
          .ok rest { st.env with consts := assocSet st.env.consts st.argSym val }
            (.next (st.pc + 1))
      | _ => .fault "stack_underflow"
  | .getglobal =>
      let v := match assocLookup st.env.globals st.argSym with
        | some found => found
        | none => .nilVal
      .ok (v :: st.stack) st.env (.next (st.pc + 1))
  | .setglobal =>
      match st.stack with
      | v :: rest =>
          .ok rest { st.env with globals := assocSet st.env.globals st.argSym v }
            (.next (st.pc + 1))
      | [] => .fault "stack_underflow"
  | .putspecialobject =>
      .ok (.sym (specialObjectName st.specialObjType) :: st.stack) st.env (.next (st.pc + 1))
  | .defined =>
      match st.stack with
      | v :: rest =>
          let out := if isTruthy v then st.argVal else .nilVal
          .ok (out :: rest) st.env (.next (st.pc + 1))
      | [] => .fault "stack_underflow"
  | .definedivar =>
      let out := match assocLookup st.env.ivars st.argSym with
        | some _ => st.argVal
        | none => .nilVal
      .ok (out :: st.stack) st.env (.next (st.pc + 1))
  -- 3. String/array/splat/kw/pattern (14)
  | .putchilledstring =>
      .ok (.chilledStr st.argStr :: st.stack) st.env (.next (st.pc + 1))
  | .anytostring =>
      match st.stack with
      | .str s :: _ :: rest | .frozenStr s :: _ :: rest | .chilledStr s :: _ :: rest =>
          .ok (.str s :: rest) st.env (.next (st.pc + 1))
      | _ :: val :: rest =>
          .ok (.str (valToString val) :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "stack_underflow"
  | .objtostring =>
      match st.stack with
      | recv :: rest => .ok (.str (valToString recv) :: rest) st.env (.next (st.pc + 1))
      | [] => .fault "stack_underflow"
  | .optStrUminus =>
      .ok (.frozenStr st.argStr :: st.stack) st.env (.next (st.pc + 1))
  | .pushtoarraykwsplat =>
      match st.stack with
      | .hsh pairs :: .arr elems :: rest | .frozenHsh pairs :: .arr elems :: rest =>
          let updated := if pairs.isEmpty then elems else elems ++ [.hsh pairs]
          .ok (.arr updated :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "type_error_or_underflow"
  | .expandarray =>
      match st.stack with
      | v :: rest =>
          let expanded := expandList (toSplatList v) st.argCount st.expandSplat
          .ok (expanded ++ rest) st.env (.next (st.pc + 1))
      | [] => .fault "stack_underflow"
  | .concatarray =>
      match st.stack with
      | ary2 :: ary1 :: rest =>
          .ok (.arr (toSplatList ary1 ++ toSplatList ary2) :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "stack_underflow"
  | .concattoarray =>
      match st.stack with
      | ary2 :: .arr elems :: rest =>
          .ok (.arr (elems ++ toSplatList ary2) :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "type_error_or_underflow"
  | .pushtoarray =>
      if st.stack.length < st.argCount + 1 then .fault "stack_underflow"
      else
        let pushed := (st.stack.take st.argCount).reverse
        match st.stack.drop st.argCount with
        | .arr elems :: rest =>
            .ok (.arr (elems ++ pushed) :: rest) st.env (.next (st.pc + 1))
        | _ => .fault "type_error_or_underflow"
  | .splatarray =>
      match st.stack with
      | v :: rest => .ok (.arr (toSplatList v) :: rest) st.env (.next (st.pc + 1))
      | [] => .fault "stack_underflow"
  | .splatkw =>
      match st.stack with
      | .hsh pairs :: ary :: rest =>
          .ok (.hsh pairs :: ary :: rest) st.env (.next (st.pc + 1))
      | .frozenHsh pairs :: ary :: rest =>
          .ok (.frozenHsh pairs :: ary :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "type_error_or_underflow"
  | .checkmatch =>
      match st.stack with
      | pat :: target :: rest =>
          .ok (.bool (valMatch pat target) :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "stack_underflow"
  | .checktype =>
      match st.stack with
      | v :: rest =>
          .ok (.bool (checkValType st.typeTag v) :: rest) st.env (.next (st.pc + 1))
      | [] => .fault "stack_underflow"
  | .optRegexpmatch2 =>
      match st.stack with
      | .str s :: .re pat :: rest | .frozenStr s :: .re pat :: rest
        | .chilledStr s :: .re pat :: rest
        | .re pat :: .str s :: rest | .re pat :: .frozenStr s :: rest
        | .re pat :: .chilledStr s :: rest =>
          let out := match regexpMatchIndex pat s with
            | some idx => .int (idx : Int)
            | none => .nilVal
          .ok (out :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "type_error_or_underflow"
  -- 4. Optimized aref/aset/array/case/once (6)
  | .optDuparraySend =>
      if st.stack.length < st.argCount then .fault "stack_underflow"
      else
        let args := (st.stack.take st.argCount).reverse
        let rest := st.stack.drop st.argCount
        let res :=
          if st.callMid == "include?" then
            match args with
            | [needle] => .bool (st.argArray.any (valEq needle))
            | _ => st.callResult
          else
            st.callResult
        .ok (res :: rest) st.env (.next (st.pc + 1))
  | .optNewarraySend =>
      if st.stack.length < st.argCount then .fault "stack_underflow"
      else
        let elems := (st.stack.take st.argCount).reverse
        let rest := st.stack.drop st.argCount
        let res :=
          if st.callMid == "min" then
            match minIntVals elems with
            | some m => .int m
            | none => st.callResult
          else if st.callMid == "max" then
            match maxIntVals elems with
            | some m => .int m
            | none => st.callResult
          else
            st.callResult
        .ok (res :: rest) st.env (.next (st.pc + 1))
  | .optCaseDispatch =>
      match st.stack with
      | key :: rest =>
          let target := match caseTableLookup st.caseTable key with
            | some dst => dst
            | none => st.branchTarget
          .ok rest st.env (.jump target)
      | [] => .fault "stack_underflow"
  | .optAsetWith =>
      match st.stack with
      | val :: .hsh _ :: rest =>
          .ok (val :: rest) st.env (.next (st.pc + 1))
      | _ :: .frozenHsh _ :: _ => .fault "frozen_error"
      | _ => .fault "type_error_or_underflow"
  | .optArefWith =>
      match st.stack with
      | .hsh pairs :: rest | .frozenHsh pairs :: rest =>
          .ok (hashLookup pairs (.str st.argStr) :: rest) st.env (.next (st.pc + 1))
      | _ => .fault "type_error_or_underflow"
  | .once =>
      match natAssocLookup st.env.onceCache st.onceKey with
      | some cached => .ok (cached :: st.stack) st.env (.next (st.pc + 1))
      | none =>
          .ok (st.argVal :: st.stack)
            { st.env with onceCache := natAssocSet st.env.onceCache st.onceKey st.argVal }
            (.next (st.pc + 1))
  -- 5. Class/method/send/super/throw/builtin (11)
  | .defineclass =>
      match st.stack with
      | _ :: _ :: rest =>
          .ok (st.callResult :: rest)
            { st.env with classes := st.env.classes ++ [st.argSym] }
            (.next (st.pc + 1))
      | _ => .fault "stack_underflow"
  | .definemethod =>
      .ok st.stack { st.env with methods := st.env.methods ++ [st.argSym] } (.next (st.pc + 1))
  | .definesmethod =>
      match st.stack with
      | _ :: rest =>
          .ok rest { st.env with smethods := st.env.smethods ++ [st.argSym] } (.next (st.pc + 1))
      | [] => .fault "stack_underflow"
  | .send => stepSendKind "method_with_block" st
  | .sendforward => stepSendKind "method_forward" st
  | .invokesuper => stepSendKind "super" st
  | .invokesuperforward => stepSendKind "super_forward" st
  | .throwInsn =>
      match st.stack with
      | obj :: rest => .ok (obj :: rest) st.env (.throwCtrl st.throwState obj)
      | [] => .fault "stack_underflow"
  | .invokebuiltin =>
      if st.builtinOpaque then .unknown
      else if st.stack.length < st.argCount then .fault "stack_underflow"
      else .ok (st.callResult :: st.stack.drop st.argCount) st.env (.next (st.pc + 1))
  | .optInvokebuiltinDelegate =>
      if st.builtinOpaque then .unknown
      else .ok (st.callResult :: st.stack) st.env (.next (st.pc + 1))
  | .optInvokebuiltinDelegateLeave =>
      if st.builtinOpaque then .unknown
      else .ok (st.callResult :: st.stack) st.env .ret
  | .generic => .unknown

def lowerParsedInsn (d : InsnDef) (st : InsnVmState) : StepResult :=
  if hasUnmodeledCHelper d then .unknown
  else lowerByKind (classifyInsn d.name) st

-- Helper to build authentic DEFINE_INSN token lists + InsnDef entries cleanly
def mkInsnPair (name : String) (operands pops pushes body : List String)
    (opToks popToks pushToks : List String) : Prod (List String) InsnDef :=
  let toks :=
    ["DEFINE_INSN", name, "("] ++ opToks ++ [")", "("] ++ popToks ++
      [")", "=>", "("] ++ pushToks ++ [")", "{"] ++ body ++ ["}"]
  let defn : InsnDef := {
    name := name,
    operands := operands,
    pops := pops,
    pushes := pushes,
    body := InsnBodyAst.tokens body
  }
  (toks, defn)

-- Previous 60 authentic CRuby 3.4.13 DEFINE_INSN pairs
def optPlusPair := mkInsnPair "opt_plus" ["CALL_DATA cd"] ["VALUE recv", "VALUE obj"] ["VALUE val"]
  ["val", "=", "vm_opt_plus", "(", "recv", ",", "obj", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "recv", ",", "VALUE", "obj"] ["VALUE", "val"]
def putobjectPair := mkInsnPair "putobject" ["VALUE val"] [] ["VALUE val"]
  ["PUSH", "(", "val", ")", ";"]
  ["VALUE", "val"] [] ["VALUE", "val"]
def getlocalPair := mkInsnPair "getlocal" ["lindex_t idx", "rb_num_t level"] [] ["VALUE val"]
  ["val", "=", "rb_vm_getlocal", "(", "idx", ",", "level", ")", ";"]
  ["lindex_t", "idx", ",", "rb_num_t", "level"] [] ["VALUE", "val"]
def branchunlessPair := mkInsnPair "branchunless" ["OFFSET dst"] ["VALUE val"] []
  ["if", "(", "!", "RTEST", "(", "val", ")", ")", "{", "JUMP", "(", "dst", ")", ";", "}"]
  ["OFFSET", "dst"] ["VALUE", "val"] []
def leavePair := mkInsnPair "leave" [] ["VALUE val"] ["VALUE val"]
  ["return", "val", ";"]
  [] ["VALUE", "val"] ["VALUE", "val"]
def optMinusPair := mkInsnPair "opt_minus" ["CALL_DATA cd"] ["VALUE recv", "VALUE obj"] ["VALUE val"]
  ["val", "=", "vm_opt_minus", "(", "recv", ",", "obj", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "recv", ",", "VALUE", "obj"] ["VALUE", "val"]
def optMultPair := mkInsnPair "opt_mult" ["CALL_DATA cd"] ["VALUE recv", "VALUE obj"] ["VALUE val"]
  ["val", "=", "vm_opt_mult", "(", "recv", ",", "obj", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "recv", ",", "VALUE", "obj"] ["VALUE", "val"]
def optLtPair := mkInsnPair "opt_lt" ["CALL_DATA cd"] ["VALUE recv", "VALUE obj"] ["VALUE val"]
  ["val", "=", "vm_opt_lt", "(", "recv", ",", "obj", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "recv", ",", "VALUE", "obj"] ["VALUE", "val"]
def setlocalPair := mkInsnPair "setlocal" ["lindex_t idx", "rb_num_t level"] ["VALUE val"] []
  ["rb_vm_setlocal", "(", "idx", ",", "level", ",", "val", ")", ";"]
  ["lindex_t", "idx", ",", "rb_num_t", "level"] ["VALUE", "val"] []
def optSendWithoutBlockPair := mkInsnPair "opt_send_without_block" ["CALL_DATA cd"] ["..."] ["VALUE val"]
  ["val", "=", "vm_sendish", "(", "ec", ",", "cfp", ",", "cd", ")", ";"]
  ["CALL_DATA", "cd"] ["..."] ["VALUE", "val"]
def newarrayPair := mkInsnPair "newarray" ["rb_num_t num"] ["..."] ["VALUE val"]
  ["val", "=", "rb_ec_ary_new_from_values", "(", "ec", ",", "num", ",", "STACK_ADDR_FROM_TOP", "(", "num", ")", ")", ";"]
  ["rb_num_t", "num"] ["..."] ["VALUE", "val"]
def invokeblockPair := mkInsnPair "invokeblock" ["CALL_DATA cd"] ["..."] ["VALUE val"]
  ["val", "=", "vm_invoke_block", "(", "ec", ",", "cfp", ",", "cd", ")", ";"]
  ["CALL_DATA", "cd"] ["..."] ["VALUE", "val"]
def optDivPair := mkInsnPair "opt_div" ["CALL_DATA cd"] ["VALUE recv", "VALUE obj"] ["VALUE val"]
  ["val", "=", "vm_opt_div", "(", "recv", ",", "obj", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "recv", ",", "VALUE", "obj"] ["VALUE", "val"]
def optModPair := mkInsnPair "opt_mod" ["CALL_DATA cd"] ["VALUE recv", "VALUE obj"] ["VALUE val"]
  ["val", "=", "vm_opt_mod", "(", "recv", ",", "obj", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "recv", ",", "VALUE", "obj"] ["VALUE", "val"]
def optEqPair := mkInsnPair "opt_eq" ["CALL_DATA cd"] ["VALUE recv", "VALUE obj"] ["VALUE val"]
  ["val", "=", "opt_eq_func", "(", "recv", ",", "obj", ",", "cd", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "recv", ",", "VALUE", "obj"] ["VALUE", "val"]
def optNeqPair := mkInsnPair "opt_neq" ["CALL_DATA cd_eq", "CALL_DATA cd"] ["VALUE recv", "VALUE obj"] ["VALUE val"]
  ["val", "=", "vm_opt_neq", "(", "cd_eq", ",", "cd", ",", "recv", ",", "obj", ")", ";"]
  ["CALL_DATA", "cd_eq", ",", "CALL_DATA", "cd"] ["VALUE", "recv", ",", "VALUE", "obj"] ["VALUE", "val"]
def optLePair := mkInsnPair "opt_le" ["CALL_DATA cd"] ["VALUE recv", "VALUE obj"] ["VALUE val"]
  ["val", "=", "vm_opt_le", "(", "recv", ",", "obj", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "recv", ",", "VALUE", "obj"] ["VALUE", "val"]
def optGtPair := mkInsnPair "opt_gt" ["CALL_DATA cd"] ["VALUE recv", "VALUE obj"] ["VALUE val"]
  ["val", "=", "vm_opt_gt", "(", "recv", ",", "obj", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "recv", ",", "VALUE", "obj"] ["VALUE", "val"]
def optGePair := mkInsnPair "opt_ge" ["CALL_DATA cd"] ["VALUE recv", "VALUE obj"] ["VALUE val"]
  ["val", "=", "vm_opt_ge", "(", "recv", ",", "obj", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "recv", ",", "VALUE", "obj"] ["VALUE", "val"]
def optNotPair := mkInsnPair "opt_not" ["CALL_DATA cd"] ["VALUE recv"] ["VALUE val"]
  ["val", "=", "vm_opt_not", "(", "cd", ",", "recv", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "recv"] ["VALUE", "val"]
def optNilPPair := mkInsnPair "opt_nil_p" ["CALL_DATA cd"] ["VALUE recv"] ["VALUE val"]
  ["val", "=", "vm_opt_nil_p", "(", "cd", ",", "recv", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "recv"] ["VALUE", "val"]
def optArefPair := mkInsnPair "opt_aref" ["CALL_DATA cd"] ["VALUE recv", "VALUE obj"] ["VALUE val"]
  ["val", "=", "vm_opt_aref", "(", "recv", ",", "obj", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "recv", ",", "VALUE", "obj"] ["VALUE", "val"]
def optLengthPair := mkInsnPair "opt_length" ["CALL_DATA cd"] ["VALUE recv"] ["VALUE val"]
  ["val", "=", "vm_opt_length", "(", "recv", ",", "cd", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "recv"] ["VALUE", "val"]
def optEmptyPPair := mkInsnPair "opt_empty_p" ["CALL_DATA cd"] ["VALUE recv"] ["VALUE val"]
  ["val", "=", "vm_opt_empty_p", "(", "recv", ",", "cd", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "recv"] ["VALUE", "val"]
def dupPair := mkInsnPair "dup" [] ["VALUE val"] ["VALUE val1", "VALUE val2"]
  ["val1", "=", "val2", "=", "val", ";"]
  [] ["VALUE", "val"] ["VALUE", "val1", ",", "VALUE", "val2"]
def popPair := mkInsnPair "pop" [] ["VALUE val"] []
  ["(", "void", ")", "val", ";"]
  [] ["VALUE", "val"] []
def swapPair := mkInsnPair "swap" [] ["VALUE val", "VALUE obj"] ["VALUE obj", "VALUE val"]
  []
  [] ["VALUE", "val", ",", "VALUE", "obj"] ["VALUE", "obj", ",", "VALUE", "val"]
def branchifPair := mkInsnPair "branchif" ["OFFSET dst"] ["VALUE val"] []
  ["if", "(", "RTEST", "(", "val", ")", ")", "{", "JUMP", "(", "dst", ")", ";", "}"]
  ["OFFSET", "dst"] ["VALUE", "val"] []
def jumpPair := mkInsnPair "jump" ["OFFSET dst"] [] []
  ["JUMP", "(", "dst", ")", ";"]
  ["OFFSET", "dst"] [] []
def putnilPair := mkInsnPair "putnil" [] [] ["VALUE val"]
  ["val", "=", "Qnil", ";"]
  [] [] ["VALUE", "val"]
def nopPair := mkInsnPair "nop" [] [] []
  []
  [] [] []
def putselfPair := mkInsnPair "putself" [] [] ["VALUE val"]
  ["val", "=", "GET_SELF", "(", ")", ";"]
  [] [] ["VALUE", "val"]
def putstringPair := mkInsnPair "putstring" ["VALUE str"] [] ["VALUE val"]
  ["val", "=", "rb_str_resurrect", "(", "str", ")", ";"]
  ["VALUE", "str"] [] ["VALUE", "val"]
def duparrayPair := mkInsnPair "duparray" ["VALUE ary"] [] ["VALUE val"]
  ["val", "=", "rb_ary_resurrect", "(", "ary", ")", ";"]
  ["VALUE", "ary"] [] ["VALUE", "val"]
def duphashPair := mkInsnPair "duphash" ["VALUE hash"] [] ["VALUE val"]
  ["val", "=", "rb_hash_resurrect", "(", "hash", ")", ";"]
  ["VALUE", "hash"] [] ["VALUE", "val"]
def newhashPair := mkInsnPair "newhash" ["rb_num_t num"] ["..."] ["VALUE val"]
  ["val", "=", "vm_newhash", "(", "num", ",", "STACK_ADDR_FROM_TOP", "(", "num", ")", ")", ";"]
  ["rb_num_t", "num"] ["..."] ["VALUE", "val"]
def newrangePair := mkInsnPair "newrange" ["rb_num_t flag"] ["VALUE low", "VALUE high"] ["VALUE val"]
  ["val", "=", "rb_range_new", "(", "low", ",", "high", ",", "flag", ")", ";"]
  ["rb_num_t", "flag"] ["VALUE", "low", ",", "VALUE", "high"] ["VALUE", "val"]
def concatstringsPair := mkInsnPair "concatstrings" ["rb_num_t num"] ["..."] ["VALUE val"]
  ["val", "=", "rb_str_concat_literals", "(", "num", ",", "STACK_ADDR_FROM_TOP", "(", "num", ")", ")", ";"]
  ["rb_num_t", "num"] ["..."] ["VALUE", "val"]
def toregexpPair := mkInsnPair "toregexp" ["rb_num_t opt", "rb_num_t cnt"] ["..."] ["VALUE val"]
  ["val", "=", "vm_toregexp", "(", "opt", ",", "cnt", ",", "STACK_ADDR_FROM_TOP", "(", "cnt", ")", ")", ";"]
  ["rb_num_t", "opt", ",", "rb_num_t", "cnt"] ["..."] ["VALUE", "val"]
def internPair := mkInsnPair "intern" [] ["VALUE str"] ["VALUE val"]
  ["val", "=", "rb_str_intern", "(", "str", ")", ";"]
  [] ["VALUE", "str"] ["VALUE", "val"]
def optAndPair := mkInsnPair "opt_and" ["CALL_DATA cd"] ["VALUE recv", "VALUE obj"] ["VALUE val"]
  ["val", "=", "vm_opt_and", "(", "recv", ",", "obj", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "recv", ",", "VALUE", "obj"] ["VALUE", "val"]
def optOrPair := mkInsnPair "opt_or" ["CALL_DATA cd"] ["VALUE recv", "VALUE obj"] ["VALUE val"]
  ["val", "=", "vm_opt_or", "(", "recv", ",", "obj", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "recv", ",", "VALUE", "obj"] ["VALUE", "val"]
def optSizePair := mkInsnPair "opt_size" ["CALL_DATA cd"] ["VALUE recv"] ["VALUE val"]
  ["val", "=", "vm_opt_size", "(", "recv", ",", "cd", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "recv"] ["VALUE", "val"]
def optSuccPair := mkInsnPair "opt_succ" ["CALL_DATA cd"] ["VALUE recv"] ["VALUE val"]
  ["val", "=", "vm_opt_succ", "(", "recv", ",", "cd", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "recv"] ["VALUE", "val"]
def optAsetPair := mkInsnPair "opt_aset" ["CALL_DATA cd"] ["VALUE recv", "VALUE obj", "VALUE set"] ["VALUE val"]
  ["val", "=", "vm_opt_aset", "(", "recv", ",", "obj", ",", "set", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "recv", ",", "VALUE", "obj", ",", "VALUE", "set"] ["VALUE", "val"]
def optLtltPair := mkInsnPair "opt_ltlt" ["CALL_DATA cd"] ["VALUE recv", "VALUE obj"] ["VALUE val"]
  ["val", "=", "vm_opt_ltlt", "(", "recv", ",", "obj", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "recv", ",", "VALUE", "obj"] ["VALUE", "val"]
def optStrFreezePair := mkInsnPair "opt_str_freeze" ["VALUE str", "CALL_DATA cd"] [] ["VALUE val"]
  ["val", "=", "vm_opt_str_freeze", "(", "str", ",", "cd", ")", ";"]
  ["VALUE", "str", ",", "CALL_DATA", "cd"] [] ["VALUE", "val"]
def optAryFreezePair := mkInsnPair "opt_ary_freeze" ["VALUE ary", "CALL_DATA cd"] [] ["VALUE val"]
  ["val", "=", "vm_opt_ary_freeze", "(", "ary", ",", "cd", ")", ";"]
  ["VALUE", "ary", ",", "CALL_DATA", "cd"] [] ["VALUE", "val"]
def optHashFreezePair := mkInsnPair "opt_hash_freeze" ["VALUE hash", "CALL_DATA cd"] [] ["VALUE val"]
  ["val", "=", "vm_opt_hash_freeze", "(", "hash", ",", "cd", ")", ";"]
  ["VALUE", "hash", ",", "CALL_DATA", "cd"] [] ["VALUE", "val"]
def optReversePair := mkInsnPair "opt_reverse" ["rb_num_t n"] ["..."] ["..."]
  ["vm_opt_reverse", "(", "n", ",", "STACK_ADDR_FROM_TOP", "(", "n", ")", ")", ";"]
  ["rb_num_t", "n"] ["..."] ["..."]
def dupnPair := mkInsnPair "dupn" ["rb_num_t n"] ["..."] ["..."]
  ["vm_dupn", "(", "n", ",", "STACK_ADDR_FROM_TOP", "(", "n", ")", ")", ";"]
  ["rb_num_t", "n"] ["..."] ["..."]
def setnPair := mkInsnPair "setn" ["rb_num_t n"] ["...", "VALUE val"] ["...", "VALUE val"]
  ["TOPN", "(", "n", ")", "=", "val", ";"]
  ["rb_num_t", "n"] ["...", ",", "VALUE", "val"] ["...", ",", "VALUE", "val"]
def topnPair := mkInsnPair "topn" ["rb_num_t n"] ["..."] ["...", "VALUE val"]
  ["val", "=", "TOPN", "(", "n", ")", ";"]
  ["rb_num_t", "n"] ["..."] ["...", ",", "VALUE", "val"]
def adjuststackPair := mkInsnPair "adjuststack" ["rb_num_t n"] ["..."] []
  ["DEC_SP", "(", "n", ")", ";"]
  ["rb_num_t", "n"] ["..."] []
def branchnilPair := mkInsnPair "branchnil" ["OFFSET dst"] ["VALUE val"] []
  ["if", "(", "NIL_P", "(", "val", ")", ")", "{", "JUMP", "(", "dst", ")", ";", "}"]
  ["OFFSET", "dst"] ["VALUE", "val"] []
def getinstancevariablePair := mkInsnPair "getinstancevariable" ["ID id", "IVC ic"] [] ["VALUE val"]
  ["val", "=", "vm_getivar", "(", "GET_SELF", "(", ")", ",", "id", ",", "ic", ")", ";"]
  ["ID", "id", ",", "IVC", "ic"] [] ["VALUE", "val"]
def setinstancevariablePair := mkInsnPair "setinstancevariable" ["ID id", "IVC ic"] ["VALUE val"] []
  ["vm_setivar", "(", "GET_SELF", "(", ")", ",", "id", ",", "val", ",", "ic", ")", ";"]
  ["ID", "id", ",", "IVC", "ic"] ["VALUE", "val"] []
def getclassvariablePair := mkInsnPair "getclassvariable" ["ID id", "ICVARC ic"] [] ["VALUE val"]
  ["val", "=", "vm_get_cvar_base", "(", "id", ",", "ic", ")", ";"]
  ["ID", "id", ",", "ICVARC", "ic"] [] ["VALUE", "val"]
def setclassvariablePair := mkInsnPair "setclassvariable" ["ID id", "ICVARC ic"] ["VALUE val"] []
  ["vm_set_cvar_base", "(", "id", ",", "val", ",", "ic", ")", ";"]
  ["ID", "id", ",", "ICVARC", "ic"] ["VALUE", "val"] []
def checkkeywordPair := mkInsnPair "checkkeyword" ["lindex_t kw_bits_index", "lindex_t keyword_index"] [] ["VALUE ret"]
  ["ret", "=", "vm_check_keyword", "(", "kw_bits_index", ",", "keyword_index", ")", ";"]
  ["lindex_t", "kw_bits_index", ",", "lindex_t", "keyword_index"] [] ["VALUE", "ret"]

-- Final 50 authentic CRuby 3.4.13 DEFINE_INSN pairs
-- 1. Specialized locals/literals (6)
def getlocalWC0Pair := mkInsnPair "getlocal_WC_0" ["lindex_t idx"] [] ["VALUE val"]
  ["val", "=", "rb_vm_getlocal", "(", "idx", ",", "0", ")", ";"]
  ["lindex_t", "idx"] [] ["VALUE", "val"]
def getlocalWC1Pair := mkInsnPair "getlocal_WC_1" ["lindex_t idx"] [] ["VALUE val"]
  ["val", "=", "rb_vm_getlocal", "(", "idx", ",", "1", ")", ";"]
  ["lindex_t", "idx"] [] ["VALUE", "val"]
def setlocalWC0Pair := mkInsnPair "setlocal_WC_0" ["lindex_t idx"] ["VALUE val"] []
  ["rb_vm_setlocal", "(", "idx", ",", "0", ",", "val", ")", ";"]
  ["lindex_t", "idx"] ["VALUE", "val"] []
def setlocalWC1Pair := mkInsnPair "setlocal_WC_1" ["lindex_t idx"] ["VALUE val"] []
  ["rb_vm_setlocal", "(", "idx", ",", "1", ",", "val", ")", ";"]
  ["lindex_t", "idx"] ["VALUE", "val"] []
def putobjectInt2fix0Pair := mkInsnPair "putobject_INT2FIX_0_" [] [] ["VALUE val"]
  ["val", "=", "INT2FIX", "(", "0", ")", ";"]
  [] [] ["VALUE", "val"]
def putobjectInt2fix1Pair := mkInsnPair "putobject_INT2FIX_1_" [] [] ["VALUE val"]
  ["val", "=", "INT2FIX", "(", "1", ")", ";"]
  [] [] ["VALUE", "val"]

-- 2. Block params, specials, constants, globals, defined? (13)
def getblockparamPair := mkInsnPair "getblockparam" ["lindex_t idx", "rb_num_t level"] [] ["VALUE val"]
  ["val", "=", "vm_get_block_param", "(", "idx", ",", "level", ")", ";"]
  ["lindex_t", "idx", ",", "rb_num_t", "level"] [] ["VALUE", "val"]
def setblockparamPair := mkInsnPair "setblockparam" ["lindex_t idx", "rb_num_t level"] ["VALUE val"] []
  ["vm_set_block_param", "(", "idx", ",", "level", ",", "val", ")", ";"]
  ["lindex_t", "idx", ",", "rb_num_t", "level"] ["VALUE", "val"] []
def getblockparamproxyPair := mkInsnPair "getblockparamproxy" ["lindex_t idx", "rb_num_t level"] [] ["VALUE val"]
  ["val", "=", "vm_get_block_param_proxy", "(", "idx", ",", "level", ")", ";"]
  ["lindex_t", "idx", ",", "rb_num_t", "level"] [] ["VALUE", "val"]
def getspecialPair := mkInsnPair "getspecial" ["rb_num_t key", "rb_num_t type"] [] ["VALUE val"]
  ["val", "=", "vm_getspecial", "(", "ec", ",", "key", ",", "type", ")", ";"]
  ["rb_num_t", "key", ",", "rb_num_t", "type"] [] ["VALUE", "val"]
def setspecialPair := mkInsnPair "setspecial" ["rb_num_t key"] ["VALUE obj"] []
  ["vm_setspecial", "(", "ec", ",", "key", ",", "obj", ")", ";"]
  ["rb_num_t", "key"] ["VALUE", "obj"] []
def optGetconstantPathPair := mkInsnPair "opt_getconstant_path" ["IC ic"] [] ["VALUE val"]
  ["val", "=", "vm_opt_getconstant_path", "(", "ec", ",", "ic", ")", ";"]
  ["IC", "ic"] [] ["VALUE", "val"]
def getconstantPair := mkInsnPair "getconstant" ["ID id"] ["VALUE klass", "VALUE allow_nil"] ["VALUE val"]
  ["val", "=", "vm_get_ev_const", "(", "ec", ",", "klass", ",", "id", ",", "allow_nil", ")", ";"]
  ["ID", "id"] ["VALUE", "klass", ",", "VALUE", "allow_nil"] ["VALUE", "val"]
def setconstantPair := mkInsnPair "setconstant" ["ID id"] ["VALUE val", "VALUE cbase"] []
  ["vm_check_if_namespace", "(", "cbase", ")", ";", "rb_const_set", "(", "cbase", ",", "id", ",", "val", ")", ";"]
  ["ID", "id"] ["VALUE", "val", ",", "VALUE", "cbase"] []
def getglobalPair := mkInsnPair "getglobal" ["GENTRY entry"] [] ["VALUE val"]
  ["val", "=", "rb_gvar_get", "(", "entry", ")", ";"]
  ["GENTRY", "entry"] [] ["VALUE", "val"]
def setglobalPair := mkInsnPair "setglobal" ["GENTRY entry"] ["VALUE val"] []
  ["rb_gvar_set", "(", "entry", ",", "val", ")", ";"]
  ["GENTRY", "entry"] ["VALUE", "val"] []
def putspecialobjectPair := mkInsnPair "putspecialobject" ["rb_num_t value_type"] [] ["VALUE val"]
  ["val", "=", "vm_putspecialobject", "(", "ec", ",", "value_type", ")", ";"]
  ["rb_num_t", "value_type"] [] ["VALUE", "val"]
def definedPair := mkInsnPair "defined" ["rb_num_t op_type", "VALUE obj", "VALUE pushval"] ["VALUE v"] ["VALUE val"]
  ["val", "=", "vm_defined", "(", "ec", ",", "op_type", ",", "obj", ",", "v", ")", "?", "pushval", ":", "Qnil", ";"]
  ["rb_num_t", "op_type", ",", "VALUE", "obj", ",", "VALUE", "pushval"] ["VALUE", "v"] ["VALUE", "val"]
def definedivarPair := mkInsnPair "definedivar" ["ID id", "IVC ic", "VALUE pushval"] [] ["VALUE val"]
  ["val", "=", "vm_defined_ivar", "(", "GET_SELF", "(", ")", ",", "id", ",", "ic", ")", "?", "pushval", ":", "Qnil", ";"]
  ["ID", "id", ",", "IVC", "ic", ",", "VALUE", "pushval"] [] ["VALUE", "val"]

-- 3. String/array/splat/kw/pattern (14)
def putchilledstringPair := mkInsnPair "putchilledstring" ["VALUE str"] [] ["VALUE val"]
  ["val", "=", "rb_str_resurrect_chilled", "(", "str", ")", ";"]
  ["VALUE", "str"] [] ["VALUE", "val"]
def anytostringPair := mkInsnPair "anytostring" [] ["VALUE val", "VALUE str"] ["VALUE val"]
  ["val", "=", "rb_obj_as_string_result", "(", "str", ",", "val", ")", ";"]
  [] ["VALUE", "val", ",", "VALUE", "str"] ["VALUE", "val"]
def objtostringPair := mkInsnPair "objtostring" ["CALL_DATA cd"] ["VALUE recv"] ["VALUE val"]
  ["val", "=", "vm_objtostring", "(", "recv", ",", "cd", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "recv"] ["VALUE", "val"]
def optStrUminusPair := mkInsnPair "opt_str_uminus" ["VALUE str", "CALL_DATA cd"] [] ["VALUE val"]
  ["val", "=", "vm_opt_str_uminus", "(", "str", ",", "cd", ")", ";"]
  ["VALUE", "str", ",", "CALL_DATA", "cd"] [] ["VALUE", "val"]
def pushtoarraykwsplatPair := mkInsnPair "pushtoarraykwsplat" [] ["VALUE ary", "VALUE kw"] ["VALUE ary"]
  ["ary", "=", "vm_push_to_array_kwsplat", "(", "ary", ",", "kw", ")", ";"]
  [] ["VALUE", "ary", ",", "VALUE", "kw"] ["VALUE", "ary"]
def expandarrayPair := mkInsnPair "expandarray" ["rb_num_t num", "rb_num_t flag"] ["VALUE ary"] ["..."]
  ["vm_expandarray", "(", "GET_SP", "(", ")", ",", "ary", ",", "num", ",", "flag", ")", ";"]
  ["rb_num_t", "num", ",", "rb_num_t", "flag"] ["VALUE", "ary"] ["..."]
def concatarrayPair := mkInsnPair "concatarray" [] ["VALUE ary1", "VALUE ary2"] ["VALUE ary"]
  ["ary", "=", "vm_concat_array", "(", "ary1", ",", "ary2", ")", ";"]
  [] ["VALUE", "ary1", ",", "VALUE", "ary2"] ["VALUE", "ary"]
def concattoarrayPair := mkInsnPair "concattoarray" [] ["VALUE ary1", "VALUE ary2"] ["VALUE ary"]
  ["ary", "=", "vm_concat_to_array", "(", "ary1", ",", "ary2", ")", ";"]
  [] ["VALUE", "ary1", ",", "VALUE", "ary2"] ["VALUE", "ary"]
def pushtoarrayPair := mkInsnPair "pushtoarray" ["rb_num_t num"] ["VALUE ary", "..."] ["VALUE ary"]
  ["ary", "=", "rb_ary_cat", "(", "ary", ",", "STACK_ADDR_FROM_TOP", "(", "num", ")", ",", "num", ")", ";"]
  ["rb_num_t", "num"] ["VALUE", "ary", ",", "..."] ["VALUE", "ary"]
def splatarrayPair := mkInsnPair "splatarray" ["VALUE flag"] ["VALUE ary"] ["VALUE obj"]
  ["obj", "=", "vm_splat_array", "(", "flag", ",", "ary", ")", ";"]
  ["VALUE", "flag"] ["VALUE", "ary"] ["VALUE", "obj"]
def splatkwPair := mkInsnPair "splatkw" [] ["VALUE ary", "VALUE kw"] ["VALUE ary", "VALUE kw"]
  ["vm_splat_kw", "(", "ary", ",", "kw", ")", ";"]
  [] ["VALUE", "ary", ",", "VALUE", "kw"] ["VALUE", "ary", ",", "VALUE", "kw"]
def checkmatchPair := mkInsnPair "checkmatch" ["rb_num_t flag"] ["VALUE target", "VALUE pattern"] ["VALUE result"]
  ["result", "=", "vm_check_match", "(", "ec", ",", "target", ",", "pattern", ",", "flag", ")", ";"]
  ["rb_num_t", "flag"] ["VALUE", "target", ",", "VALUE", "pattern"] ["VALUE", "result"]
def checktypePair := mkInsnPair "checktype" ["rb_num_t type"] ["VALUE val"] ["VALUE ret"]
  ["ret", "=", "RBOOL", "(", "TYPE", "(", "val", ")", "==", "type", ")", ";"]
  ["rb_num_t", "type"] ["VALUE", "val"] ["VALUE", "ret"]
def optRegexpmatch2Pair := mkInsnPair "opt_regexpmatch2" ["CALL_DATA cd"] ["VALUE obj2", "VALUE obj1"] ["VALUE val"]
  ["val", "=", "vm_opt_regexpmatch2", "(", "obj2", ",", "obj1", ",", "cd", ")", ";"]
  ["CALL_DATA", "cd"] ["VALUE", "obj2", ",", "VALUE", "obj1"] ["VALUE", "val"]

-- 4. Optimized aref/aset/array/case/once (6)
def optDuparraySendPair := mkInsnPair "opt_duparray_send" ["VALUE ary", "ID id", "rb_num_t argc"] ["..."] ["VALUE val"]
  ["val", "=", "vm_opt_duparray_send", "(", "ary", ",", "id", ",", "argc", ")", ";"]
  ["VALUE", "ary", ",", "ID", "id", ",", "rb_num_t", "argc"] ["..."] ["VALUE", "val"]
def optNewarraySendPair := mkInsnPair "opt_newarray_send" ["rb_num_t num", "rb_num_t method"] ["..."] ["VALUE val"]
  ["val", "=", "vm_opt_newarray_send", "(", "num", ",", "method", ")", ";"]
  ["rb_num_t", "num", ",", "rb_num_t", "method"] ["..."] ["VALUE", "val"]
def optCaseDispatchPair := mkInsnPair "opt_case_dispatch" ["CDHASH hash", "OFFSET else_offset"] ["VALUE key"] []
  ["vm_case_dispatch", "(", "hash", ",", "else_offset", ",", "key", ")", ";"]
  ["CDHASH", "hash", ",", "OFFSET", "else_offset"] ["VALUE", "key"] []
def optAsetWithPair := mkInsnPair "opt_aset_with" ["VALUE key", "CALL_DATA cd"] ["VALUE recv", "VALUE val"] ["VALUE val"]
  ["val", "=", "vm_opt_aset_with", "(", "recv", ",", "key", ",", "val", ",", "cd", ")", ";"]
  ["VALUE", "key", ",", "CALL_DATA", "cd"] ["VALUE", "recv", ",", "VALUE", "val"] ["VALUE", "val"]
def optArefWithPair := mkInsnPair "opt_aref_with" ["VALUE key", "CALL_DATA cd"] ["VALUE recv"] ["VALUE val"]
  ["val", "=", "vm_opt_aref_with", "(", "recv", ",", "key", ",", "cd", ")", ";"]
  ["VALUE", "key", ",", "CALL_DATA", "cd"] ["VALUE", "recv"] ["VALUE", "val"]
def oncePair := mkInsnPair "once" ["ISEQ iseq", "ISE is_entries"] [] ["VALUE val"]
  ["val", "=", "vm_once_dispatch", "(", "ec", ",", "iseq", ",", "is_entries", ")", ";"]
  ["ISEQ", "iseq", ",", "ISE", "is_entries"] [] ["VALUE", "val"]

-- 5. Class/method/send/super/throw/builtin (11)
def defineclassPair := mkInsnPair "defineclass" ["ID id", "ISEQ class_iseq", "rb_num_t flags"] ["VALUE cbase", "VALUE super"] ["VALUE val"]
  ["val", "=", "vm_define_class", "(", "ec", ",", "id", ",", "cbase", ",", "super", ",", "class_iseq", ",", "flags", ")", ";"]
  ["ID", "id", ",", "ISEQ", "class_iseq", ",", "rb_num_t", "flags"] ["VALUE", "cbase", ",", "VALUE", "super"] ["VALUE", "val"]
def definemethodPair := mkInsnPair "definemethod" ["ID id", "ISEQ iseq"] [] []
  ["vm_define_method", "(", "ec", ",", "Qnil", ",", "id", ",", "iseq", ",", "FALSE", ")", ";"]
  ["ID", "id", ",", "ISEQ", "iseq"] [] []
def definesmethodPair := mkInsnPair "definesmethod" ["ID id", "ISEQ iseq"] ["VALUE obj"] []
  ["vm_define_method", "(", "ec", ",", "obj", ",", "id", ",", "iseq", ",", "TRUE", ")", ";"]
  ["ID", "id", ",", "ISEQ", "iseq"] ["VALUE", "obj"] []
def sendPair := mkInsnPair "send" ["CALL_DATA cd", "ISEQ blockiseq"] ["..."] ["VALUE val"]
  ["val", "=", "vm_sendish", "(", "ec", ",", "cfp", ",", "cd", ",", "blockiseq", ")", ";"]
  ["CALL_DATA", "cd", ",", "ISEQ", "blockiseq"] ["..."] ["VALUE", "val"]
def sendforwardPair := mkInsnPair "sendforward" ["CALL_DATA cd", "ISEQ blockiseq"] ["..."] ["VALUE val"]
  ["val", "=", "vm_sendish_forward", "(", "ec", ",", "cfp", ",", "cd", ",", "blockiseq", ")", ";"]
  ["CALL_DATA", "cd", ",", "ISEQ", "blockiseq"] ["..."] ["VALUE", "val"]
def invokesuperPair := mkInsnPair "invokesuper" ["CALL_DATA cd", "ISEQ blockiseq"] ["..."] ["VALUE val"]
  ["val", "=", "vm_invoke_super", "(", "ec", ",", "cfp", ",", "cd", ",", "blockiseq", ")", ";"]
  ["CALL_DATA", "cd", ",", "ISEQ", "blockiseq"] ["..."] ["VALUE", "val"]
def invokesuperforwardPair := mkInsnPair "invokesuperforward" ["CALL_DATA cd", "ISEQ blockiseq"] ["..."] ["VALUE val"]
  ["val", "=", "vm_invoke_super_forward", "(", "ec", ",", "cfp", ",", "cd", ",", "blockiseq", ")", ";"]
  ["CALL_DATA", "cd", ",", "ISEQ", "blockiseq"] ["..."] ["VALUE", "val"]
def throwPair := mkInsnPair "throw" ["rb_num_t throw_state"] ["VALUE throwobj"] ["VALUE val"]
  ["val", "=", "vm_throw", "(", "ec", ",", "cfp", ",", "throw_state", ",", "throwobj", ")", ";"]
  ["rb_num_t", "throw_state"] ["VALUE", "throwobj"] ["VALUE", "val"]
def invokebuiltinPair := mkInsnPair "invokebuiltin" ["RB_BUILTIN bf"] ["..."] ["VALUE val"]
  ["val", "=", "vm_invoke_builtin", "(", "ec", ",", "cfp", ",", "bf", ")", ";"]
  ["RB_BUILTIN", "bf"] ["..."] ["VALUE", "val"]
def optInvokebuiltinDelegatePair := mkInsnPair "opt_invokebuiltin_delegate" ["RB_BUILTIN bf", "rb_num_t index"] [] ["VALUE val"]
  ["val", "=", "vm_invoke_builtin_delegate", "(", "ec", ",", "cfp", ",", "bf", ",", "index", ")", ";"]
  ["RB_BUILTIN", "bf", ",", "rb_num_t", "index"] [] ["VALUE", "val"]
def optInvokebuiltinDelegateLeavePair := mkInsnPair "opt_invokebuiltin_delegate_leave" ["RB_BUILTIN bf", "rb_num_t index"] [] ["VALUE val"]
  ["val", "=", "vm_invoke_builtin_delegate_leave", "(", "ec", ",", "cfp", ",", "bf", ",", "index", ")", ";"]
  ["RB_BUILTIN", "bf", ",", "rb_num_t", "index"] [] ["VALUE", "val"]

-- Complete 110-entry authentic CRuby 3.4.13 base instruction catalog
def all110Catalog : List (Prod (List String) InsnDef) :=
  [ optPlusPair, putobjectPair, getlocalPair, branchunlessPair, leavePair,
    optMinusPair, optMultPair, optLtPair, setlocalPair, optSendWithoutBlockPair,
    newarrayPair, invokeblockPair, optDivPair, optModPair, optEqPair,
    optNeqPair, optLePair, optGtPair, optGePair, optNotPair,
    optNilPPair, optArefPair, optLengthPair, optEmptyPPair, dupPair,
    popPair, swapPair, branchifPair, jumpPair, putnilPair,
    nopPair, putselfPair, putstringPair, duparrayPair, duphashPair,
    newhashPair, newrangePair, concatstringsPair, toregexpPair, internPair,
    optAndPair, optOrPair, optSizePair, optSuccPair, optAsetPair,
    optLtltPair, optStrFreezePair, optAryFreezePair, optHashFreezePair, optReversePair,
    dupnPair, setnPair, topnPair, adjuststackPair, branchnilPair,
    getinstancevariablePair, setinstancevariablePair, getclassvariablePair, setclassvariablePair, checkkeywordPair,
    getlocalWC0Pair, getlocalWC1Pair, setlocalWC0Pair, setlocalWC1Pair,
    putobjectInt2fix0Pair, putobjectInt2fix1Pair,
    getblockparamPair, setblockparamPair, getblockparamproxyPair,
    getspecialPair, setspecialPair, optGetconstantPathPair, getconstantPair, setconstantPair,
    getglobalPair, setglobalPair, putspecialobjectPair, definedPair, definedivarPair,
    putchilledstringPair, anytostringPair, objtostringPair, optStrUminusPair,
    pushtoarraykwsplatPair, expandarrayPair, concatarrayPair, concattoarrayPair,
    pushtoarrayPair, splatarrayPair, splatkwPair, checkmatchPair, checktypePair, optRegexpmatch2Pair,
    optDuparraySendPair, optNewarraySendPair, optCaseDispatchPair,
    optAsetWithPair, optArefWithPair, oncePair,
    defineclassPair, definemethodPair, definesmethodPair,
    sendPair, sendforwardPair, invokesuperPair, invokesuperforwardPair,
    throwPair, invokebuiltinPair, optInvokebuiltinDelegatePair, optInvokebuiltinDelegateLeavePair ]

def all110BaseNames : List String :=
  all110Catalog.map (fun p => p.2.name)

def all110TraceNames : List String :=
  all110BaseNames.map traceName

def all220InstructionNames : List String :=
  all110BaseNames ++ all110TraceNames

def checkCatalogEntry (p : Prod (List String) InsnDef) : Bool :=
  match parseDefineInsn p.1 with
  | .ok d => d == p.2 && verifyParsedInsnDef d == .proved
  | .error _ => false

def allCatalogValid : Bool :=
  all110Catalog.all checkCatalogEntry

-- Counterexample & fail-closed witnesses

def badArityPushtoarrayPair := mkInsnPair "pushtoarray" ["rb_num_t num"] ["VALUE ary"] ["VALUE ary"]
  ["ary", "=", "rb_ary_cat", "(", "ary", ",", "num", ")", ";"]
  ["rb_num_t", "num"] ["VALUE", "ary"] ["VALUE", "ary"]

def badArityExpandarrayPair := mkInsnPair "expandarray" ["rb_num_t num", "rb_num_t flag"] ["VALUE ary"] ["VALUE out"]
  ["vm_expandarray", "(", "ary", ",", "num", ",", "flag", ")", ";"]
  ["rb_num_t", "num", ",", "rb_num_t", "flag"] ["VALUE", "ary"] ["VALUE", "out"]

def unmodeledVmLockPair := mkInsnPair "nop" [] [] []
  ["RB_VM_LOCK_ENTER", "(", ")", ";"]
  [] [] []

def unmodeledCheckIntsPair := mkInsnPair "jump" ["OFFSET dst"] [] []
  ["rb_vm_check_ints", "(", "ec", ")", ";", "JUMP", "(", "dst", ")", ";"]
  ["OFFSET", "dst"] [] []

def unmodeledVmExecCorePair := mkInsnPair "send" ["CALL_DATA cd", "ISEQ blockiseq"] ["..."] ["VALUE val"]
  ["val", "=", "vm_exec_core", "(", "ec", ",", "initial", ")", ";"]
  ["CALL_DATA", "cd", ",", "ISEQ", "blockiseq"] ["..."] ["VALUE", "val"]

def unmodeledCustomInsnPair := mkInsnPair "custom_unmodeled_insn" ["VALUE x"] ["VALUE a"] ["VALUE b"]
  ["b", "=", "a", ";"]
  ["VALUE", "x"] ["VALUE", "a"] ["VALUE", "b"]

-- Helper lemmas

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

theorem natAssocLookup_natAssocSet_same (entries : List (Prod Nat InsnVal)) (key : Nat) (val : InsnVal) :
    natAssocLookup (natAssocSet entries key val) key = some val := by
  induction entries with
  | nil => simp [natAssocSet, natAssocLookup]
  | cons hd tl ih =>
      cases hd with
      | mk k v =>
          by_cases hk : k = key
          . subst hk
            simp [natAssocSet, natAssocLookup]
          . have hbeq : (k == key) = false := beq_false_of_ne hk
            simp [natAssocSet, natAssocLookup, hbeq, ih]

-- Theorem 1: 110/110 base instructions complete, parsed, distinct, and 220/220 trace_* bijection

theorem all_110_base_insns_distinct_and_complete :
    And (all110BaseNames.length = 110)
    (And (all110TraceNames.length = 110)
    (And (all220InstructionNames.length = 220)
    (And (allCatalogValid = true)
    (And (hasNoDuplicates all110BaseNames = true)
    (And (hasNoDuplicates all220InstructionNames = true)
    (And (forall (s : String), stripTraceName (traceName s) = some s)
    (And (forall (s1 s2 : String), traceName s1 = traceName s2 -> s1 = s2)
         (all110TraceNames.map stripTraceName = all110BaseNames.map some)))))))) := by
  have hnodup110 : hasNoDuplicates all110BaseNames = true := by decide
  have hnotrace : all110BaseNames.all (fun s => !startsWithTrace s) = true := by decide
  have hnodup220 : hasNoDuplicates all220InstructionNames = true :=
    hasNoDuplicates_base_append_trace all110BaseNames hnodup110 hnotrace
  have hmap : all110TraceNames.map stripTraceName = all110BaseNames.map some := by
    simp [all110TraceNames, List.map_map, Function.comp, stripTraceName_traceName]
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro (by decide)
    (And.intro hnodup110 (And.intro hnodup220
    (And.intro stripTraceName_traceName (And.intro traceName_injective hmap)))))))

-- Modular stack-delta helper lemmas for fast compilation of Theorem 2

theorem stepGetLocalAt_stack_len (level idx : Nat) (st : InsnVmState)
    (newStack : List InsnVal) (newEnv : VmEnv) (ctrl : StepControl)
    (h : stepGetLocalAt level idx st = StepResult.ok newStack newEnv ctrl) :
    newStack.length = st.stack.length + 1 := by
  unfold stepGetLocalAt at h
  split at h
  . split at h <;> cases h; simp
  . split at h
    . split at h <;> cases h; simp
    . cases h

theorem stepSetLocalAt_stack_len (level idx : Nat) (st : InsnVmState)
    (newStack : List InsnVal) (newEnv : VmEnv) (ctrl : StepControl)
    (h : stepSetLocalAt level idx st = StepResult.ok newStack newEnv ctrl) :
    st.stack.length = newStack.length + 1 := by
  unfold stepSetLocalAt at h
  cases hst : st.stack with
  | nil => simp [hst] at h
  | cons v rest =>
      simp [hst] at h
      split at h
      . split at h <;> cases h; simp
      . split at h
        . split at h <;> cases h; simp
        . cases h

theorem stepSendKind_stack_len (kindName : String) (st : InsnVmState)
    (newStack : List InsnVal) (newEnv : VmEnv) (ctrl : StepControl)
    (hlen : st.stack.length >= st.argCount + 1)
    (h : stepSendKind kindName st = StepResult.ok newStack newEnv ctrl) :
    (newStack.length : Int) = (st.stack.length : Int) + (1 - (st.argCount + 1 : Int)) := by
  unfold stepSendKind at h
  have hnot : Not (st.stack.length < st.argCount + 1) := by omega
  simp [hnot] at h
  cases hdrop : st.stack.drop st.argCount with
  | nil =>
      have hdl : (st.stack.drop st.argCount).length = st.stack.length - st.argCount :=
        List.length_drop
      rw [hdrop] at hdl
      simp at hdl
      omega
  | cons recv rest =>
      simp [hdrop] at h
      have hns := h.1; subst hns
      have hdl : (st.stack.drop st.argCount).length = st.stack.length - st.argCount :=
        List.length_drop
      rw [hdrop] at hdl
      simp at hdl
      simp
      omega

theorem arity_fixed_delta (d : InsnDef) (p q argCount : Nat)
    (hac : arityClassOf (classifyInsn d.name) = ArityClass.fixed p q)
    (hval : isValidArity (ArityClass.fixed p q) d = true) :
    stackDelta d argCount = (q : Int) - (p : Int) := by
  simp [isValidArity, isFixedArity] at hval
  simp [stackDelta, effectivePops, effectivePushes, hac, effectivePopsByClass, effectivePushesByClass,
    hval.1.1.1, hval.1.1.2]

theorem arity_varPopToOne_delta (d : InsnDef) (extra argCount : Nat)
    (hac : arityClassOf (classifyInsn d.name) = ArityClass.varPopToOne extra)
    (hval : isValidArity (ArityClass.varPopToOne extra) d = true) :
    stackDelta d argCount = (1 : Int) - ((argCount + extra : Nat) : Int) := by
  simp [isValidArity] at hval
  simp [stackDelta, effectivePops, effectivePushes, hac, effectivePopsByClass, effectivePushesByClass,
    hval.1.2]

-- Helper: lowerByKind stack-length invariant by ArityClass
theorem lowerByKind_stack_delta (k : InsnKind) (d : InsnDef) (st : InsnVmState)
    (newStack : List InsnVal) (newEnv : VmEnv) (ctrl : StepControl)
    (hk : classifyInsn d.name = k)
    (hval : isValidArity (arityClassOf k) d = true)
    (hlen : st.stack.length >= effectivePopsByClass (arityClassOf k) d st.argCount)
    (hrun : lowerByKind k st = StepResult.ok newStack newEnv ctrl) :
    (newStack.length : Int) = (st.stack.length : Int) + stackDelta d st.argCount := by
  cases k with
  -- (0, 0) fixed
  | jump | nop | definemethod =>
      have hd := arity_fixed_delta d 0 0 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      cases hrun
      omega
  -- (0, 1) direct push
  | putobject | putnil | putself | putstring | duparray | duphash
    | optStrFreeze | optAryFreeze | optHashFreeze | getinstancevariable | checkkeyword
    | putobjectInt2fix0 | putobjectInt2fix1 | getblockparam | getblockparamproxy
    | getspecial | getglobal | putspecialobject | definedivar
    | putchilledstring | optStrUminus =>
      have hd := arity_fixed_delta d 0 1 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      cases hrun
      simp
  -- (0, 1) getlocal / WC_0 / WC_1
  | getlocal | getlocalWC0 | getlocalWC1 =>
      have hd := arity_fixed_delta d 0 1 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      have hlen1 := stepGetLocalAt_stack_len _ _ st newStack newEnv ctrl hrun
      omega
  -- (0, 1) lookup or fault
  | getclassvariable | optGetconstantPath =>
      have hd := arity_fixed_delta d 0 1 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      split at hrun <;> cases hrun
      simp
  -- (0, 1) once
  | once =>
      have hd := arity_fixed_delta d 0 1 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      split at hrun <;> cases hrun <;> simp
  -- (0, 1) builtin delegates
  | optInvokebuiltinDelegate | optInvokebuiltinDelegateLeave =>
      have hd := arity_fixed_delta d 0 1 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      split at hrun <;> cases hrun
      simp
  -- (1, 0) pop / setivar / setcvar / setblockparam / setspecial / setglobal / definesmethod / branches / case_dispatch
  | pop | setinstancevariable | setclassvariable | setblockparam | setspecial
    | setglobal | definesmethod | branchunless | branchif | branchnil | optCaseDispatch =>
      have hd := arity_fixed_delta d 1 0 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      cases hst : st.stack with
      | nil => simp [hst] at hrun
      | cons v rest =>
          simp [hst] at hrun
          have hns := hrun.1; subst hns
          simp; omega
  -- (1, 0) setlocal / WC_0 / WC_1
  | setlocal | setlocalWC0 | setlocalWC1 =>
      have hd := arity_fixed_delta d 1 0 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      have hlen1 := stepSetLocalAt_stack_len _ _ st newStack newEnv ctrl hrun
      omega
  -- (1, 1) leave / optNot / optNilP / defined / objtostring / splatarray / checktype / throwInsn
  | leave | optNot | optNilP | defined | objtostring | splatarray | checktype | throwInsn =>
      have hd := arity_fixed_delta d 1 1 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      cases hst : st.stack with
      | nil => simp [hst] at hrun
      | cons v rest =>
          simp [hst] at hrun
          have hns := hrun.1; subst hns
          simp
  -- (1, 1) typed unary
  | intern | optSucc | optLength | optSize | optEmptyP | optArefWith =>
      have hd := arity_fixed_delta d 1 1 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      cases hst : st.stack with
      | nil => simp [hst] at hrun
      | cons v rest =>
          cases v <;> simp [hst] at hrun
          all_goals
            have hns := hrun.1; subst hns
            simp
  -- (1, 2) dup
  | dup =>
      have hd := arity_fixed_delta d 1 2 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      cases hst : st.stack with
      | nil => simp [hst] at hrun
      | cons v rest =>
          simp [hst] at hrun
          have hns := hrun.1; subst hns
          simp
  -- (2, 0) setconstant
  | setconstant =>
      have hd := arity_fixed_delta d 2 0 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      cases hst : st.stack with
      | nil => simp [hst] at hrun
      | cons v1 s1 =>
          cases hs1 : s1 with
          | nil => simp [hst, hs1] at hrun
          | cons v2 rest =>
              simp [hst, hs1] at hrun
              have hns := hrun.1; subst hns
              simp; omega
  -- (2, 1) untyped binary
  | optEq | optNeq | concatarray | checkmatch | defineclass =>
      have hd := arity_fixed_delta d 2 1 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      cases hst : st.stack with
      | nil => simp [hst] at hrun
      | cons v1 s1 =>
          cases hs1 : s1 with
          | nil => simp [hst, hs1] at hrun
          | cons v2 rest =>
              simp [hst, hs1] at hrun
              have hns := hrun.1; subst hns
              simp; omega
  -- (2, 1) getconstant
  | getconstant =>
      have hd := arity_fixed_delta d 2 1 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      cases hst : st.stack with
      | nil => simp [hst] at hrun
      | cons v1 s1 =>
          cases hs1 : s1 with
          | nil => simp [hst, hs1] at hrun
          | cons v2 rest =>
              simp [hst, hs1] at hrun
              split at hrun
              . cases hrun; simp; omega
              . split at hrun <;> cases hrun; simp; omega
  -- (2, 1) anytostring
  | anytostring =>
      have hd := arity_fixed_delta d 2 1 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      cases hst : st.stack with
      | nil => simp [hst] at hrun
      | cons v1 s1 =>
          cases hs1 : s1 with
          | nil => simp [hst, hs1] at hrun
          | cons v2 rest =>
              cases v1 <;> simp [hst, hs1] at hrun <;> (have hns := hrun.1; subst hns; simp; omega)
  -- (2, 1) int-int binary
  | optPlus | optMinus | optMult | optLt | optLe | optGt | optGe
    | newrange | optAnd | optOr =>
      have hd := arity_fixed_delta d 2 1 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      cases hst : st.stack with
      | nil => simp [hst] at hrun
      | cons v1 s1 =>
          cases hs1 : s1 with
          | nil => simp [hst, hs1] at hrun
          | cons v2 rest =>
              cases v1 with
              | int _ =>
                  cases v2 with
                  | int _ => simp [hst, hs1] at hrun; have hns := hrun.1; subst hns; simp; omega
                  | _ => simp [hst, hs1] at hrun
              | _ => simp [hst, hs1] at hrun
  -- (2, 1) div/mod
  | optDiv | optMod =>
      have hd := arity_fixed_delta d 2 1 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      cases hst : st.stack with
      | nil => simp [hst] at hrun
      | cons v1 s1 =>
          cases hs1 : s1 with
          | nil => simp [hst, hs1] at hrun
          | cons v2 rest =>
              cases v1 with
              | int _ =>
                  cases v2 with
                  | int _ =>
                      simp [hst, hs1] at hrun
                      split at hrun <;> cases hrun; simp; omega
                  | _ => simp [hst, hs1] at hrun
              | _ => simp [hst, hs1] at hrun
  -- (2, 1) optAref
  | optAref =>
      have hd := arity_fixed_delta d 2 1 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      cases hst : st.stack with
      | nil => simp [hst] at hrun
      | cons v1 s1 =>
          cases hs1 : s1 with
          | nil => simp [hst, hs1] at hrun
          | cons v2 rest =>
              cases v2 with
              | arr _ | frozenArr _ =>
                  cases v1 with
                  | int _ => simp [hst, hs1] at hrun; have hns := hrun.1; subst hns; simp; omega
                  | _ => simp [hst, hs1] at hrun
              | hsh _ | frozenHsh _ =>
                  simp [hst, hs1] at hrun; have hns := hrun.1; subst hns; simp; omega
              | _ => cases v1 <;> simp [hst, hs1] at hrun
  -- (2, 1) optLtlt
  | optLtlt =>
      have hd := arity_fixed_delta d 2 1 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      cases hst : st.stack with
      | nil => simp [hst] at hrun
      | cons v1 s1 =>
          cases hs1 : s1 with
          | nil => simp [hst, hs1] at hrun
          | cons v2 rest =>
              cases v2 with
              | arr _ => simp [hst, hs1] at hrun; have hns := hrun.1; subst hns; simp; omega
              | str _ =>
                  cases v1 with
                  | str _ | frozenStr _ | chilledStr _ =>
                      simp [hst, hs1] at hrun; have hns := hrun.1; subst hns; simp; omega
                  | _ => simp [hst, hs1] at hrun
              | _ => simp [hst, hs1] at hrun
  -- (2, 1) pushtoarraykwsplat
  | pushtoarraykwsplat =>
      have hd := arity_fixed_delta d 2 1 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      cases hst : st.stack with
      | nil => simp [hst] at hrun
      | cons v1 s1 =>
          cases hs1 : s1 with
          | nil => simp [hst, hs1] at hrun
          | cons v2 rest =>
              cases v2 with
              | arr _ =>
                  cases v1 with
                  | hsh _ | frozenHsh _ =>
                      simp [hst, hs1] at hrun; have hns := hrun.1; subst hns; simp; omega
                  | _ => simp [hst, hs1] at hrun
              | _ => simp [hst, hs1] at hrun
  -- (2, 1) concattoarray
  | concattoarray =>
      have hd := arity_fixed_delta d 2 1 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      cases hst : st.stack with
      | nil => simp [hst] at hrun
      | cons v1 s1 =>
          cases hs1 : s1 with
          | nil => simp [hst, hs1] at hrun
          | cons v2 rest =>
              cases v2 with
              | arr _ => simp [hst, hs1] at hrun; have hns := hrun.1; subst hns; simp; omega
              | _ => simp [hst, hs1] at hrun
  -- (2, 1) optRegexpmatch2
  | optRegexpmatch2 =>
      have hd := arity_fixed_delta d 2 1 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      cases hst : st.stack with
      | nil => simp [hst] at hrun
      | cons v1 s1 =>
          cases hs1 : s1 with
          | nil => simp [hst, hs1] at hrun
          | cons v2 rest =>
              cases v2 with
              | re _ =>
                  cases v1 with
                  | str _ | frozenStr _ | chilledStr _ =>
                      simp [hst, hs1] at hrun; have hns := hrun.1; subst hns; simp; omega
                  | _ => simp [hst, hs1] at hrun
              | str _ | frozenStr _ | chilledStr _ =>
                  cases v1 with
                  | re _ => simp [hst, hs1] at hrun; have hns := hrun.1; subst hns; simp; omega
                  | _ => simp [hst, hs1] at hrun
              | _ => simp [hst, hs1] at hrun
  -- (2, 1) optAsetWith
  | optAsetWith =>
      have hd := arity_fixed_delta d 2 1 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      cases hst : st.stack with
      | nil => simp [hst] at hrun
      | cons v1 s1 =>
          cases hs1 : s1 with
          | nil => simp [hst, hs1] at hrun
          | cons v2 rest =>
              cases v2 with
              | hsh _ => simp [hst, hs1] at hrun; have hns := hrun.1; subst hns; simp; omega
              | _ => simp [hst, hs1] at hrun
  -- (2, 2) swap / splatkw
  | swap =>
      have hd := arity_fixed_delta d 2 2 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      cases hst : st.stack with
      | nil => simp [hst] at hrun
      | cons v1 s1 =>
          cases hs1 : s1 with
          | nil => simp [hst, hs1] at hrun
          | cons v2 rest =>
              simp [hst, hs1] at hrun
              have hns := hrun.1; subst hns; simp
  | splatkw =>
      have hd := arity_fixed_delta d 2 2 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      cases hst : st.stack with
      | nil => simp [hst] at hrun
      | cons v1 s1 =>
          cases hs1 : s1 with
          | nil => simp [hst, hs1] at hrun
          | cons v2 rest =>
              cases v1 <;> simp [hst, hs1] at hrun
              all_goals
                have hns := hrun.1; subst hns; simp
  -- (3, 1) optAset
  | optAset =>
      have hd := arity_fixed_delta d 3 1 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      cases hst : st.stack with
      | nil => simp [hst] at hrun
      | cons v1 s1 =>
          cases hs1 : s1 with
          | nil => simp [hst, hs1] at hrun
          | cons v2 s2 =>
              cases hs2 : s2 with
              | nil => simp [hst, hs1, hs2] at hrun
              | cons v3 rest =>
                  cases v3 with
                  | arr elems =>
                      cases v2 <;> simp [hst, hs1, hs2] at hrun
                      split at hrun <;> cases hrun; simp; omega
                  | hsh pairs =>
                      simp [hst, hs1, hs2] at hrun
                      have hns := hrun.1; subst hns; simp; omega
                  | int _ | bool _ | str _ | frozenStr _ | chilledStr _ | nilVal
                    | sym _ | frozenArr _ | frozenHsh _ | rng _ _ _ | re _ =>
                      cases v2 <;> simp [hst, hs1, hs2] at hrun
  -- Variadic send-like (argCount + 1 -> 1)
  | optSendWithoutBlock | send | sendforward | invokesuper | invokesuperforward =>
      have hd := arity_varPopToOne_delta d 1 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      have hlen' : st.stack.length >= st.argCount + 1 := by
        simpa [arityClassOf, effectivePopsByClass] using hlen
      have hs := stepSendKind_stack_len _ st newStack newEnv ctrl hlen' hrun
      omega
  -- Variadic (argCount -> 1)
  | newarray | optDuparraySend | optNewarraySend =>
      have hd := arity_varPopToOne_delta d 0 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      have hlen' : st.stack.length >= st.argCount := by
        simpa [arityClassOf, effectivePopsByClass] using hlen
      have hnot : Not (st.stack.length < st.argCount) := by omega
      simp [hnot] at hrun
      have hns := hrun.1; subst hns
      simp; omega
  | invokeblock =>
      have hd := arity_varPopToOne_delta d 0 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      have hlen' : st.stack.length >= st.argCount := by
        simpa [arityClassOf, effectivePopsByClass] using hlen
      have hnot : Not (st.stack.length < st.argCount) := by omega
      cases hblk : st.hasBlock with
      | false => simp [hblk] at hrun
      | true =>
          simp [hblk, hnot] at hrun
          have hns := hrun.1; subst hns
          simp; omega
  | newhash =>
      have hd := arity_varPopToOne_delta d 0 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      have hlen' : st.stack.length >= st.argCount := by
        simpa [arityClassOf, effectivePopsByClass] using hlen
      have hnot : Not (st.stack.length < st.argCount) := by omega
      simp [hnot] at hrun
      split at hrun <;> cases hrun
      simp; omega
  | concatstrings | toregexp =>
      have hd := arity_varPopToOne_delta d 0 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      have hlen' : st.stack.length >= st.argCount := by
        simpa [arityClassOf, effectivePopsByClass] using hlen
      have hnot : Not (st.stack.length < st.argCount) := by omega
      simp [hnot] at hrun
      split at hrun <;> cases hrun
      simp; omega
  | invokebuiltin =>
      have hd := arity_varPopToOne_delta d 0 st.argCount (by simp [hk, arityClassOf]) hval
      rw [hd]
      dsimp only [lowerByKind] at hrun
      have hlen' : st.stack.length >= st.argCount := by
        simpa [arityClassOf, effectivePopsByClass] using hlen
      have hnot : Not (st.stack.length < st.argCount) := by omega
      cases hop : st.builtinOpaque with
      | true => simp [hop] at hrun
      | false =>
          simp [hop, hnot] at hrun
          have hns := hrun.1; subst hns
          simp; omega
  -- pushtoarray (argCount + 1 -> 1)
  | pushtoarray =>
      have hpush : d.pushes.length = 1 := by
        simp [arityClassOf, isValidArity] at hval
        simp [hval.2]
      have hlen' : st.stack.length >= st.argCount + 1 := by
        simpa [arityClassOf, effectivePopsByClass] using hlen
      have hnot : Not (st.stack.length < st.argCount + 1) := by omega
      dsimp only [lowerByKind] at hrun
      simp [hnot] at hrun
      cases hdrop : st.stack.drop st.argCount with
      | nil =>
          have hdl : (st.stack.drop st.argCount).length = st.stack.length - st.argCount :=
            List.length_drop
          rw [hdrop] at hdl; simp at hdl; omega
      | cons v rest =>
          cases v <;> simp [hdrop] at hrun
          have hns := hrun.1; subst hns
          have hdl : (st.stack.drop st.argCount).length = st.stack.length - st.argCount :=
            List.length_drop
          rw [hdrop] at hdl; simp at hdl
          simp [stackDelta, effectivePops, effectivePushes, hk, arityClassOf,
            effectivePopsByClass, effectivePushesByClass, hpush]
          omega
  -- expandarray (1 -> argCount)
  | expandarray =>
      dsimp only [lowerByKind] at hrun
      cases hst : st.stack with
      | nil => simp [hst] at hrun
      | cons v rest =>
          simp [hst] at hrun
          have hns := hrun.1; subst hns
          simp [stackDelta, effectivePops, effectivePushes, hk, arityClassOf,
            effectivePopsByClass, effectivePushesByClass, expandList_length]
          omega
  -- opt_reverse (argCount -> argCount)
  | optReverse =>
      have hlen' : st.stack.length >= st.argCount := by
        simpa [arityClassOf, effectivePopsByClass] using hlen
      have hnot : Not (st.stack.length < st.argCount) := by omega
      dsimp only [lowerByKind] at hrun
      simp [hnot] at hrun
      have hns := hrun.1; subst hns
      simp [stackDelta, effectivePops, effectivePushes, hk, arityClassOf,
        effectivePopsByClass, effectivePushesByClass]
      omega
  -- dupn (argCount -> 2 * argCount)
  | dupn =>
      have hlen' : st.stack.length >= st.argCount := by
        simpa [arityClassOf, effectivePopsByClass] using hlen
      have hnot : Not (st.stack.length < st.argCount) := by omega
      dsimp only [lowerByKind] at hrun
      simp [hnot] at hrun
      have hns := hrun.1; subst hns
      simp [stackDelta, effectivePops, effectivePushes, hk, arityClassOf,
        effectivePopsByClass, effectivePushesByClass]
      omega
  -- setn (argCount + 1 -> argCount + 1)
  | setn =>
      have hlen' : st.stack.length >= st.argCount + 1 := by
        simpa [arityClassOf, effectivePopsByClass] using hlen
      have hnot : Not (st.stack.length < st.argCount + 1) := by omega
      dsimp only [lowerByKind] at hrun
      simp [hnot] at hrun
      cases hst : st.stack with
      | nil => simp [hst] at hrun
      | cons v rest =>
          simp [hst] at hrun
          have hns := hrun.1; subst hns
          simp [stackDelta, effectivePops, effectivePushes, hk, arityClassOf,
            effectivePopsByClass, effectivePushesByClass]
  -- topn (argCount + 1 -> argCount + 2)
  | topn =>
      have hlen' : st.stack.length >= st.argCount + 1 := by
        simpa [arityClassOf, effectivePopsByClass] using hlen
      have hnot : Not (st.stack.length < st.argCount + 1) := by omega
      dsimp only [lowerByKind] at hrun
      simp [hnot] at hrun
      split at hrun <;> cases hrun
      simp [stackDelta, effectivePops, effectivePushes, hk, arityClassOf,
        effectivePopsByClass, effectivePushesByClass]
      omega
  -- adjuststack (argCount -> 0)
  | adjuststack =>
      have hlen' : st.stack.length >= st.argCount := by
        simpa [arityClassOf, effectivePopsByClass] using hlen
      have hnot : Not (st.stack.length < st.argCount) := by omega
      dsimp only [lowerByKind] at hrun
      simp [hnot] at hrun
      have hns := hrun.1; subst hns
      simp [stackDelta, effectivePops, effectivePushes, hk, arityClassOf,
        effectivePopsByClass, effectivePushesByClass]
      omega
  -- generic (impossible under hval)
  | generic =>
      simp [arityClassOf, isValidArity] at hval

-- Theorem 2: universal exact stack-delta across all 110 base instructions

theorem all_110_define_insns_stack_delta_exact
    (d : InsnDef) (st : InsnVmState)
    (newStack : List InsnVal) (newEnv : VmEnv) (ctrl : StepControl)
    (hvalid : isValidInsnDef d = true)
    (hlen : st.stack.length >= effectivePops d st.argCount)
    (hrun : lowerParsedInsn d st = StepResult.ok newStack newEnv ctrl) :
    (newStack.length : Int) = (st.stack.length : Int) + stackDelta d st.argCount := by
  have hun : hasUnmodeledCHelper d = false := by
    cases h : hasUnmodeledCHelper d with
    | false => rfl
    | true =>
        have hfalse : isValidInsnDef d = false := by simp [isValidInsnDef, h]
        rw [hfalse] at hvalid
        cases hvalid
  have hval : isValidArity (arityClassOf (classifyInsn d.name)) d = true := by
    simpa [isValidInsnDef, hun] using hvalid
  have hrun' : lowerByKind (classifyInsn d.name) st = StepResult.ok newStack newEnv ctrl := by
    simpa [lowerParsedInsn, hun] using hrun
  exact lowerByKind_stack_delta (classifyInsn d.name) d st newStack newEnv ctrl rfl hval hlen hrun'

-- Theorem 3: specialized WC_0/WC_1 locals and INT2FIX_0_/INT2FIX_1_ match general getlocal/setlocal/putobject

theorem parsed_wc_locals_and_int2fix_specializations_sound :
    And (forall (st : InsnVmState),
      lowerParsedInsn getlocalWC0Pair.2 st = lowerParsedInsn getlocalPair.2 { st with localLevel := 0 })
    (And (forall (st : InsnVmState),
      lowerParsedInsn getlocalWC1Pair.2 st = lowerParsedInsn getlocalPair.2 { st with localLevel := 1 })
    (And (forall (st : InsnVmState),
      lowerParsedInsn setlocalWC0Pair.2 st = lowerParsedInsn setlocalPair.2 { st with localLevel := 0 })
    (And (forall (st : InsnVmState),
      lowerParsedInsn setlocalWC1Pair.2 st = lowerParsedInsn setlocalPair.2 { st with localLevel := 1 })
    (And (forall (st : InsnVmState),
      lowerParsedInsn putobjectInt2fix0Pair.2 st =
        lowerParsedInsn putobjectPair.2 { st with argVal := InsnVal.int 0 })
         (forall (st : InsnVmState),
      lowerParsedInsn putobjectInt2fix1Pair.2 st =
        lowerParsedInsn putobjectPair.2 { st with argVal := InsnVal.int 1 }))))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  . intro st; rfl
  . intro st; rfl
  . intro st; rfl
  . intro st; rfl
  . intro st; rfl
  . intro st; rfl

theorem lowerParsedInsn_of_kind (d : InsnDef) (k : InsnKind) (st : InsnVmState)
    (hun : hasUnmodeledCHelper d = false) (hk : classifyInsn d.name = k) :
    lowerParsedInsn d st = lowerByKind k st := by
  simp only [lowerParsedInsn, hun, hk, Bool.false_eq_true, ite_false]

-- Theorem 4: constants, globals, specials, block params, putspecialobject, defined, definedivar

theorem parsed_constants_globals_specials_defined_sound :
    And (forall (k : String) (v cbase : InsnVal) (rest : List InsnVal) (env : VmEnv) (pc : Nat),
      And (lowerParsedInsn setconstantPair.2
            { pc := pc, stack := cbase :: v :: rest, env := env, argSym := k } =
            StepResult.ok rest { env with consts := assocSet env.consts k v } (StepControl.next (pc + 1)))
      (And (lowerParsedInsn optGetconstantPathPair.2
            { pc := pc + 1, stack := rest,
              env := { env with consts := assocSet env.consts k v }, argSym := k } =
            StepResult.ok (v :: rest) { env with consts := assocSet env.consts k v } (StepControl.next (pc + 2)))
           (lowerParsedInsn getconstantPair.2
            { pc := pc + 1, stack := InsnVal.bool false :: cbase :: rest,
              env := { env with consts := assocSet env.consts k v }, argSym := k } =
            StepResult.ok (v :: rest) { env with consts := assocSet env.consts k v } (StepControl.next (pc + 2)))))
    (And (forall (k : String) (v : InsnVal) (rest : List InsnVal) (env : VmEnv) (pc : Nat),
      And (lowerParsedInsn setglobalPair.2
            { pc := pc, stack := v :: rest, env := env, argSym := k } =
            StepResult.ok rest { env with globals := assocSet env.globals k v } (StepControl.next (pc + 1)))
          (lowerParsedInsn getglobalPair.2
            { pc := pc + 1, stack := rest,
              env := { env with globals := assocSet env.globals k v }, argSym := k } =
            StepResult.ok (v :: rest) { env with globals := assocSet env.globals k v } (StepControl.next (pc + 2))))
    (And (forall (k : Nat) (v : InsnVal) (rest : List InsnVal) (env : VmEnv) (pc : Nat),
      And (lowerParsedInsn setspecialPair.2
            { pc := pc, stack := v :: rest, env := env, specialKey := k } =
            StepResult.ok rest { env with specials := natAssocSet env.specials k v } (StepControl.next (pc + 1)))
          (lowerParsedInsn getspecialPair.2
            { pc := pc + 1, stack := rest,
              env := { env with specials := natAssocSet env.specials k v }, specialKey := k } =
            StepResult.ok (v :: rest) { env with specials := natAssocSet env.specials k v } (StepControl.next (pc + 2))))
    (And (forall (v : InsnVal) (rest : List InsnVal) (env : VmEnv) (pc : Nat),
      And (lowerParsedInsn setblockparamPair.2
            { pc := pc, stack := v :: rest, env := env } =
            StepResult.ok rest { env with blockParam := v } (StepControl.next (pc + 1)))
      (And (lowerParsedInsn getblockparamPair.2
            { pc := pc + 1, stack := rest, env := { env with blockParam := v } } =
            StepResult.ok (v :: rest) { env with blockParam := v } (StepControl.next (pc + 2)))
           (lowerParsedInsn getblockparamproxyPair.2
            { pc := pc + 1, stack := rest, env := { env with blockParam := v } } =
            StepResult.ok (v :: rest) { env with blockParam := v } (StepControl.next (pc + 2)))))
    (And (forall (t : Nat) (stack : List InsnVal) (env : VmEnv) (pc : Nat),
      lowerParsedInsn putspecialobjectPair.2
        { pc := pc, stack := stack, env := env, specialObjType := t } =
        StepResult.ok (InsnVal.sym (specialObjectName t) :: stack) env (StepControl.next (pc + 1)))
    (And (forall (pushv : InsnVal) (rest : List InsnVal) (env : VmEnv) (pc : Nat),
      And (lowerParsedInsn definedPair.2
            { pc := pc, stack := InsnVal.bool true :: rest, env := env, argVal := pushv } =
            StepResult.ok (pushv :: rest) env (StepControl.next (pc + 1)))
          (lowerParsedInsn definedPair.2
            { pc := pc, stack := InsnVal.nilVal :: rest, env := env, argVal := pushv } =
            StepResult.ok (InsnVal.nilVal :: rest) env (StepControl.next (pc + 1))))
         (forall (k : String) (v pushv : InsnVal) (stack : List InsnVal) (env : VmEnv) (pc : Nat),
      lowerParsedInsn definedivarPair.2
        { pc := pc, stack := stack,
          env := { env with ivars := assocSet env.ivars k v },
          argSym := k, argVal := pushv } =
        StepResult.ok (pushv :: stack)
          { env with ivars := assocSet env.ivars k v } (StepControl.next (pc + 1)))))))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
  . intro k v cbase rest env pc
    refine And.intro rfl (And.intro ?_ ?_)
    . rw [lowerParsedInsn_of_kind _ .optGetconstantPath _ rfl rfl]
      dsimp only [lowerByKind]; rw [assocLookup_assocSet_same]
    . rw [lowerParsedInsn_of_kind _ .getconstant _ rfl rfl]
      dsimp only [lowerByKind]; rw [assocLookup_assocSet_same]
  . intro k v rest env pc
    refine And.intro rfl ?_
    rw [lowerParsedInsn_of_kind _ .getglobal _ rfl rfl]
    dsimp only [lowerByKind]; rw [assocLookup_assocSet_same]
  . intro k v rest env pc
    refine And.intro rfl ?_
    rw [lowerParsedInsn_of_kind _ .getspecial _ rfl rfl]
    dsimp only [lowerByKind]; rw [natAssocLookup_natAssocSet_same]
  . intro v rest env pc
    exact And.intro rfl (And.intro rfl rfl)
  . intro t stack env pc
    rfl
  . intro pushv rest env pc
    exact And.intro rfl rfl
  . intro k v pushv stack env pc
    rw [lowerParsedInsn_of_kind _ .definedivar _ rfl rfl]
    dsimp only [lowerByKind]; rw [assocLookup_assocSet_same]

-- Theorem 5: string/array/splat/kw/pattern (14 opcodes)

theorem parsed_splat_expand_pattern_string_sound :
    And (forall (s : String) (stack : List InsnVal) (env : VmEnv) (pc : Nat),
      And (lowerParsedInsn putchilledstringPair.2
            { pc := pc, stack := stack, env := env, argStr := s } =
            StepResult.ok (InsnVal.chilledStr s :: stack) env (StepControl.next (pc + 1)))
          (lowerParsedInsn optStrUminusPair.2
            { pc := pc, stack := stack, env := env, argStr := s } =
            StepResult.ok (InsnVal.frozenStr s :: stack) env (StepControl.next (pc + 1))))
    (And (forall (s : String) (v : InsnVal) (rest : List InsnVal) (env : VmEnv) (pc : Nat),
      And (lowerParsedInsn anytostringPair.2
            { pc := pc, stack := InsnVal.str s :: v :: rest, env := env } =
            StepResult.ok (InsnVal.str s :: rest) env (StepControl.next (pc + 1)))
          (lowerParsedInsn objtostringPair.2
            { pc := pc, stack := v :: rest, env := env } =
            StepResult.ok (InsnVal.str (valToString v) :: rest) env (StepControl.next (pc + 1))))
    (And (forall (xs : List InsnVal) (count : Nat) (splat : Bool) (rest : List InsnVal)
            (env : VmEnv) (pc : Nat),
      lowerParsedInsn expandarrayPair.2
        { pc := pc, stack := InsnVal.arr xs :: rest, env := env,
          argCount := count, expandSplat := splat } =
        StepResult.ok (expandList xs count splat ++ rest) env (StepControl.next (pc + 1)))
    (And (forall (xs ys : List InsnVal) (rest : List InsnVal) (env : VmEnv) (pc : Nat),
      And (lowerParsedInsn concatarrayPair.2
            { pc := pc, stack := InsnVal.arr ys :: InsnVal.arr xs :: rest, env := env } =
            StepResult.ok (InsnVal.arr (xs ++ ys) :: rest) env (StepControl.next (pc + 1)))
      (And (lowerParsedInsn concattoarrayPair.2
            { pc := pc, stack := InsnVal.arr ys :: InsnVal.arr xs :: rest, env := env } =
            StepResult.ok (InsnVal.arr (xs ++ ys) :: rest) env (StepControl.next (pc + 1)))
           (lowerParsedInsn splatarrayPair.2
            { pc := pc, stack := InsnVal.arr xs :: rest, env := env } =
            StepResult.ok (InsnVal.arr xs :: rest) env (StepControl.next (pc + 1)))))
    (And (forall (xs : List InsnVal) (x : InsnVal) (pairs : List (Prod InsnVal InsnVal))
            (rest : List InsnVal) (env : VmEnv) (pc : Nat),
      And (lowerParsedInsn pushtoarrayPair.2
            { pc := pc, stack := x :: InsnVal.arr xs :: rest, env := env, argCount := 1 } =
            StepResult.ok (InsnVal.arr (xs ++ [x]) :: rest) env (StepControl.next (pc + 1)))
      (And (lowerParsedInsn pushtoarraykwsplatPair.2
            { pc := pc, stack := InsnVal.hsh pairs :: InsnVal.arr xs :: rest, env := env } =
            StepResult.ok
              (InsnVal.arr (if pairs.isEmpty then xs else xs ++ [InsnVal.hsh pairs]) :: rest)
              env (StepControl.next (pc + 1)))
           (lowerParsedInsn splatkwPair.2
            { pc := pc, stack := InsnVal.hsh pairs :: InsnVal.arr xs :: rest, env := env } =
            StepResult.ok (InsnVal.hsh pairs :: InsnVal.arr xs :: rest)
              env (StepControl.next (pc + 1)))))
         (forall (pat target : InsnVal) (tag : Nat) (s p : String)
            (rest : List InsnVal) (env : VmEnv) (pc : Nat),
      And (lowerParsedInsn checkmatchPair.2
            { pc := pc, stack := pat :: target :: rest, env := env } =
            StepResult.ok (InsnVal.bool (valMatch pat target) :: rest) env (StepControl.next (pc + 1)))
      (And (lowerParsedInsn checktypePair.2
            { pc := pc, stack := target :: rest, env := env, typeTag := tag } =
            StepResult.ok (InsnVal.bool (checkValType tag target) :: rest) env (StepControl.next (pc + 1)))
           (lowerParsedInsn optRegexpmatch2Pair.2
            { pc := pc, stack := InsnVal.str s :: InsnVal.re p :: rest, env := env } =
            StepResult.ok
              ((match regexpMatchIndex p s with | some i => InsnVal.int (i : Int) | none => InsnVal.nilVal) :: rest)
              env (StepControl.next (pc + 1))))))))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  . intro s stack env pc; exact And.intro rfl rfl
  . intro s v rest env pc; exact And.intro rfl rfl
  . intro xs count splat rest env pc; rfl
  . intro xs ys rest env pc; exact And.intro rfl (And.intro rfl rfl)
  . intro xs x pairs rest env pc
    refine And.intro ?_ (And.intro rfl rfl)
    rw [lowerParsedInsn_of_kind _ .pushtoarray _ rfl rfl]
    dsimp only [lowerByKind]
    simp
  . intro pat target tag s p rest env pc
    exact And.intro rfl (And.intro rfl rfl)

-- Theorem 6: opt_aref_with, opt_aset_with, opt_duparray_send, opt_newarray_send, opt_case_dispatch, once

theorem parsed_opt_with_case_dispatch_once_sound :
    And (forall (key : String) (v : InsnVal) (pairs : List (Prod InsnVal InsnVal))
            (rest : List InsnVal) (env : VmEnv) (pc : Nat),
      And (lowerParsedInsn optArefWithPair.2
            { pc := pc, stack := InsnVal.hsh pairs :: rest, env := env, argStr := key } =
            StepResult.ok (hashLookup pairs (InsnVal.str key) :: rest) env (StepControl.next (pc + 1)))
          (lowerParsedInsn optAsetWithPair.2
            { pc := pc, stack := v :: InsnVal.hsh pairs :: rest, env := env, argStr := key } =
            StepResult.ok (v :: rest) env (StepControl.next (pc + 1))))
    (And (forall (elems : List InsnVal) (needle : InsnVal) (rest : List InsnVal)
            (env : VmEnv) (pc : Nat),
      lowerParsedInsn optDuparraySendPair.2
        { pc := pc, stack := needle :: rest, env := env,
          argArray := elems, callMid := "include?", argCount := 1 } =
        StepResult.ok (InsnVal.bool (elems.any (valEq needle)) :: rest) env (StepControl.next (pc + 1)))
    (And (forall (a b : Int) (rest : List InsnVal) (env : VmEnv) (pc : Nat),
      lowerParsedInsn optNewarraySendPair.2
        { pc := pc, stack := InsnVal.int b :: InsnVal.int a :: rest, env := env,
          callMid := "min", argCount := 2 } =
        StepResult.ok (InsnVal.int (if a <= b then a else b) :: rest) env (StepControl.next (pc + 1)))
    (And (forall (key : InsnVal) (tbl : List (Prod InsnVal Nat)) (elseDst : Nat)
            (rest : List InsnVal) (env : VmEnv) (pc : Nat),
      lowerParsedInsn optCaseDispatchPair.2
        { pc := pc, stack := key :: rest, env := env,
          caseTable := tbl, branchTarget := elseDst } =
        StepResult.ok rest env
          (StepControl.jump (match caseTableLookup tbl key with | some d => d | none => elseDst)))
         (forall (k : Nat) (v1 v2 : InsnVal) (stack : List InsnVal) (env : VmEnv) (pc : Nat),
      natAssocLookup env.onceCache k = none ->
      And (lowerParsedInsn oncePair.2
            { pc := pc, stack := stack, env := env, onceKey := k, argVal := v1 } =
            StepResult.ok (v1 :: stack)
              { env with onceCache := natAssocSet env.onceCache k v1 } (StepControl.next (pc + 1)))
          (lowerParsedInsn oncePair.2
            { pc := pc + 1, stack := stack,
              env := { env with onceCache := natAssocSet env.onceCache k v1 },
              onceKey := k, argVal := v2 } =
            StepResult.ok (v1 :: stack)
              { env with onceCache := natAssocSet env.onceCache k v1 } (StepControl.next (pc + 2))))))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  . intro key v pairs rest env pc; exact And.intro rfl rfl
  . intro elems needle rest env pc
    rw [lowerParsedInsn_of_kind _ .optDuparraySend _ rfl rfl]
    dsimp only [lowerByKind]; simp
  . intro a b rest env pc
    rw [lowerParsedInsn_of_kind _ .optNewarraySend _ rfl rfl]
    dsimp only [lowerByKind]; simp [minIntVals]
  . intro key tbl elseDst rest env pc; rfl
  . intro k v1 v2 stack env pc hnone
    refine And.intro ?_ ?_
    . rw [lowerParsedInsn_of_kind _ .once _ rfl rfl]
      dsimp only [lowerByKind]; rw [hnone]
    . rw [lowerParsedInsn_of_kind _ .once _ rfl rfl]
      dsimp only [lowerByKind]; rw [natAssocLookup_natAssocSet_same]

-- Theorem 7: defineclass, definemethod, definesmethod, send, sendforward, invokesuper,
-- invokesuperforward, throw, invokebuiltin, opt_invokebuiltin_delegate, opt_invokebuiltin_delegate_leave

theorem parsed_define_send_super_throw_builtin_sound :
    And (forall (cname mname smname : String) (cbase sup obj cres : InsnVal)
            (rest : List InsnVal) (env : VmEnv) (pc : Nat),
      And (lowerParsedInsn defineclassPair.2
            { pc := pc, stack := sup :: cbase :: rest, env := env,
              argSym := cname, callResult := cres } =
            StepResult.ok (cres :: rest) { env with classes := env.classes ++ [cname] }
              (StepControl.next (pc + 1)))
      (And (lowerParsedInsn definemethodPair.2
            { pc := pc, stack := rest, env := env, argSym := mname } =
            StepResult.ok rest { env with methods := env.methods ++ [mname] }
              (StepControl.next (pc + 1)))
           (lowerParsedInsn definesmethodPair.2
            { pc := pc, stack := obj :: rest, env := env, argSym := smname } =
            StepResult.ok rest { env with smethods := env.smethods ++ [smname] }
              (StepControl.next (pc + 1)))))
    (And (forall (recv a1 res : InsnVal) (mid : String) (rest : List InsnVal)
            (env : VmEnv) (pc : Nat),
      And (lowerParsedInsn sendPair.2
            { pc := pc, stack := a1 :: recv :: rest, env := env,
              argCount := 1, callMid := mid, callResult := res } =
            StepResult.ok (res :: rest) env
              (StepControl.call (CallFrame.mk "method_with_block" mid (some recv) [a1] (pc + 1)) (pc + 1)))
      (And (lowerParsedInsn sendforwardPair.2
            { pc := pc, stack := a1 :: recv :: rest, env := env,
              argCount := 1, callMid := mid, callResult := res } =
            StepResult.ok (res :: rest) env
              (StepControl.call (CallFrame.mk "method_forward" mid (some recv) [a1] (pc + 1)) (pc + 1)))
      (And (lowerParsedInsn invokesuperPair.2
            { pc := pc, stack := a1 :: recv :: rest, env := env,
              argCount := 1, callMid := mid, callResult := res } =
            StepResult.ok (res :: rest) env
              (StepControl.call (CallFrame.mk "super" mid (some recv) [a1] (pc + 1)) (pc + 1)))
           (lowerParsedInsn invokesuperforwardPair.2
            { pc := pc, stack := a1 :: recv :: rest, env := env,
              argCount := 1, callMid := mid, callResult := res } =
            StepResult.ok (res :: rest) env
              (StepControl.call (CallFrame.mk "super_forward" mid (some recv) [a1] (pc + 1)) (pc + 1))))))
    (And (forall (tstate : Nat) (obj : InsnVal) (rest : List InsnVal) (env : VmEnv) (pc : Nat),
      lowerParsedInsn throwPair.2
        { pc := pc, stack := obj :: rest, env := env, throwState := tstate } =
        StepResult.ok (obj :: rest) env (StepControl.throwCtrl tstate obj))
         (forall (a1 res : InsnVal) (rest : List InsnVal) (env : VmEnv) (pc : Nat),
      And (lowerParsedInsn invokebuiltinPair.2
            { pc := pc, stack := a1 :: rest, env := env,
              argCount := 1, callResult := res, builtinOpaque := false } =
            StepResult.ok (res :: rest) env (StepControl.next (pc + 1)))
      (And (lowerParsedInsn optInvokebuiltinDelegatePair.2
            { pc := pc, stack := rest, env := env,
              callResult := res, builtinOpaque := false } =
            StepResult.ok (res :: rest) env (StepControl.next (pc + 1)))
           (lowerParsedInsn optInvokebuiltinDelegateLeavePair.2
            { pc := pc, stack := rest, env := env,
              callResult := res, builtinOpaque := false } =
            StepResult.ok (res :: rest) env StepControl.ret))))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro cname mname smname cbase sup obj cres rest env pc
    exact And.intro rfl (And.intro rfl rfl)
  . intro recv a1 res mid rest env pc
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . rw [lowerParsedInsn_of_kind _ .send _ rfl rfl]; dsimp only [lowerByKind]; simp [stepSendKind]
    . rw [lowerParsedInsn_of_kind _ .sendforward _ rfl rfl]; dsimp only [lowerByKind]; simp [stepSendKind]
    . rw [lowerParsedInsn_of_kind _ .invokesuper _ rfl rfl]; dsimp only [lowerByKind]; simp [stepSendKind]
    . rw [lowerParsedInsn_of_kind _ .invokesuperforward _ rfl rfl]; dsimp only [lowerByKind]; simp [stepSendKind]
  . intro tstate obj rest env pc; rfl
  . intro a1 res rest env pc
    refine And.intro ?_ (And.intro rfl rfl)
    rw [lowerParsedInsn_of_kind _ .invokebuiltin _ rfl rfl]; dsimp only [lowerByKind]; simp

-- Theorem 8: bad arity / underflow refuted/fault; unmodeled C macros or opaque C builtin fail closed to unknown

theorem unmodeled_c_macro_or_open_world_c_builtin_fails_closed :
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
    (And (forall (st : InsnVmState),
      st.builtinOpaque = true ->
      And (lowerParsedInsn invokebuiltinPair.2 st = StepResult.unknown)
      (And (lowerParsedInsn optInvokebuiltinDelegatePair.2 st = StepResult.unknown)
           (lowerParsedInsn optInvokebuiltinDelegateLeavePair.2 st = StepResult.unknown)))
    (And (forall (env : VmEnv) (pc : Nat),
      And (lowerParsedInsn throwPair.2 { pc := pc, stack := [], env := env } =
            StepResult.fault "stack_underflow")
          (lowerParsedInsn pushtoarrayPair.2 { pc := pc, stack := [InsnVal.arr []], env := env, argCount := 2 } =
            StepResult.fault "stack_underflow"))
    (And (parseDefineInsn badArityPushtoarrayPair.1 = .ok badArityPushtoarrayPair.2)
    (And (verifyParsedInsnDef badArityPushtoarrayPair.2 = InsnsDefVerdict.refuted)
    (And (parseDefineInsn badArityExpandarrayPair.1 = .ok badArityExpandarrayPair.2)
    (And (verifyParsedInsnDef badArityExpandarrayPair.2 = InsnsDefVerdict.refuted)
    (And (parseDefineInsn unmodeledVmLockPair.1 = .ok unmodeledVmLockPair.2)
    (And (verifyParsedInsnDef unmodeledVmLockPair.2 = InsnsDefVerdict.unknown)
    (And (parseDefineInsn unmodeledCheckIntsPair.1 = .ok unmodeledCheckIntsPair.2)
    (And (verifyParsedInsnDef unmodeledCheckIntsPair.2 = InsnsDefVerdict.unknown)
    (And (parseDefineInsn unmodeledVmExecCorePair.1 = .ok unmodeledVmExecCorePair.2)
    (And (verifyParsedInsnDef unmodeledVmExecCorePair.2 = InsnsDefVerdict.unknown)
    (And (parseDefineInsn unmodeledCustomInsnPair.1 = .ok unmodeledCustomInsnPair.2)
         (verifyParsedInsnDef unmodeledCustomInsnPair.2 = InsnsDefVerdict.unknown)))))))))))))))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro rfl (And.intro rfl rfl)))))))))))))))
  . intro d hun
    refine And.intro ?_ (And.intro ?_ ?_)
    . simp [verifyParsedInsnDef, hun]
    . simp [verifyParsedInsnDef, hun]; decide
    . intro st; simp [lowerParsedInsn, hun]
  . intro d hgen
    have hgb : (InsnKind.generic == InsnKind.generic) = true := rfl
    refine And.intro ?_ (And.intro ?_ ?_)
    . cases hun : hasUnmodeledCHelper d <;> simp [verifyParsedInsnDef, hun, hgen, hgb]
    . cases hun : hasUnmodeledCHelper d <;> simp [verifyParsedInsnDef, hun, hgen, hgb] <;> decide
    . intro st
      cases hun : hasUnmodeledCHelper d with
      | true => simp [lowerParsedInsn, hun]
      | false => rw [lowerParsedInsn_of_kind _ .generic _ hun hgen]; rfl
  . intro d hun hne hinv
    have hgen : (classifyInsn d.name == InsnKind.generic) = false := by
      cases h : (classifyInsn d.name == InsnKind.generic) with
      | false => rfl
      | true =>
          simp [bne, h] at hne
    have hv : verifyParsedInsnDef d = InsnsDefVerdict.refuted := by
      simp [verifyParsedInsnDef, hun, hgen, hinv]
    refine And.intro hv ?_
    rw [hv]; decide
  . intro st hop
    refine And.intro ?_ (And.intro ?_ ?_)
    . rw [lowerParsedInsn_of_kind _ .invokebuiltin _ rfl rfl]
      dsimp only [lowerByKind]; simp [hop]
    . rw [lowerParsedInsn_of_kind _ .optInvokebuiltinDelegate _ rfl rfl]
      dsimp only [lowerByKind]; simp [hop]
    . rw [lowerParsedInsn_of_kind _ .optInvokebuiltinDelegateLeave _ rfl rfl]
      dsimp only [lowerByKind]; simp [hop]
  . intro env pc
    exact And.intro rfl rfl

end CrubyInsnsDef110
