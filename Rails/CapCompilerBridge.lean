import Std

namespace CapCompilerBridge

/-!
W172: restricted Lean -> Ruby compilation with four explicit IR layers:
LCNF -> Core -> Ruby AST -> canonical Ruby printer/parser -> YARV bytecode.
Every definition and theorem in this module is total and constructive.
-/


inductive Value where
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  | none
  | some (v : Value)
  | pair (a b : Value)
  | nil
  | cons (head tail : Value)
deriving Repr, DecidableEq, Inhabited

abbrev Env := List (Prod String Value)

def lookupVar : Env -> String -> Option Value
  | [], _ => none
  | (name, value) :: rest, target =>
      if name = target then some value else lookupVar rest target

def evalIntBin (f : Int -> Int -> Int) (a b : Option Value) : Option Value :=
  match a, b with
  | some (.int x), some (.int y) => some (.int (f x y))
  | _, _ => none

def evalCmp (f : Int -> Int -> Bool) (a b : Option Value) : Option Value :=
  match a, b with
  | some (.int x), some (.int y) => some (.bool (f x y))
  | _, _ => none

def evalBoolBin (f : Bool -> Bool -> Bool) (a b : Option Value) : Option Value :=
  match a, b with
  | some (.bool x), some (.bool y) => some (.bool (f x y))
  | _, _ => none

-- Layer (a): LCNF (let-normal form) expressions.

inductive LcnfExpr where
  | litInt (n : Int)
  | litBool (b : Bool)
  | litStr (s : String)
  | optNone
  | optSome (e : LcnfExpr)
  | mkPair (a b : LcnfExpr)
  | listNil
  | listCons (head tail : LcnfExpr)
  | varRef (name : String)
  | letBind (name : String) (value body : LcnfExpr)
  | ifThenElse (cond thenBranch elseBranch : LcnfExpr)
  | optCases (scrut noneBranch : LcnfExpr) (name : String) (someBranch : LcnfExpr)
  | addInt (a b : LcnfExpr)
  | subInt (a b : LcnfExpr)
  | mulInt (a b : LcnfExpr)
  | eqVal (a b : LcnfExpr)
  | ltInt (a b : LcnfExpr)
  | leInt (a b : LcnfExpr)
  | gtInt (a b : LcnfExpr)
  | geInt (a b : LcnfExpr)
  | andBool (a b : LcnfExpr)
  | orBool (a b : LcnfExpr)
  | notBool (e : LcnfExpr)
deriving Repr, DecidableEq

def evalLcnf (env : Env) : LcnfExpr -> Option Value
  | .litInt n => some (.int n)
  | .litBool b => some (.bool b)
  | .litStr s => some (.str s)
  | .optNone => some .none
  | .optSome e =>
      match evalLcnf env e with
      | some v => some (.some v)
      | none => none
  | .mkPair a b =>
      match evalLcnf env a, evalLcnf env b with
      | some x, some y => some (.pair x y)
      | _, _ => none
  | .listNil => some .nil
  | .listCons h t =>
      match evalLcnf env h, evalLcnf env t with
      | some x, some xs => some (.cons x xs)
      | _, _ => none
  | .varRef name => lookupVar env name
  | .letBind name value body =>
      match evalLcnf env value with
      | some v => evalLcnf ((name, v) :: env) body
      | none => none
  | .ifThenElse c t f =>
      match evalLcnf env c with
      | some (.bool true) => evalLcnf env t
      | some (.bool false) => evalLcnf env f
      | _ => none
  | .optCases scrut noneBranch name someBranch =>
      match evalLcnf env scrut with
      | some .none => evalLcnf env noneBranch
      | some (.some v) => evalLcnf ((name, v) :: env) someBranch
      | _ => none
  | .addInt a b => evalIntBin (fun x y => x + y) (evalLcnf env a) (evalLcnf env b)
  | .subInt a b => evalIntBin (fun x y => x - y) (evalLcnf env a) (evalLcnf env b)
  | .mulInt a b => evalIntBin (fun x y => x * y) (evalLcnf env a) (evalLcnf env b)
  | .eqVal a b =>
      match evalLcnf env a, evalLcnf env b with
      | some x, some y => some (.bool (decide (x = y)))
      | _, _ => none
  | .ltInt a b => evalCmp (fun x y => decide (x < y)) (evalLcnf env a) (evalLcnf env b)
  | .leInt a b => evalCmp (fun x y => decide (x <= y)) (evalLcnf env a) (evalLcnf env b)
  | .gtInt a b => evalCmp (fun x y => decide (x > y)) (evalLcnf env a) (evalLcnf env b)
  | .geInt a b => evalCmp (fun x y => decide (x >= y)) (evalLcnf env a) (evalLcnf env b)
  | .andBool a b => evalBoolBin (fun x y => x && y) (evalLcnf env a) (evalLcnf env b)
  | .orBool a b => evalBoolBin (fun x y => x || y) (evalLcnf env a) (evalLcnf env b)
  | .notBool e =>
      match evalLcnf env e with
      | some (.bool b) => some (.bool (!b))
      | _ => none

-- Layer (b): Core expressions.

inductive CoreExpr where
  | litInt (n : Int)
  | litBool (b : Bool)
  | litStr (s : String)
  | optNone
  | optSome (e : CoreExpr)
  | mkPair (a b : CoreExpr)
  | listNil
  | listCons (head tail : CoreExpr)
  | varRef (name : String)
  | letBind (name : String) (value body : CoreExpr)
  | ifThenElse (cond thenBranch elseBranch : CoreExpr)
  | optCases (scrut noneBranch : CoreExpr) (name : String) (someBranch : CoreExpr)
  | addInt (a b : CoreExpr)
  | subInt (a b : CoreExpr)
  | mulInt (a b : CoreExpr)
  | eqVal (a b : CoreExpr)
  | ltInt (a b : CoreExpr)
  | leInt (a b : CoreExpr)
  | gtInt (a b : CoreExpr)
  | geInt (a b : CoreExpr)
  | andBool (a b : CoreExpr)
  | orBool (a b : CoreExpr)
  | notBool (e : CoreExpr)
deriving Repr, DecidableEq

def lowerLcnfToCore : LcnfExpr -> CoreExpr
  | .litInt n => .litInt n
  | .litBool b => .litBool b
  | .litStr s => .litStr s
  | .optNone => .optNone
  | .optSome e => .optSome (lowerLcnfToCore e)
  | .mkPair a b => .mkPair (lowerLcnfToCore a) (lowerLcnfToCore b)
  | .listNil => .listNil
  | .listCons h t => .listCons (lowerLcnfToCore h) (lowerLcnfToCore t)
  | .varRef name => .varRef name
  | .letBind name v b => .letBind name (lowerLcnfToCore v) (lowerLcnfToCore b)
  | .ifThenElse c t f => .ifThenElse (lowerLcnfToCore c) (lowerLcnfToCore t) (lowerLcnfToCore f)
  | .optCases s n name someBr => .optCases (lowerLcnfToCore s) (lowerLcnfToCore n) name (lowerLcnfToCore someBr)
  | .addInt a b => .addInt (lowerLcnfToCore a) (lowerLcnfToCore b)
  | .subInt a b => .subInt (lowerLcnfToCore a) (lowerLcnfToCore b)
  | .mulInt a b => .mulInt (lowerLcnfToCore a) (lowerLcnfToCore b)
  | .eqVal a b => .eqVal (lowerLcnfToCore a) (lowerLcnfToCore b)
  | .ltInt a b => .ltInt (lowerLcnfToCore a) (lowerLcnfToCore b)
  | .leInt a b => .leInt (lowerLcnfToCore a) (lowerLcnfToCore b)
  | .gtInt a b => .gtInt (lowerLcnfToCore a) (lowerLcnfToCore b)
  | .geInt a b => .geInt (lowerLcnfToCore a) (lowerLcnfToCore b)
  | .andBool a b => .andBool (lowerLcnfToCore a) (lowerLcnfToCore b)
  | .orBool a b => .orBool (lowerLcnfToCore a) (lowerLcnfToCore b)
  | .notBool e => .notBool (lowerLcnfToCore e)

def evalCore (env : Env) : CoreExpr -> Option Value
  | .litInt n => some (.int n)
  | .litBool b => some (.bool b)
  | .litStr s => some (.str s)
  | .optNone => some .none
  | .optSome e =>
      match evalCore env e with
      | some v => some (.some v)
      | none => none
  | .mkPair a b =>
      match evalCore env a, evalCore env b with
      | some x, some y => some (.pair x y)
      | _, _ => none
  | .listNil => some .nil
  | .listCons h t =>
      match evalCore env h, evalCore env t with
      | some x, some xs => some (.cons x xs)
      | _, _ => none
  | .varRef name => lookupVar env name
  | .letBind name value body =>
      match evalCore env value with
      | some v => evalCore ((name, v) :: env) body
      | none => none
  | .ifThenElse c t f =>
      match evalCore env c with
      | some (.bool true) => evalCore env t
      | some (.bool false) => evalCore env f
      | _ => none
  | .optCases scrut noneBranch name someBranch =>
      match evalCore env scrut with
      | some .none => evalCore env noneBranch
      | some (.some v) => evalCore ((name, v) :: env) someBranch
      | _ => none
  | .addInt a b => evalIntBin (fun x y => x + y) (evalCore env a) (evalCore env b)
  | .subInt a b => evalIntBin (fun x y => x - y) (evalCore env a) (evalCore env b)
  | .mulInt a b => evalIntBin (fun x y => x * y) (evalCore env a) (evalCore env b)
  | .eqVal a b =>
      match evalCore env a, evalCore env b with
      | some x, some y => some (.bool (decide (x = y)))
      | _, _ => none
  | .ltInt a b => evalCmp (fun x y => decide (x < y)) (evalCore env a) (evalCore env b)
  | .leInt a b => evalCmp (fun x y => decide (x <= y)) (evalCore env a) (evalCore env b)
  | .gtInt a b => evalCmp (fun x y => decide (x > y)) (evalCore env a) (evalCore env b)
  | .geInt a b => evalCmp (fun x y => decide (x >= y)) (evalCore env a) (evalCore env b)
  | .andBool a b => evalBoolBin (fun x y => x && y) (evalCore env a) (evalCore env b)
  | .orBool a b => evalBoolBin (fun x y => x || y) (evalCore env a) (evalCore env b)
  | .notBool e =>
      match evalCore env e with
      | some (.bool b) => some (.bool (!b))
      | _ => none

-- Layer (c): Ruby AST, evaluator, total canonical printer, total parser.

inductive RubyAst where
  | litInt (n : Int)
  | litBool (b : Bool)
  | litStr (s : String)
  | optNone
  | optSome (e : RubyAst)
  | mkPair (a b : RubyAst)
  | listNil
  | listCons (head tail : RubyAst)
  | varRef (name : String)
  | letBind (name : String) (value body : RubyAst)
  | ifThenElse (cond thenBranch elseBranch : RubyAst)
  | optCases (scrut noneBranch : RubyAst) (name : String) (someBranch : RubyAst)
  | addInt (a b : RubyAst)
  | subInt (a b : RubyAst)
  | mulInt (a b : RubyAst)
  | eqVal (a b : RubyAst)
  | ltInt (a b : RubyAst)
  | leInt (a b : RubyAst)
  | gtInt (a b : RubyAst)
  | geInt (a b : RubyAst)
  | andBool (a b : RubyAst)
  | orBool (a b : RubyAst)
  | notBool (e : RubyAst)
deriving Repr, DecidableEq

def compileCoreToRuby : CoreExpr -> RubyAst
  | .litInt n => .litInt n
  | .litBool b => .litBool b
  | .litStr s => .litStr s
  | .optNone => .optNone
  | .optSome e => .optSome (compileCoreToRuby e)
  | .mkPair a b => .mkPair (compileCoreToRuby a) (compileCoreToRuby b)
  | .listNil => .listNil
  | .listCons h t => .listCons (compileCoreToRuby h) (compileCoreToRuby t)
  | .varRef name => .varRef name
  | .letBind name v b => .letBind name (compileCoreToRuby v) (compileCoreToRuby b)
  | .ifThenElse c t f => .ifThenElse (compileCoreToRuby c) (compileCoreToRuby t) (compileCoreToRuby f)
  | .optCases s n name someBr => .optCases (compileCoreToRuby s) (compileCoreToRuby n) name (compileCoreToRuby someBr)
  | .addInt a b => .addInt (compileCoreToRuby a) (compileCoreToRuby b)
  | .subInt a b => .subInt (compileCoreToRuby a) (compileCoreToRuby b)
  | .mulInt a b => .mulInt (compileCoreToRuby a) (compileCoreToRuby b)
  | .eqVal a b => .eqVal (compileCoreToRuby a) (compileCoreToRuby b)
  | .ltInt a b => .ltInt (compileCoreToRuby a) (compileCoreToRuby b)
  | .leInt a b => .leInt (compileCoreToRuby a) (compileCoreToRuby b)
  | .gtInt a b => .gtInt (compileCoreToRuby a) (compileCoreToRuby b)
  | .geInt a b => .geInt (compileCoreToRuby a) (compileCoreToRuby b)
  | .andBool a b => .andBool (compileCoreToRuby a) (compileCoreToRuby b)
  | .orBool a b => .orBool (compileCoreToRuby a) (compileCoreToRuby b)
  | .notBool e => .notBool (compileCoreToRuby e)

def evalRuby (env : Env) : RubyAst -> Option Value
  | .litInt n => some (.int n)
  | .litBool b => some (.bool b)
  | .litStr s => some (.str s)
  | .optNone => some .none
  | .optSome e =>
      match evalRuby env e with
      | some v => some (.some v)
      | none => none
  | .mkPair a b =>
      match evalRuby env a, evalRuby env b with
      | some x, some y => some (.pair x y)
      | _, _ => none
  | .listNil => some .nil
  | .listCons h t =>
      match evalRuby env h, evalRuby env t with
      | some x, some xs => some (.cons x xs)
      | _, _ => none
  | .varRef name => lookupVar env name
  | .letBind name value body =>
      match evalRuby env value with
      | some v => evalRuby ((name, v) :: env) body
      | none => none
  | .ifThenElse c t f =>
      match evalRuby env c with
      | some (.bool true) => evalRuby env t
      | some (.bool false) => evalRuby env f
      | _ => none
  | .optCases scrut noneBranch name someBranch =>
      match evalRuby env scrut with
      | some .none => evalRuby env noneBranch
      | some (.some v) => evalRuby ((name, v) :: env) someBranch
      | _ => none
  | .addInt a b => evalIntBin (fun x y => x + y) (evalRuby env a) (evalRuby env b)
  | .subInt a b => evalIntBin (fun x y => x - y) (evalRuby env a) (evalRuby env b)
  | .mulInt a b => evalIntBin (fun x y => x * y) (evalRuby env a) (evalRuby env b)
  | .eqVal a b =>
      match evalRuby env a, evalRuby env b with
      | some x, some y => some (.bool (decide (x = y)))
      | _, _ => none
  | .ltInt a b => evalCmp (fun x y => decide (x < y)) (evalRuby env a) (evalRuby env b)
  | .leInt a b => evalCmp (fun x y => decide (x <= y)) (evalRuby env a) (evalRuby env b)
  | .gtInt a b => evalCmp (fun x y => decide (x > y)) (evalRuby env a) (evalRuby env b)
  | .geInt a b => evalCmp (fun x y => decide (x >= y)) (evalRuby env a) (evalRuby env b)
  | .andBool a b => evalBoolBin (fun x y => x && y) (evalRuby env a) (evalRuby env b)
  | .orBool a b => evalBoolBin (fun x y => x || y) (evalRuby env a) (evalRuby env b)
  | .notBool e =>
      match evalRuby env e with
      | some (.bool b) => some (.bool (!b))
      | _ => none

def strChars (s : String) : List Char := s.toList

def encodeChars : List Char -> List Char
  | [] => []
  | c :: rest => List.replicate c.toNat 'x' ++ (',' :: encodeChars rest)

def encodeInt : Int -> List Char
  | Int.ofNat n => '+' :: List.replicate n 'x'
  | Int.negSucc n => '-' :: List.replicate (n + 1) 'x'

def quoteEncoded (cs : List Char) : List Char :=
  '"' :: (encodeChars cs ++ ['.', '"'])

def readTagAux : List Char -> List Char -> Option (Prod (List Char) (List Char))
  | [], _ => none
  | c :: rest, acc =>
      if c = '(' then some (acc.reverse, rest)
      else readTagAux rest (c :: acc)

inductive Tag where
  | intT | boolT | strT | noneT | someT | pairT | nilT | consT | varT
  | letT | ifT | casesT | addT | subT | mulT | eqT | ltT | leT | gtT | geT
  | andT | orT | notT
  deriving DecidableEq, Repr

def tagOf (cs : List Char) : Option Tag :=
  if cs = strChars "__cap_int" then some .intT
  else if cs = strChars "__cap_bool" then some .boolT
  else if cs = strChars "__cap_str" then some .strT
  else if cs = strChars "__cap_none" then some .noneT
  else if cs = strChars "__cap_some" then some .someT
  else if cs = strChars "__cap_pair" then some .pairT
  else if cs = strChars "__cap_nil" then some .nilT
  else if cs = strChars "__cap_cons" then some .consT
  else if cs = strChars "__cap_var" then some .varT
  else if cs = strChars "__cap_let" then some .letT
  else if cs = strChars "__cap_if" then some .ifT
  else if cs = strChars "__cap_cases" then some .casesT
  else if cs = strChars "__cap_add" then some .addT
  else if cs = strChars "__cap_sub" then some .subT
  else if cs = strChars "__cap_mul" then some .mulT
  else if cs = strChars "__cap_eq" then some .eqT
  else if cs = strChars "__cap_lt" then some .ltT
  else if cs = strChars "__cap_le" then some .leT
  else if cs = strChars "__cap_gt" then some .gtT
  else if cs = strChars "__cap_ge" then some .geT
  else if cs = strChars "__cap_and" then some .andT
  else if cs = strChars "__cap_or" then some .orT
  else if cs = strChars "__cap_not" then some .notT
  else none

def printRubyChars : RubyAst -> List Char
  | .litInt n => strChars "__cap_int(\"" ++ encodeInt n ++ strChars "\")"
  | .litBool b =>
      strChars "__cap_bool(" ++ (if b then strChars "true)" else strChars "false)")
  | .litStr s => strChars "__cap_str(" ++ quoteEncoded s.toList ++ strChars ")"
  | .optNone => strChars "__cap_none()"
  | .optSome e => strChars "__cap_some(" ++ printRubyChars e ++ strChars ")"
  | .mkPair a b =>
      strChars "__cap_pair(" ++ printRubyChars a ++ strChars ", " ++
        printRubyChars b ++ strChars ")"
  | .listNil => strChars "__cap_nil()"
  | .listCons h t =>
      strChars "__cap_cons(" ++ printRubyChars h ++ strChars ", " ++
        printRubyChars t ++ strChars ")"
  | .varRef name =>
      strChars "__cap_var(" ++ quoteEncoded name.toList ++ strChars ")"
  | .letBind name value body =>
      strChars "__cap_let(" ++ quoteEncoded name.toList ++ strChars ", " ++
        printRubyChars value ++ strChars ", ->(__env) { " ++
        printRubyChars body ++ strChars " })"
  | .ifThenElse c t f =>
      strChars "__cap_if(" ++ printRubyChars c ++ strChars ", ->(__env) { " ++
        printRubyChars t ++ strChars " }, ->(__env) { " ++
        printRubyChars f ++ strChars " })"
  | .optCases scrut noneBranch name someBranch =>
      strChars "__cap_cases(" ++ printRubyChars scrut ++ strChars ", " ++
        quoteEncoded name.toList ++ strChars ", ->(__env) { " ++
        printRubyChars noneBranch ++ strChars " }, ->(__env) { " ++
        printRubyChars someBranch ++ strChars " })"
  | .addInt a b =>
      strChars "__cap_add(" ++ printRubyChars a ++ strChars ", " ++
        printRubyChars b ++ strChars ")"
  | .subInt a b =>
      strChars "__cap_sub(" ++ printRubyChars a ++ strChars ", " ++
        printRubyChars b ++ strChars ")"
  | .mulInt a b =>
      strChars "__cap_mul(" ++ printRubyChars a ++ strChars ", " ++
        printRubyChars b ++ strChars ")"
  | .eqVal a b =>
      strChars "__cap_eq(" ++ printRubyChars a ++ strChars ", " ++
        printRubyChars b ++ strChars ")"
  | .ltInt a b =>
      strChars "__cap_lt(" ++ printRubyChars a ++ strChars ", " ++
        printRubyChars b ++ strChars ")"
  | .leInt a b =>
      strChars "__cap_le(" ++ printRubyChars a ++ strChars ", " ++
        printRubyChars b ++ strChars ")"
  | .gtInt a b =>
      strChars "__cap_gt(" ++ printRubyChars a ++ strChars ", " ++
        printRubyChars b ++ strChars ")"
  | .geInt a b =>
      strChars "__cap_ge(" ++ printRubyChars a ++ strChars ", " ++
        printRubyChars b ++ strChars ")"
  | .andBool a b =>
      strChars "__cap_and(" ++ printRubyChars a ++ strChars ", " ++
        printRubyChars b ++ strChars ")"
  | .orBool a b =>
      strChars "__cap_or(" ++ printRubyChars a ++ strChars ", " ++
        printRubyChars b ++ strChars ")"
  | .notBool e => strChars "__cap_not(" ++ printRubyChars e ++ strChars ")"

def printRuby (ast : RubyAst) : String := String.ofList (printRubyChars ast)

def consume : List Char -> List Char -> Option (List Char)
  | [], cs => some cs
  | c :: pat, c' :: cs => if c = c' then consume pat cs else none
  | _ :: _, [] => none

def countX : List Char -> Nat -> Prod Nat (List Char)
  | [], acc => (acc, [])
  | 'x' :: rest, acc => countX rest (acc + 1)
  | c :: rest, acc => (acc, c :: rest)

def parseEncodedLoop : List Char -> Nat -> List Char -> Option (Prod (List Char) (List Char))
  | [], _, _ => none
  | '.' :: rest, _, out => some (out.reverse, rest)
  | ',' :: rest, code, out => parseEncodedLoop rest 0 (Char.ofNat code :: out)
  | 'x' :: rest, code, out => parseEncodedLoop rest (code + 1) out
  | _ :: _, _, _ => none

def parseQuotedChars : List Char -> Option (Prod String (List Char))
  | '"' :: rest =>
      match parseEncodedLoop rest 0 [] with
      | some (chars, rest2) =>
          match rest2 with
          | '"' :: rest3 => some (String.ofList chars, rest3)
          | _ => none
      | none => none
  | _ => none

def parseIntField : List Char -> Option (Prod Int (List Char))
  | '"' :: '+' :: rest =>
      let r := countX rest 0
      match r.2 with
      | '"' :: ')' :: rest2 => some (Int.ofNat r.1, rest2)
      | _ => none
  | '"' :: '-' :: rest =>
      let r := countX rest 0
      match r.2 with
      | '"' :: ')' :: rest2 =>
          match r.1 with
          | 0 => none
          | Nat.succ k => some (Int.negSucc k, rest2)
      | _ => none
  | _ => none

def parseBoolField : List Char -> Option (Prod Bool (List Char))
  | cs =>
      match consume (strChars "true)") cs with
      | some rest => some (true, rest)
      | none =>
          match consume (strChars "false)") cs with
          | some rest => some (false, rest)
          | none => none

def parseExpr : Nat -> List Char -> Option (Prod RubyAst (List Char))
  | 0, _ => none
  | Nat.succ fuel, cs =>
      match readTagAux cs [] with
      | none => none
      | some (tagChars, rest) =>
          match tagOf tagChars with
          | none => none
          | some tag =>
              match tag with
              | .intT =>
                  match parseIntField rest with
                  | some (n, r) => some (.litInt n, r)
                  | none => none
              | .boolT =>
                  match parseBoolField rest with
                  | some (b, r) => some (.litBool b, r)
                  | none => none
              | .strT =>
                  match parseQuotedChars rest with
                  | some (s, r) =>
                      match consume (strChars ")") r with
                      | some r2 => some (.litStr s, r2)
                      | none => none
                  | none => none
              | .noneT =>
                  match consume (strChars ")") rest with
                  | some r => some (.optNone, r)
                  | none => none
              | .someT =>
                  match parseExpr fuel rest with
                  | some (e, r) =>
                      match consume (strChars ")") r with
                      | some r2 => some (.optSome e, r2)
                      | none => none
                  | none => none
              | .pairT =>
                  match parseExpr fuel rest with
                  | some (a, r1) =>
                      match consume (strChars ", ") r1 with
                      | some r2 =>
                          match parseExpr fuel r2 with
                          | some (b, r3) =>
                              match consume (strChars ")") r3 with
                              | some r4 => some (.mkPair a b, r4)
                              | none => none
                          | none => none
                      | none => none
                  | none => none
              | .nilT =>
                  match consume (strChars ")") rest with
                  | some r => some (.listNil, r)
                  | none => none
              | .consT =>
                  match parseExpr fuel rest with
                  | some (h, r1) =>
                      match consume (strChars ", ") r1 with
                      | some r2 =>
                          match parseExpr fuel r2 with
                          | some (t, r3) =>
                              match consume (strChars ")") r3 with
                              | some r4 => some (.listCons h t, r4)
                              | none => none
                          | none => none
                      | none => none
                  | none => none
              | .varT =>
                  match parseQuotedChars rest with
                  | some (name, r1) =>
                      match consume (strChars ")") r1 with
                      | some r2 => some (.varRef name, r2)
                      | none => none
                  | none => none
              | .letT =>
                  match parseQuotedChars rest with
                  | some (name, r1) =>
                      match consume (strChars ", ") r1 with
                      | some r2 =>
                          match parseExpr fuel r2 with
                          | some (value, r3) =>
                              match consume (strChars ", ->(__env) { ") r3 with
                              | some r4 =>
                                  match parseExpr fuel r4 with
                                  | some (body, r5) =>
                                      match consume (strChars " })") r5 with
                                      | some r6 => some (.letBind name value body, r6)
                                      | none => none
                                  | none => none
                              | none => none
                          | none => none
                      | none => none
                  | none => none
              | .ifT =>
                  match parseExpr fuel rest with
                  | some (c, r1) =>
                      match consume (strChars ", ->(__env) { ") r1 with
                      | some r2 =>
                          match parseExpr fuel r2 with
                          | some (t, r3) =>
                              match consume (strChars " }, ->(__env) { ") r3 with
                              | some r4 =>
                                  match parseExpr fuel r4 with
                                  | some (f, r5) =>
                                      match consume (strChars " })") r5 with
                                      | some r6 => some (.ifThenElse c t f, r6)
                                      | none => none
                                  | none => none
                              | none => none
                          | none => none
                      | none => none
                  | none => none
              | .casesT =>
                  match parseExpr fuel rest with
                  | some (scrut, r1) =>
                      match consume (strChars ", ") r1 with
                      | some r2 =>
                          match parseQuotedChars r2 with
                          | some (name, r3) =>
                              match consume (strChars ", ->(__env) { ") r3 with
                              | some r4 =>
                                  match parseExpr fuel r4 with
                                  | some (noneBranch, r5) =>
                                      match consume (strChars " }, ->(__env) { ") r5 with
                                      | some r6 =>
                                          match parseExpr fuel r6 with
                                          | some (someBranch, r7) =>
                                              match consume (strChars " })") r7 with
                                              | some r8 => some (.optCases scrut noneBranch name someBranch, r8)
                                              | none => none
                                          | none => none
                                      | none => none
                                  | none => none
                              | none => none
                          | none => none
                      | none => none
                  | none => none
              | .addT =>
                  match parseExpr fuel rest with
                  | some (a, r1) =>
                      match consume (strChars ", ") r1 with
                      | some r2 =>
                          match parseExpr fuel r2 with
                          | some (b, r3) =>
                              match consume (strChars ")") r3 with
                              | some r4 => some (.addInt a b, r4)
                              | none => none
                          | none => none
                      | none => none
                  | none => none
              | .subT =>
                  match parseExpr fuel rest with
                  | some (a, r1) =>
                      match consume (strChars ", ") r1 with
                      | some r2 =>
                          match parseExpr fuel r2 with
                          | some (b, r3) =>
                              match consume (strChars ")") r3 with
                              | some r4 => some (.subInt a b, r4)
                              | none => none
                          | none => none
                      | none => none
                  | none => none
              | .mulT =>
                  match parseExpr fuel rest with
                  | some (a, r1) =>
                      match consume (strChars ", ") r1 with
                      | some r2 =>
                          match parseExpr fuel r2 with
                          | some (b, r3) =>
                              match consume (strChars ")") r3 with
                              | some r4 => some (.mulInt a b, r4)
                              | none => none
                          | none => none
                      | none => none
                  | none => none
              | .eqT =>
                  match parseExpr fuel rest with
                  | some (a, r1) =>
                      match consume (strChars ", ") r1 with
                      | some r2 =>
                          match parseExpr fuel r2 with
                          | some (b, r3) =>
                              match consume (strChars ")") r3 with
                              | some r4 => some (.eqVal a b, r4)
                              | none => none
                          | none => none
                      | none => none
                  | none => none
              | .ltT =>
                  match parseExpr fuel rest with
                  | some (a, r1) =>
                      match consume (strChars ", ") r1 with
                      | some r2 =>
                          match parseExpr fuel r2 with
                          | some (b, r3) =>
                              match consume (strChars ")") r3 with
                              | some r4 => some (.ltInt a b, r4)
                              | none => none
                          | none => none
                      | none => none
                  | none => none
              | .leT =>
                  match parseExpr fuel rest with
                  | some (a, r1) =>
                      match consume (strChars ", ") r1 with
                      | some r2 =>
                          match parseExpr fuel r2 with
                          | some (b, r3) =>
                              match consume (strChars ")") r3 with
                              | some r4 => some (.leInt a b, r4)
                              | none => none
                          | none => none
                      | none => none
                  | none => none
              | .gtT =>
                  match parseExpr fuel rest with
                  | some (a, r1) =>
                      match consume (strChars ", ") r1 with
                      | some r2 =>
                          match parseExpr fuel r2 with
                          | some (b, r3) =>
                              match consume (strChars ")") r3 with
                              | some r4 => some (.gtInt a b, r4)
                              | none => none
                          | none => none
                      | none => none
                  | none => none
              | .geT =>
                  match parseExpr fuel rest with
                  | some (a, r1) =>
                      match consume (strChars ", ") r1 with
                      | some r2 =>
                          match parseExpr fuel r2 with
                          | some (b, r3) =>
                              match consume (strChars ")") r3 with
                              | some r4 => some (.geInt a b, r4)
                              | none => none
                          | none => none
                      | none => none
                  | none => none
              | .andT =>
                  match parseExpr fuel rest with
                  | some (a, r1) =>
                      match consume (strChars ", ") r1 with
                      | some r2 =>
                          match parseExpr fuel r2 with
                          | some (b, r3) =>
                              match consume (strChars ")") r3 with
                              | some r4 => some (.andBool a b, r4)
                              | none => none
                          | none => none
                      | none => none
                  | none => none
              | .orT =>
                  match parseExpr fuel rest with
                  | some (a, r1) =>
                      match consume (strChars ", ") r1 with
                      | some r2 =>
                          match parseExpr fuel r2 with
                          | some (b, r3) =>
                              match consume (strChars ")") r3 with
                              | some r4 => some (.orBool a b, r4)
                              | none => none
                          | none => none
                      | none => none
                  | none => none
              | .notT =>
                  match parseExpr fuel rest with
                  | some (e, r1) =>
                      match consume (strChars ")") r1 with
                      | some r2 => some (.notBool e, r2)
                      | none => none
                  | none => none

def parseRuby (s : String) : Option RubyAst :=
  match parseExpr (s.toList.length + 1) s.toList with
  | some (ast, rest) => if rest.isEmpty then some ast else none
  | none => none

theorem consume_self (pat rest : List Char) : consume pat (pat ++ rest) = some rest := by
  induction pat with
  | nil => rfl
  | cons c cs ih => simp [consume, ih]

theorem countX_replicate_quote (n acc : Nat) (rest : List Char) :
    countX (List.replicate n 'x' ++ '"' :: rest) acc = (n + acc, '"' :: rest) := by
  induction n generalizing acc with
  | zero => simp [countX]
  | succ n ih =>
      have h : (n + 1) + acc = n + (acc + 1) := by omega
      simp [List.replicate_succ, countX, ih, h]

theorem parseIntField_encode (n : Int) (rest : List Char) :
    parseIntField ('"' :: (encodeInt n ++ '"' :: ')' :: rest)) = some (n, rest) := by
  cases n with
  | ofNat m =>
      simp [encodeInt, parseIntField, countX_replicate_quote]
  | negSucc k =>
      simp [encodeInt, parseIntField, countX_replicate_quote]

theorem parseBoolField_true (rest : List Char) :
    parseBoolField ('t' :: 'r' :: 'u' :: 'e' :: ')' :: rest) = some (true, rest) := by
  simp [parseBoolField, consume, strChars]

theorem parseBoolField_false (rest : List Char) :
    parseBoolField ('f' :: 'a' :: 'l' :: 's' :: 'e' :: ')' :: rest) = some (false, rest) := by
  simp [parseBoolField, consume, strChars]

theorem parseEncodedLoop_x (n acc : Nat) (out rest : List Char) :
    parseEncodedLoop (List.replicate n 'x' ++ ',' :: rest) acc out =
      parseEncodedLoop rest 0 (Char.ofNat (acc + n) :: out) := by
  induction n generalizing acc out with
  | zero => simp [parseEncodedLoop]
  | succ n ih =>
      have h : (acc + 1) + n = acc + (n + 1) := by omega
      simp [List.replicate_succ, parseEncodedLoop, ih, h]

theorem parseEncodedLoop_encode (cs out : List Char) (rest : List Char) :
    parseEncodedLoop (encodeChars cs ++ '.' :: rest) 0 out =
      some (out.reverse ++ cs, rest) := by
  induction cs generalizing out with
  | nil => simp [encodeChars, parseEncodedLoop]
  | cons c cs ih =>
      simp [encodeChars, parseEncodedLoop_x, Char.ofNat_toNat, ih]

theorem parseQuotedChars_encode (cs : List Char) (rest : List Char) :
    parseQuotedChars ('"' :: (encodeChars cs ++ '.' :: '"' :: rest)) =
      some (String.ofList cs, rest) := by
  simp [parseQuotedChars, parseEncodedLoop_encode]

theorem parseQuotedString_encode (s : String) (rest : List Char) :
    parseQuotedChars ('"' :: (encodeChars s.toList ++ '.' :: '"' :: rest)) =
      some (s, rest) := by
  simp [parseQuotedChars_encode, String.ofList_toList]

def astHeight : RubyAst -> Nat
  | .litInt _ => 1
  | .litBool _ => 1
  | .litStr _ => 1
  | .optNone => 1
  | .optSome e => astHeight e + 1
  | .mkPair a b => astHeight a + astHeight b + 1
  | .listNil => 1
  | .listCons h t => astHeight h + astHeight t + 1
  | .varRef _ => 1
  | .letBind _ v b => astHeight v + astHeight b + 1
  | .ifThenElse c t f => astHeight c + astHeight t + astHeight f + 1
  | .optCases s n _ someBr => astHeight s + astHeight n + astHeight someBr + 1
  | .addInt a b => astHeight a + astHeight b + 1
  | .subInt a b => astHeight a + astHeight b + 1
  | .mulInt a b => astHeight a + astHeight b + 1
  | .eqVal a b => astHeight a + astHeight b + 1
  | .ltInt a b => astHeight a + astHeight b + 1
  | .leInt a b => astHeight a + astHeight b + 1
  | .gtInt a b => astHeight a + astHeight b + 1
  | .geInt a b => astHeight a + astHeight b + 1
  | .andBool a b => astHeight a + astHeight b + 1
  | .orBool a b => astHeight a + astHeight b + 1
  | .notBool e => astHeight e + 1

theorem parseExpr_print (ast : RubyAst) :
    forall (fuel : Nat) (rest : List Char),
      astHeight ast <= fuel ->
      parseExpr fuel (printRubyChars ast ++ rest) = some (ast, rest) := by
  induction ast with
| litInt n =>
    intro fuel rest h
    cases fuel with
    | zero => simp [astHeight] at h
    | succ f =>
        simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf,
          parseIntField_encode]
| litBool b =>
    intro fuel rest h
    cases fuel with
    | zero => simp [astHeight] at h
    | succ f =>
        cases b with
        | true =>
            simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf,
              parseBoolField_true]
        | false =>
            simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf,
              parseBoolField_false]
| litStr s =>
    intro fuel rest h
    cases fuel with
    | zero => simp [astHeight] at h
    | succ f =>
        simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf,
          quoteEncoded, parseQuotedString_encode, consume]
| optNone =>
    intro fuel rest h
    cases fuel with
    | zero => simp [astHeight] at h
    | succ f =>
        simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf, consume]
| optSome e ih =>
    intro fuel rest h
    cases fuel with
    | zero => simp [astHeight] at h
    | succ f =>
        have he : astHeight e <= f := by simp [astHeight] at h; omega
        simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf]
        rw [ih f (')' :: (rest)) he]
        simp [consume]
| mkPair a b iha ihb =>
    intro fuel rest h
    cases fuel with
    | zero => simp [astHeight] at h
    | succ f =>
        have ha : astHeight a <= f := by simp [astHeight] at h; omega
        have hb : astHeight b <= f := by simp [astHeight] at h; omega
        simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf]
        rw [iha f (',' :: ' ' :: ((printRubyChars b ++ ')' :: (rest)))) ha]
        simp [consume]
        rw [ihb f (')' :: (rest)) hb]
        simp [consume]
| listNil =>
    intro fuel rest h
    cases fuel with
    | zero => simp [astHeight] at h
    | succ f =>
        simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf, consume]
| listCons hd tl ihh iht =>
    intro fuel rest h0
    cases fuel with
    | zero => simp [astHeight] at h0
    | succ f =>
        have hh : astHeight hd <= f := by simp [astHeight] at h0; omega
        have ht : astHeight tl <= f := by simp [astHeight] at h0; omega
        simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf]
        rw [ihh f (',' :: ' ' :: ((printRubyChars tl ++ ')' :: (rest)))) hh]
        simp [consume]
        rw [iht f (')' :: (rest)) ht]
        simp [consume]
| varRef name =>
    intro fuel rest h
    cases fuel with
    | zero => simp [astHeight] at h
    | succ f =>
        simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf,
          quoteEncoded, parseQuotedString_encode, consume]
| letBind name value body ihv ihb =>
    intro fuel rest h
    cases fuel with
    | zero => simp [astHeight] at h
    | succ f =>
        have hv : astHeight value <= f := by simp [astHeight] at h; omega
        have hb : astHeight body <= f := by simp [astHeight] at h; omega
        simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf,
          quoteEncoded, parseQuotedString_encode, consume]
        rw [ihv f (',' :: ' ' :: '-' :: '>' :: '(' :: '_' :: '_' :: 'e' :: 'n' :: 'v' :: ')' :: ' ' :: '{' :: ' ' :: ((printRubyChars body ++ ' ' :: '}' :: ')' :: (rest)))) hv]
        simp [consume]
        rw [ihb f (' ' :: '}' :: ')' :: (rest)) hb]
        simp [consume]
| ifThenElse c t fbr ihc iht ihf =>
    intro fuel rest h
    cases fuel with
    | zero => simp [astHeight] at h
    | succ f =>
        have hc : astHeight c <= f := by simp [astHeight] at h; omega
        have ht : astHeight t <= f := by simp [astHeight] at h; omega
        have hf : astHeight fbr <= f := by simp [astHeight] at h; omega
        simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf]
        rw [ihc f (',' :: ' ' :: '-' :: '>' :: '(' :: '_' :: '_' :: 'e' :: 'n' :: 'v' :: ')' :: ' ' :: '{' :: ' ' :: ((printRubyChars t ++ ' ' :: '}' :: ',' :: ' ' :: '-' :: '>' :: '(' :: '_' :: '_' :: 'e' :: 'n' :: 'v' :: ')' :: ' ' :: '{' :: ' ' :: ((printRubyChars fbr ++ ' ' :: '}' :: ')' :: (rest)))))) hc]
        simp [consume]
        rw [iht f (' ' :: '}' :: ',' :: ' ' :: '-' :: '>' :: '(' :: '_' :: '_' :: 'e' :: 'n' :: 'v' :: ')' :: ' ' :: '{' :: ' ' :: ((printRubyChars fbr ++ ' ' :: '}' :: ')' :: (rest)))) ht]
        simp [consume]
        rw [ihf f (' ' :: '}' :: ')' :: (rest)) hf]
        simp [consume]
| optCases scrut noneBranch name someBranch ihs ihn ihsome =>
    intro fuel rest h
    cases fuel with
    | zero => simp [astHeight] at h
    | succ f =>
        have hs : astHeight scrut <= f := by simp [astHeight] at h; omega
        have hn : astHeight noneBranch <= f := by simp [astHeight] at h; omega
        have hsome : astHeight someBranch <= f := by simp [astHeight] at h; omega
        simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf]
        rw [ihs f (',' :: ' ' :: ((quoteEncoded name.toList ++ ',' :: ' ' :: '-' :: '>' :: '(' :: '_' :: '_' :: 'e' :: 'n' :: 'v' :: ')' :: ' ' :: '{' :: ' ' :: ((printRubyChars noneBranch ++ ' ' :: '}' :: ',' :: ' ' :: '-' :: '>' :: '(' :: '_' :: '_' :: 'e' :: 'n' :: 'v' :: ')' :: ' ' :: '{' :: ' ' :: ((printRubyChars someBranch ++ ' ' :: '}' :: ')' :: (rest)))))))) hs]
        simp [consume, quoteEncoded, parseQuotedString_encode]
        rw [ihn f (' ' :: '}' :: ',' :: ' ' :: '-' :: '>' :: '(' :: '_' :: '_' :: 'e' :: 'n' :: 'v' :: ')' :: ' ' :: '{' :: ' ' :: ((printRubyChars someBranch ++ ' ' :: '}' :: ')' :: (rest)))) hn]
        simp [consume]
        rw [ihsome f (' ' :: '}' :: ')' :: (rest)) hsome]
        simp [consume]
| addInt a b iha ihb =>
    intro fuel rest h
    cases fuel with
    | zero => simp [astHeight] at h
    | succ f =>
        have ha : astHeight a <= f := by simp [astHeight] at h; omega
        have hb : astHeight b <= f := by simp [astHeight] at h; omega
        simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf]
        rw [iha f (',' :: ' ' :: ((printRubyChars b ++ ')' :: (rest)))) ha]
        simp [consume]
        rw [ihb f (')' :: (rest)) hb]
        simp [consume]
| subInt a b iha ihb =>
    intro fuel rest h
    cases fuel with
    | zero => simp [astHeight] at h
    | succ f =>
        have ha : astHeight a <= f := by simp [astHeight] at h; omega
        have hb : astHeight b <= f := by simp [astHeight] at h; omega
        simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf]
        rw [iha f (',' :: ' ' :: ((printRubyChars b ++ ')' :: (rest)))) ha]
        simp [consume]
        rw [ihb f (')' :: (rest)) hb]
        simp [consume]
| mulInt a b iha ihb =>
    intro fuel rest h
    cases fuel with
    | zero => simp [astHeight] at h
    | succ f =>
        have ha : astHeight a <= f := by simp [astHeight] at h; omega
        have hb : astHeight b <= f := by simp [astHeight] at h; omega
        simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf]
        rw [iha f (',' :: ' ' :: ((printRubyChars b ++ ')' :: (rest)))) ha]
        simp [consume]
        rw [ihb f (')' :: (rest)) hb]
        simp [consume]
| eqVal a b iha ihb =>
    intro fuel rest h
    cases fuel with
    | zero => simp [astHeight] at h
    | succ f =>
        have ha : astHeight a <= f := by simp [astHeight] at h; omega
        have hb : astHeight b <= f := by simp [astHeight] at h; omega
        simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf]
        rw [iha f (',' :: ' ' :: ((printRubyChars b ++ ')' :: (rest)))) ha]
        simp [consume]
        rw [ihb f (')' :: (rest)) hb]
        simp [consume]
| ltInt a b iha ihb =>
    intro fuel rest h
    cases fuel with
    | zero => simp [astHeight] at h
    | succ f =>
        have ha : astHeight a <= f := by simp [astHeight] at h; omega
        have hb : astHeight b <= f := by simp [astHeight] at h; omega
        simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf]
        rw [iha f (',' :: ' ' :: ((printRubyChars b ++ ')' :: (rest)))) ha]
        simp [consume]
        rw [ihb f (')' :: (rest)) hb]
        simp [consume]
| leInt a b iha ihb =>
    intro fuel rest h
    cases fuel with
    | zero => simp [astHeight] at h
    | succ f =>
        have ha : astHeight a <= f := by simp [astHeight] at h; omega
        have hb : astHeight b <= f := by simp [astHeight] at h; omega
        simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf]
        rw [iha f (',' :: ' ' :: ((printRubyChars b ++ ')' :: (rest)))) ha]
        simp [consume]
        rw [ihb f (')' :: (rest)) hb]
        simp [consume]
| gtInt a b iha ihb =>
    intro fuel rest h
    cases fuel with
    | zero => simp [astHeight] at h
    | succ f =>
        have ha : astHeight a <= f := by simp [astHeight] at h; omega
        have hb : astHeight b <= f := by simp [astHeight] at h; omega
        simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf]
        rw [iha f (',' :: ' ' :: ((printRubyChars b ++ ')' :: (rest)))) ha]
        simp [consume]
        rw [ihb f (')' :: (rest)) hb]
        simp [consume]
| geInt a b iha ihb =>
    intro fuel rest h
    cases fuel with
    | zero => simp [astHeight] at h
    | succ f =>
        have ha : astHeight a <= f := by simp [astHeight] at h; omega
        have hb : astHeight b <= f := by simp [astHeight] at h; omega
        simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf]
        rw [iha f (',' :: ' ' :: ((printRubyChars b ++ ')' :: (rest)))) ha]
        simp [consume]
        rw [ihb f (')' :: (rest)) hb]
        simp [consume]
| andBool a b iha ihb =>
    intro fuel rest h
    cases fuel with
    | zero => simp [astHeight] at h
    | succ f =>
        have ha : astHeight a <= f := by simp [astHeight] at h; omega
        have hb : astHeight b <= f := by simp [astHeight] at h; omega
        simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf]
        rw [iha f (',' :: ' ' :: ((printRubyChars b ++ ')' :: (rest)))) ha]
        simp [consume]
        rw [ihb f (')' :: (rest)) hb]
        simp [consume]
| orBool a b iha ihb =>
    intro fuel rest h
    cases fuel with
    | zero => simp [astHeight] at h
    | succ f =>
        have ha : astHeight a <= f := by simp [astHeight] at h; omega
        have hb : astHeight b <= f := by simp [astHeight] at h; omega
        simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf]
        rw [iha f (',' :: ' ' :: ((printRubyChars b ++ ')' :: (rest)))) ha]
        simp [consume]
        rw [ihb f (')' :: (rest)) hb]
        simp [consume]
| notBool e ih =>
    intro fuel rest h
    cases fuel with
    | zero => simp [astHeight] at h
    | succ f =>
        have he : astHeight e <= f := by simp [astHeight] at h; omega
        simp [parseExpr, printRubyChars, strChars, readTagAux, tagOf]
        rw [ih f (')' :: (rest)) he]
        simp [consume]

-- Layer (d): YARV-style stack machine bytecode.

inductive YarvOp where
  | pushInt (n : Int)
  | pushBool (b : Bool)
  | pushStr (s : String)
  | pushNone
  | pushNil
  | makeSome
  | makePair
  | makeCons
  | loadVar (name : String)
  | add
  | sub
  | mul
  | eq
  | lt
  | le
  | gt
  | ge
  | and
  | or
  | not
deriving Repr, DecidableEq

inductive YarvProg where
  | halt : YarvProg
  | op : YarvOp -> YarvProg -> YarvProg
  | seq : YarvProg -> YarvProg -> YarvProg
  | letBlock : String -> YarvProg -> YarvProg -> YarvProg
  | ifBlock : YarvProg -> YarvProg -> YarvProg -> YarvProg
  | optBlock : String -> YarvProg -> YarvProg -> YarvProg -> YarvProg
deriving Repr

def runOp (env : Env) : List Value -> YarvOp -> Option (List Value)
  | stack, .pushInt n => some (.int n :: stack)
  | stack, .pushBool b => some (.bool b :: stack)
  | stack, .pushStr s => some (.str s :: stack)
  | stack, .pushNone => some (.none :: stack)
  | stack, .pushNil => some (.nil :: stack)
  | stack, .makeSome =>
      match stack with
      | v :: rest => some (.some v :: rest)
      | [] => none
  | stack, .makePair =>
      match stack with
      | b :: a :: rest => some (.pair a b :: rest)
      | _ => none
  | stack, .makeCons =>
      match stack with
      | t :: h :: rest => some (.cons h t :: rest)
      | _ => none
  | stack, .loadVar name =>
      match lookupVar env name, stack with
      | some v, st => some (v :: st)
      | none, _ => none
  | stack, .add =>
      match stack with
      | .int b :: .int a :: rest => some (.int (a + b) :: rest)
      | _ => none
  | stack, .sub =>
      match stack with
      | .int b :: .int a :: rest => some (.int (a - b) :: rest)
      | _ => none
  | stack, .mul =>
      match stack with
      | .int b :: .int a :: rest => some (.int (a * b) :: rest)
      | _ => none
  | stack, .eq =>
      match stack with
      | b :: a :: rest => some (.bool (decide (a = b)) :: rest)
      | _ => none
  | stack, .lt =>
      match stack with
      | .int b :: .int a :: rest => some (.bool (decide (a < b)) :: rest)
      | _ => none
  | stack, .le =>
      match stack with
      | .int b :: .int a :: rest => some (.bool (decide (a <= b)) :: rest)
      | _ => none
  | stack, .gt =>
      match stack with
      | .int b :: .int a :: rest => some (.bool (decide (a > b)) :: rest)
      | _ => none
  | stack, .ge =>
      match stack with
      | .int b :: .int a :: rest => some (.bool (decide (a >= b)) :: rest)
      | _ => none
  | stack, .and =>
      match stack with
      | .bool b :: .bool a :: rest => some (.bool (a && b) :: rest)
      | _ => none
  | stack, .or =>
      match stack with
      | .bool b :: .bool a :: rest => some (.bool (a || b) :: rest)
      | _ => none
  | stack, .not =>
      match stack with
      | .bool a :: rest => some (.bool (!a) :: rest)
      | _ => none

def runProg : List Value -> Env -> YarvProg -> Option (List Value)
  | stack, _, .halt => some stack
  | stack, env, .op oper rest =>
      match runOp env stack oper with
      | some stack2 => runProg stack2 env rest
      | none => none
  | stack, env, .seq first second =>
      match runProg stack env first with
      | some stack2 => runProg stack2 env second
      | none => none
  | stack, env, .letBlock name init body =>
      match runProg stack env init with
      | some (v :: rest) => runProg rest ((name, v) :: env) body
      | _ => none
  | stack, env, .ifBlock cond thenBranch elseBranch =>
      match runProg stack env cond with
      | some (.bool true :: rest) => runProg rest env thenBranch
      | some (.bool false :: rest) => runProg rest env elseBranch
      | _ => none
  | stack, env, .optBlock name scrut noneBranch someBranch =>
      match runProg stack env scrut with
      | some (.none :: rest) => runProg rest env noneBranch
      | some (.some v :: rest) => runProg rest ((name, v) :: env) someBranch
      | _ => none

def compileRubyToYarv : RubyAst -> YarvProg
  | .litInt n => .op (.pushInt n) .halt
  | .litBool b => .op (.pushBool b) .halt
  | .litStr s => .op (.pushStr s) .halt
  | .optNone => .op .pushNone .halt
  | .optSome e => .seq (compileRubyToYarv e) (.op .makeSome .halt)
  | .mkPair a b =>
      .seq (compileRubyToYarv a) (.seq (compileRubyToYarv b) (.op .makePair .halt))
  | .listNil => .op .pushNil .halt
  | .listCons h t =>
      .seq (compileRubyToYarv h) (.seq (compileRubyToYarv t) (.op .makeCons .halt))
  | .varRef name => .op (.loadVar name) .halt
  | .letBind name value body =>
      .letBlock name (compileRubyToYarv value) (compileRubyToYarv body)
  | .ifThenElse c t f =>
      .ifBlock (compileRubyToYarv c) (compileRubyToYarv t) (compileRubyToYarv f)
  | .optCases scrut noneBranch name someBranch =>
      .optBlock name (compileRubyToYarv scrut) (compileRubyToYarv noneBranch) (compileRubyToYarv someBranch)
  | .addInt a b =>
      .seq (compileRubyToYarv a) (.seq (compileRubyToYarv b) (.op .add .halt))
  | .subInt a b =>
      .seq (compileRubyToYarv a) (.seq (compileRubyToYarv b) (.op .sub .halt))
  | .mulInt a b =>
      .seq (compileRubyToYarv a) (.seq (compileRubyToYarv b) (.op .mul .halt))
  | .eqVal a b =>
      .seq (compileRubyToYarv a) (.seq (compileRubyToYarv b) (.op .eq .halt))
  | .ltInt a b =>
      .seq (compileRubyToYarv a) (.seq (compileRubyToYarv b) (.op .lt .halt))
  | .leInt a b =>
      .seq (compileRubyToYarv a) (.seq (compileRubyToYarv b) (.op .le .halt))
  | .gtInt a b =>
      .seq (compileRubyToYarv a) (.seq (compileRubyToYarv b) (.op .gt .halt))
  | .geInt a b =>
      .seq (compileRubyToYarv a) (.seq (compileRubyToYarv b) (.op .ge .halt))
  | .andBool a b =>
      .seq (compileRubyToYarv a) (.seq (compileRubyToYarv b) (.op .and .halt))
  | .orBool a b =>
      .seq (compileRubyToYarv a) (.seq (compileRubyToYarv b) (.op .or .halt))
  | .notBool e => .seq (compileRubyToYarv e) (.op .not .halt)

def execYarv (env : Env) (p : YarvProg) : Option Value :=
  match runProg [] env p with
  | some [v] => some v
  | _ => none

theorem lcnf_to_core_refinement (env : Env) (e : LcnfExpr) :
    evalCore env (lowerLcnfToCore e) = evalLcnf env e := by
  induction e generalizing env with
  | litInt n => rfl
  | litBool b => rfl
  | litStr s => rfl
  | optNone => rfl
  | optSome e ih => simp [lowerLcnfToCore, evalCore, evalLcnf, ih]
  | mkPair a b iha ihb => simp [lowerLcnfToCore, evalCore, evalLcnf, iha, ihb]
  | listNil => rfl
  | listCons h t ihh iht => simp [lowerLcnfToCore, evalCore, evalLcnf, ihh, iht]
  | varRef name => rfl
  | letBind name value body ihv ihb =>
      simp [lowerLcnfToCore, evalCore, evalLcnf, ihv, ihb]
  | ifThenElse c t f ihc iht ihf =>
      simp [lowerLcnfToCore, evalCore, evalLcnf, ihc, iht, ihf]
  | optCases scrut noneBranch name someBranch ihs ihn ihsome =>
      simp [lowerLcnfToCore, evalCore, evalLcnf, ihs, ihn, ihsome]
  | addInt a b iha ihb => simp [lowerLcnfToCore, evalCore, evalLcnf, evalIntBin, iha, ihb]
  | subInt a b iha ihb => simp [lowerLcnfToCore, evalCore, evalLcnf, evalIntBin, iha, ihb]
  | mulInt a b iha ihb => simp [lowerLcnfToCore, evalCore, evalLcnf, evalIntBin, iha, ihb]
  | eqVal a b iha ihb => simp [lowerLcnfToCore, evalCore, evalLcnf, iha, ihb]
  | ltInt a b iha ihb => simp [lowerLcnfToCore, evalCore, evalLcnf, evalCmp, iha, ihb]
  | leInt a b iha ihb => simp [lowerLcnfToCore, evalCore, evalLcnf, evalCmp, iha, ihb]
  | gtInt a b iha ihb => simp [lowerLcnfToCore, evalCore, evalLcnf, evalCmp, iha, ihb]
  | geInt a b iha ihb => simp [lowerLcnfToCore, evalCore, evalLcnf, evalCmp, iha, ihb]
  | andBool a b iha ihb => simp [lowerLcnfToCore, evalCore, evalLcnf, evalBoolBin, iha, ihb]
  | orBool a b iha ihb => simp [lowerLcnfToCore, evalCore, evalLcnf, evalBoolBin, iha, ihb]
  | notBool e ih => simp [lowerLcnfToCore, evalCore, evalLcnf, ih]

theorem core_to_ruby_ast_refinement (env : Env) (e : CoreExpr) :
    evalRuby env (compileCoreToRuby e) = evalCore env e := by
  induction e generalizing env with
  | litInt n => rfl
  | litBool b => rfl
  | litStr s => rfl
  | optNone => rfl
  | optSome e ih => simp [compileCoreToRuby, evalCore, evalRuby, ih]
  | mkPair a b iha ihb => simp [compileCoreToRuby, evalCore, evalRuby, iha, ihb]
  | listNil => rfl
  | listCons h t ihh iht => simp [compileCoreToRuby, evalCore, evalRuby, ihh, iht]
  | varRef name => rfl
  | letBind name value body ihv ihb =>
      simp [compileCoreToRuby, evalCore, evalRuby, ihv, ihb]
  | ifThenElse c t f ihc iht ihf =>
      simp [compileCoreToRuby, evalCore, evalRuby, ihc, iht, ihf]
  | optCases scrut noneBranch name someBranch ihs ihn ihsome =>
      simp [compileCoreToRuby, evalCore, evalRuby, ihs, ihn, ihsome]
  | addInt a b iha ihb => simp [compileCoreToRuby, evalCore, evalRuby, evalIntBin, iha, ihb]
  | subInt a b iha ihb => simp [compileCoreToRuby, evalCore, evalRuby, evalIntBin, iha, ihb]
  | mulInt a b iha ihb => simp [compileCoreToRuby, evalCore, evalRuby, evalIntBin, iha, ihb]
  | eqVal a b iha ihb => simp [compileCoreToRuby, evalCore, evalRuby, iha, ihb]
  | ltInt a b iha ihb => simp [compileCoreToRuby, evalCore, evalRuby, evalCmp, iha, ihb]
  | leInt a b iha ihb => simp [compileCoreToRuby, evalCore, evalRuby, evalCmp, iha, ihb]
  | gtInt a b iha ihb => simp [compileCoreToRuby, evalCore, evalRuby, evalCmp, iha, ihb]
  | geInt a b iha ihb => simp [compileCoreToRuby, evalCore, evalRuby, evalCmp, iha, ihb]
  | andBool a b iha ihb => simp [compileCoreToRuby, evalCore, evalRuby, evalBoolBin, iha, ihb]
  | orBool a b iha ihb => simp [compileCoreToRuby, evalCore, evalRuby, evalBoolBin, iha, ihb]
  | notBool e ih => simp [compileCoreToRuby, evalCore, evalRuby, ih]

theorem astHeight_le_length (ast : RubyAst) :
    astHeight ast <= (printRubyChars ast).length := by
  induction ast <;>
    simp [astHeight, printRubyChars, strChars, encodeInt, List.length_append] <;> omega

theorem total_printer_parser_roundtrip_adt_str_let (ast : RubyAst) :
    parseRuby (printRuby ast) = some ast := by
  have ht : (printRuby ast).toList = printRubyChars ast := by
    simp [printRuby]
  have hlen : astHeight ast <= (printRubyChars ast).length + 1 := by
    have h := astHeight_le_length ast
    omega
  have hp := parseExpr_print ast ((printRubyChars ast).length + 1) [] hlen
  have hp' : parseExpr ((printRubyChars ast).length + 1) (printRubyChars ast) =
      some (ast, []) := by
    simpa using hp
  unfold parseRuby
  rw [ht]
  change (match parseExpr ((printRubyChars ast).length + 1) (printRubyChars ast) with
    | some (ast, rest) => if rest.isEmpty then some ast else none
    | none => none) = some ast
  rw [hp']
  simp

theorem runProg_compile (ast : RubyAst) (env : Env) (stack : List Value) :
    runProg stack env (compileRubyToYarv ast) =
      match evalRuby env ast with
      | some v => some (v :: stack)
      | none => none := by
  induction ast generalizing env stack with
  | litInt n =>
      simp [compileRubyToYarv, evalRuby, runProg, runOp]
  | litBool b =>
      cases b <;> simp [compileRubyToYarv, evalRuby, runProg, runOp]
  | litStr s =>
      simp [compileRubyToYarv, evalRuby, runProg, runOp]
  | optNone =>
      simp [compileRubyToYarv, evalRuby, runProg, runOp]
  | optSome e ih =>
      cases h : evalRuby env e with
      | none =>
          simp [compileRubyToYarv, evalRuby, runProg, h, ih env stack]
      | some v =>
          simp [compileRubyToYarv, evalRuby, runProg, runOp, h, ih env stack]
  | mkPair a b iha ihb =>
      cases ha : evalRuby env a with
      | none =>
          simp [compileRubyToYarv, evalRuby, runProg, ha, iha env stack]
      | some va =>
          cases hb : evalRuby env b with
          | none =>
              simp [compileRubyToYarv, evalRuby, runProg, ha, hb,
                iha env stack, ihb env (va :: stack)]
          | some vb =>
              simp [compileRubyToYarv, evalRuby, runProg, runOp, ha, hb,
                iha env stack, ihb env (va :: stack)]
  | listNil =>
      simp [compileRubyToYarv, evalRuby, runProg, runOp]
  | listCons hd tl ihh iht =>
      cases hh : evalRuby env hd with
      | none =>
          simp [compileRubyToYarv, evalRuby, runProg, hh, ihh env stack]
      | some vh =>
          cases ht : evalRuby env tl with
          | none =>
              simp [compileRubyToYarv, evalRuby, runProg, hh, ht,
                ihh env stack, iht env (vh :: stack)]
          | some vt =>
              simp [compileRubyToYarv, evalRuby, runProg, runOp, hh, ht,
                ihh env stack, iht env (vh :: stack)]
  | varRef name =>
      cases h : lookupVar env name <;>
        simp [compileRubyToYarv, evalRuby, runProg, runOp, h]
  | letBind name value body ihv ihb =>
      cases hv : evalRuby env value with
      | none =>
          simp [compileRubyToYarv, evalRuby, runProg, hv, ihv env stack]
      | some v =>
          simp [compileRubyToYarv, evalRuby, runProg, hv, ihv env stack,
            ihb ((name, v) :: env) stack]
  | ifThenElse c t f ihc iht ihf =>
      cases hc : evalRuby env c with
      | none =>
          simp [compileRubyToYarv, evalRuby, runProg, hc, ihc env stack]
      | some vc =>
          cases vc with
          | bool b =>
              cases b with
              | true =>
                  simp [compileRubyToYarv, evalRuby, runProg, hc, ihc env stack,
                    iht env stack]
              | false =>
                  simp [compileRubyToYarv, evalRuby, runProg, hc, ihc env stack,
                    ihf env stack]
          | int n =>
              simp [compileRubyToYarv, evalRuby, runProg, hc, ihc env stack]
          | str s =>
              simp [compileRubyToYarv, evalRuby, runProg, hc, ihc env stack]
          | none =>
              simp [compileRubyToYarv, evalRuby, runProg, hc, ihc env stack]
          | some v =>
              simp [compileRubyToYarv, evalRuby, runProg, hc, ihc env stack]
          | pair a b =>
              simp [compileRubyToYarv, evalRuby, runProg, hc, ihc env stack]
          | nil =>
              simp [compileRubyToYarv, evalRuby, runProg, hc, ihc env stack]
          | cons h t =>
              simp [compileRubyToYarv, evalRuby, runProg, hc, ihc env stack]
  | optCases scrut noneBranch name someBranch ihs ihn ihsome =>
      cases hs : evalRuby env scrut with
      | none =>
          simp [compileRubyToYarv, evalRuby, runProg, hs, ihs env stack]
      | some vs =>
          cases vs with
          | none =>
              simp [compileRubyToYarv, evalRuby, runProg, hs, ihs env stack,
                ihn env stack]
          | some v =>
              simp [compileRubyToYarv, evalRuby, runProg, hs, ihs env stack,
                ihsome ((name, v) :: env) stack]
          | int n =>
              simp [compileRubyToYarv, evalRuby, runProg, hs, ihs env stack]
          | bool b =>
              simp [compileRubyToYarv, evalRuby, runProg, hs, ihs env stack]
          | str s =>
              simp [compileRubyToYarv, evalRuby, runProg, hs, ihs env stack]
          | pair a b =>
              simp [compileRubyToYarv, evalRuby, runProg, hs, ihs env stack]
          | nil =>
              simp [compileRubyToYarv, evalRuby, runProg, hs, ihs env stack]
          | cons h t =>
              simp [compileRubyToYarv, evalRuby, runProg, hs, ihs env stack]
  | addInt a b iha ihb =>
      cases ha : evalRuby env a with
      | none =>
          simp [compileRubyToYarv, evalRuby, evalIntBin, runProg, ha, iha env stack]
      | some va =>
          cases hb : evalRuby env b with
          | none =>
              simp [compileRubyToYarv, evalRuby, evalIntBin, runProg, ha, hb,
                iha env stack, ihb env (va :: stack)]
          | some vb =>
              have hb_run := ihb env (va :: stack)
              cases va <;> cases vb <;>
                simp [compileRubyToYarv, evalRuby, evalIntBin, runProg, runOp, ha, hb,
                  iha env stack, hb_run]
  | subInt a b iha ihb =>
      cases ha : evalRuby env a with
      | none =>
          simp [compileRubyToYarv, evalRuby, evalIntBin, runProg, ha, iha env stack]
      | some va =>
          cases hb : evalRuby env b with
          | none =>
              simp [compileRubyToYarv, evalRuby, evalIntBin, runProg, ha, hb,
                iha env stack, ihb env (va :: stack)]
          | some vb =>
              have hb_run := ihb env (va :: stack)
              cases va <;> cases vb <;>
                simp [compileRubyToYarv, evalRuby, evalIntBin, runProg, runOp, ha, hb,
                  iha env stack, hb_run]
  | mulInt a b iha ihb =>
      cases ha : evalRuby env a with
      | none =>
          simp [compileRubyToYarv, evalRuby, evalIntBin, runProg, ha, iha env stack]
      | some va =>
          cases hb : evalRuby env b with
          | none =>
              simp [compileRubyToYarv, evalRuby, evalIntBin, runProg, ha, hb,
                iha env stack, ihb env (va :: stack)]
          | some vb =>
              have hb_run := ihb env (va :: stack)
              cases va <;> cases vb <;>
                simp [compileRubyToYarv, evalRuby, evalIntBin, runProg, runOp, ha, hb,
                  iha env stack, hb_run]
  | eqVal a b iha ihb =>
      cases ha : evalRuby env a with
      | none =>
          simp [compileRubyToYarv, evalRuby, runProg, ha, iha env stack]
      | some va =>
          cases hb : evalRuby env b with
          | none =>
              simp [compileRubyToYarv, evalRuby, runProg, ha, hb,
                iha env stack, ihb env (va :: stack)]
          | some vb =>
              simp [compileRubyToYarv, evalRuby, runProg, runOp, ha, hb,
                iha env stack, ihb env (va :: stack)]
  | ltInt a b iha ihb =>
      cases ha : evalRuby env a with
      | none =>
          simp [compileRubyToYarv, evalRuby, evalCmp, runProg, ha, iha env stack]
      | some va =>
          cases hb : evalRuby env b with
          | none =>
              simp [compileRubyToYarv, evalRuby, evalCmp, runProg, ha, hb,
                iha env stack, ihb env (va :: stack)]
          | some vb =>
              have hb_run := ihb env (va :: stack)
              cases va <;> cases vb <;>
                simp [compileRubyToYarv, evalRuby, evalCmp, runProg, runOp, ha, hb,
                  iha env stack, hb_run]
  | leInt a b iha ihb =>
      cases ha : evalRuby env a with
      | none =>
          simp [compileRubyToYarv, evalRuby, evalCmp, runProg, ha, iha env stack]
      | some va =>
          cases hb : evalRuby env b with
          | none =>
              simp [compileRubyToYarv, evalRuby, evalCmp, runProg, ha, hb,
                iha env stack, ihb env (va :: stack)]
          | some vb =>
              have hb_run := ihb env (va :: stack)
              cases va <;> cases vb <;>
                simp [compileRubyToYarv, evalRuby, evalCmp, runProg, runOp, ha, hb,
                  iha env stack, hb_run]
  | gtInt a b iha ihb =>
      cases ha : evalRuby env a with
      | none =>
          simp [compileRubyToYarv, evalRuby, evalCmp, runProg, ha, iha env stack]
      | some va =>
          cases hb : evalRuby env b with
          | none =>
              simp [compileRubyToYarv, evalRuby, evalCmp, runProg, ha, hb,
                iha env stack, ihb env (va :: stack)]
          | some vb =>
              have hb_run := ihb env (va :: stack)
              cases va <;> cases vb <;>
                simp [compileRubyToYarv, evalRuby, evalCmp, runProg, runOp, ha, hb,
                  iha env stack, hb_run]
  | geInt a b iha ihb =>
      cases ha : evalRuby env a with
      | none =>
          simp [compileRubyToYarv, evalRuby, evalCmp, runProg, ha, iha env stack]
      | some va =>
          cases hb : evalRuby env b with
          | none =>
              simp [compileRubyToYarv, evalRuby, evalCmp, runProg, ha, hb,
                iha env stack, ihb env (va :: stack)]
          | some vb =>
              have hb_run := ihb env (va :: stack)
              cases va <;> cases vb <;>
                simp [compileRubyToYarv, evalRuby, evalCmp, runProg, runOp, ha, hb,
                  iha env stack, hb_run]
  | andBool a b iha ihb =>
      cases ha : evalRuby env a with
      | none =>
          simp [compileRubyToYarv, evalRuby, evalBoolBin, runProg, ha, iha env stack]
      | some va =>
          cases hb : evalRuby env b with
          | none =>
              simp [compileRubyToYarv, evalRuby, evalBoolBin, runProg, ha, hb,
                iha env stack, ihb env (va :: stack)]
          | some vb =>
              have hb_run := ihb env (va :: stack)
              cases va <;> cases vb <;>
                simp [compileRubyToYarv, evalRuby, evalBoolBin, runProg, runOp, ha, hb,
                  iha env stack, hb_run]
  | orBool a b iha ihb =>
      cases ha : evalRuby env a with
      | none =>
          simp [compileRubyToYarv, evalRuby, evalBoolBin, runProg, ha, iha env stack]
      | some va =>
          cases hb : evalRuby env b with
          | none =>
              simp [compileRubyToYarv, evalRuby, evalBoolBin, runProg, ha, hb,
                iha env stack, ihb env (va :: stack)]
          | some vb =>
              have hb_run := ihb env (va :: stack)
              cases va <;> cases vb <;>
                simp [compileRubyToYarv, evalRuby, evalBoolBin, runProg, runOp, ha, hb,
                  iha env stack, hb_run]
  | notBool e ih =>
      cases he : evalRuby env e with
      | none =>
          simp [compileRubyToYarv, evalRuby, runProg, he, ih env stack]
      | some ve =>
          cases ve with
          | bool b =>
              cases b <;> simp [compileRubyToYarv, evalRuby, runProg, runOp, he, ih env stack]
          | int n =>
              simp [compileRubyToYarv, evalRuby, runProg, runOp, he, ih env stack]
          | str s =>
              simp [compileRubyToYarv, evalRuby, runProg, runOp, he, ih env stack]
          | none =>
              simp [compileRubyToYarv, evalRuby, runProg, runOp, he, ih env stack]
          | some v =>
              simp [compileRubyToYarv, evalRuby, runProg, runOp, he, ih env stack]
          | pair a b =>
              simp [compileRubyToYarv, evalRuby, runProg, runOp, he, ih env stack]
          | nil =>
              simp [compileRubyToYarv, evalRuby, runProg, runOp, he, ih env stack]
          | cons h t =>
              simp [compileRubyToYarv, evalRuby, runProg, runOp, he, ih env stack]

theorem ruby_ast_to_yarv_simulation (env : Env) (ast : RubyAst) :
    execYarv env (compileRubyToYarv ast) = evalRuby env ast := by
  unfold execYarv
  rw [runProg_compile ast env []]
  cases evalRuby env ast with
  | none => rfl
  | some v => rfl

theorem end_to_end_lcnf_to_yarv_sound (env : Env) (e : LcnfExpr) :
    execYarv env (compileRubyToYarv (compileCoreToRuby (lowerLcnfToCore e))) =
      evalLcnf env e := by
  rw [ruby_ast_to_yarv_simulation, core_to_ruby_ast_refinement, lcnf_to_core_refinement]

theorem malformed_lcnf_or_syntax_rejected :
    And (parseRuby "__cap_unknown()" = none)
      (And (parseRuby "__cap_int(\"x\")" = none)
        (And (evalLcnf [] (.addInt (.litBool true) (.litInt 1)) = none)
          (evalLcnf [] (.varRef "missing") = none))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)) <;> decide


end CapCompilerBridge
