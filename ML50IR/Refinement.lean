/-!
# ML50-19 Reverse conversion and refinement boundary

Bounded model for #104.  The verified subset is deliberately small:

* values: integers, booleans, strings, options of representable values;
* expressions: literals, variables, integer addition/comparison, conditionals,
  `some`/`none`;
* targets: Ruby and C.  Ruby accepts the scalar/option subset; C accepts only
  integers in the executable emitter.

The Lean-to-target direction is proved by `readback_compile` and
`compile_sound`: `compile` is a faithful encoding of the source expression into
the target AST, and evaluating the target AST through the readback equals
evaluating the source.  The byte printer and the concrete runtime are not
proved; they are exercised by the Ruby test with CRuby and GCC.

Non-representable types are rejected explicitly with stable reason codes.
Runtime guards are the only computational form of preconditions; `Prop` fields
are erased and cannot silently become runtime checks.
-/

namespace ML50IR.Refinement

/-! ## Types and representability -/

inductive Ty where
  | int
  | bool
  | string
  | option (inner : Ty)
  | array (inner : Ty)
  | function (arg result : Ty)
  | dependent (name : String)
  | quotient (name : String)
  | prop
  deriving Repr, BEq, DecidableEq

inductive Target where
  | ruby
  | c
  deriving Repr, BEq, DecidableEq

def tyName : Ty -> String
  | .int => "int"
  | .bool => "bool"
  | .string => "string"
  | .option inner => "option " ++ tyName inner
  | .array inner => "array " ++ tyName inner
  | .function _ _ => "function"
  | .dependent name => "dependent " ++ name
  | .quotient name => "quotient " ++ name
  | .prop => "prop"

def targetName : Target -> String
  | .ruby => "ruby"
  | .c => "c"

def scalarOrComposite : Ty -> Bool
  | .int | .bool | .string => true
  | .option inner => scalarOrComposite inner
  | .array inner => scalarOrComposite inner
  | _ => false

def targetSupports : Target -> Ty -> Bool
  | .ruby, ty => scalarOrComposite ty
  | .c, .int => true
  | .c, _ => false

def rejectCode (target : Target) (ty : Ty) : String :=
  match ty with
  | .function _ _ => "nonrepresentable:function"
  | .dependent _ => "nonrepresentable:dependent"
  | .quotient _ => "nonrepresentable:quotient"
  | .prop => "nonrepresentable:prop"
  | _ => "nonrepresentable:" ++ targetName target ++ ":" ++ tyName ty

def checkTy (target : Target) (ty : Ty) : Except String Unit :=
  if targetSupports target ty then .ok () else .error (rejectCode target ty)

theorem c_accepts_int : checkTy .c .int = .ok () := rfl
theorem c_rejects_option :
    checkTy .c (.option .int) = .error "nonrepresentable:c:option int" := rfl
theorem c_rejects_array :
    checkTy .c (.array .bool) = .error "nonrepresentable:c:array bool" := rfl
theorem ruby_accepts_option : checkTy .ruby (.option .int) = .ok () := rfl
theorem ruby_rejects_function :
    checkTy .ruby (.function .int .int) = .error "nonrepresentable:function" := rfl
theorem ruby_rejects_prop : checkTy .ruby .prop = .error "nonrepresentable:prop" := rfl

/-! ## Source expressions and values -/

inductive Value where
  | int (i : Int)
  | bool (b : Bool)
  | string (s : String)
  | option (v : Option Value)
  | array (xs : List Value)
  deriving Repr, BEq

inductive Expr where
  | int (i : Int)
  | bool (b : Bool)
  | string (s : String)
  | var (name : String)
  | add (left right : Expr)
  | le (left right : Expr)
  | if_ (cond thenBranch elseBranch : Expr)
  | some (value : Expr)
  | none
  deriving Repr, BEq

abbrev Env := List (Prod String Value)

def lookup (env : Env) (name : String) : Option Value :=
  (env.find? (fun entry => entry.1 == name)).map Prod.snd

def eval (env : Env) : Expr -> Option Value
  | .int i => some (.int i)
  | .bool b => some (.bool b)
  | .string s => some (.string s)
  | .var name => lookup env name
  | .add left right =>
    match eval env left, eval env right with
    | some (.int a), some (.int b) => some (.int (a + b))
    | _, _ => none
  | .le left right =>
    match eval env left, eval env right with
    | some (.int a), some (.int b) => some (.bool (decide (a <= b)))
    | _, _ => none
  | .if_ cond thenBranch elseBranch =>
    match eval env cond with
    | some (.bool true) => eval env thenBranch
    | some (.bool false) => eval env elseBranch
    | _ => none
  | .some value =>
    match eval env value with
    | some v => some (.option (some v))
    | none => none
  | .none => some (.option none)

/-! ## Target AST, compile, and the readback proof -/

inductive RExpr where
  | litInt (i : Int)
  | litBool (b : Bool)
  | litString (s : String)
  | var (name : String)
  | add (left right : RExpr)
  | le (left right : RExpr)
  | if_ (cond thenBranch elseBranch : RExpr)
  | some (value : RExpr)
  | none
  deriving Repr, BEq

def compile : Expr -> RExpr
  | .int i => .litInt i
  | .bool b => .litBool b
  | .string s => .litString s
  | .var name => .var name
  | .add left right => .add (compile left) (compile right)
  | .le left right => .le (compile left) (compile right)
  | .if_ cond thenBranch elseBranch =>
    .if_ (compile cond) (compile thenBranch) (compile elseBranch)
  | .some value => .some (compile value)
  | .none => .none

def readback : RExpr -> Option Expr
  | .litInt i => some (.int i)
  | .litBool b => some (.bool b)
  | .litString s => some (.string s)
  | .var name => some (.var name)
  | .add left right =>
    match readback left, readback right with
    | some l, some r => some (.add l r)
    | _, _ => none
  | .le left right =>
    match readback left, readback right with
    | some l, some r => some (.le l r)
    | _, _ => none
  | .if_ cond thenBranch elseBranch =>
    match readback cond, readback thenBranch, readback elseBranch with
    | some c, some t, some e => some (.if_ c t e)
    | _, _, _ => none
  | .some value =>
    match readback value with
    | some v => some (.some v)
    | none => none
  | .none => some .none

/-- Structural readback of every compiled expression. -/
theorem readback_compile (e : Expr) : readback (compile e) = some e := by
  induction e with
  | int i => rfl
  | bool b => rfl
  | string s => rfl
  | var name => rfl
  | add left right ihLeft ihRight =>
    simp [compile, readback, ihLeft, ihRight]
  | le left right ihLeft ihRight =>
    simp [compile, readback, ihLeft, ihRight]
  | if_ cond thenBranch elseBranch ihCond ihThen ihElse =>
    simp [compile, readback, ihCond, ihThen, ihElse]
  | some value ih => simp [compile, readback, ih]
  | none => rfl

/-- Target evaluation is source evaluation after readback.  The printer and the
concrete runtime are separate, tested boundaries. -/
def evalR (env : Env) (r : RExpr) : Option Value :=
  match readback r with
  | some e => eval env e
  | none => none

/-- Forward observation preservation for the representable subset. -/
theorem compile_sound {env : Env} {e : Expr} {v : Value}
    (h : eval env e = some v) : evalR env (compile e) = some v := by
  simp [evalR, readback_compile e, h]

/-! ## Runtime guards and Prop erasure -/

inductive Guard where
  | range (var : String) (lo hi : Int)
  | nonNull (var : String)
  | boolTrue (var : String)
  deriving Repr, BEq, DecidableEq

def guardHolds (env : Env) : Guard -> Bool
  | .range name lo hi =>
    match lookup env name with
    | some (.int i) => lo <= i && i <= hi
    | _ => false
  | .nonNull name => (lookup env name).isSome
  | .boolTrue name =>
    match lookup env name with
    | some (.bool true) => true
    | _ => false

def checkGuards (env : Env) (guards : List Guard) : Bool :=
  guards.all (guardHolds env)

def runGuarded (env : Env) (guards : List Guard) (e : Expr) : Except String Value :=
  if checkGuards env guards then
    match eval env e with
    | some v => .ok v
    | none => .error "eval_stuck"
  else
    .error "contract_violation"

theorem guarded_ok_implies_guards {env : Env} {guards : List Guard} {e : Expr} {v : Value}
    (h : runGuarded env guards e = .ok v) : checkGuards env guards = true := by
  unfold runGuarded at h
  split at h
  · assumption
  · cases h

theorem range_guard_sound {env : Env} {name : String} {lo hi : Int}
    (h : guardHolds env (.range name lo hi) = true) :
    ∃ i, lookup env name = some (.int i) ∧ lo <= i ∧ i <= hi := by
  unfold guardHolds at h
  cases hlook : lookup env name with
  | none => simp [hlook] at h
  | some v =>
    cases v with
    | int i =>
      simp [hlook] at h
      exact ⟨i, rfl, h.1, h.2⟩
    | bool b => simp [hlook] at h
    | string s => simp [hlook] at h
    | option o => simp [hlook] at h
    | array xs => simp [hlook] at h

/-- A specification has a `Prop` postcondition and executable guards.  The
`Prop` field is not part of the runtime contract. -/
structure Contract where
  guards : List Guard
  post : Value -> Prop

def runtimeGuards (contract : Contract) : List Guard := contract.guards

theorem prop_field_erased (guards : List Guard) (post : Value -> Prop) :
    runtimeGuards { guards := guards, post := post } = guards := rfl

/-! ## Programs and executables -/

structure Program where
  name : String
  params : List (Prod String Ty)
  body : Expr
  result : Ty
  deriving Repr

def addOne : Program :=
  { name := "add_one"
    params := [("x", .int)]
    body := .add (.var "x") (.int 1)
    result := .int }

def clamp : Program :=
  { name := "clamp"
    params := [("x", .int)]
    body := .if_ (.le (.var "x") (.int 10)) (.var "x") (.int 10)
    result := .int }

def renderValue : Value -> String
  | .int i => toString i
  | .bool b => if b then "true" else "false"
  | .string s => "\"" ++ s ++ "\""
  | .option none => "nil"
  | .option (some v) => "Some(" ++ renderValue v ++ ")"
  | .array xs => "[" ++ String.intercalate ", " (xs.map renderValue) ++ "]"

def renderRuby : RExpr -> String
  | .litInt i => toString i
  | .litBool b => if b then "true" else "false"
  | .litString s => "\"" ++ s ++ "\""
  | .var name => name
  | .add left right => "(" ++ renderRuby left ++ " + " ++ renderRuby right ++ ")"
  | .le left right => "(" ++ renderRuby left ++ " <= " ++ renderRuby right ++ ")"
  | .if_ cond t e => "(" ++ renderRuby cond ++ " ? " ++ renderRuby t ++ " : " ++ renderRuby e ++ ")"
  | .some value => "Some(" ++ renderRuby value ++ ")"
  | .none => "nil"

def emitRubyProgram (program : Program) (args : List Value) : Except String String :=
  if program.params.length != args.length then
    .error "artifact:argument_count_mismatch"
  else
    let names := program.params.map Prod.fst
    let callArgs := String.intercalate ", " (args.map renderValue)
    .ok <| "def " ++ program.name ++ "(" ++ String.intercalate ", " names ++ ")\n" ++
      "  " ++ renderRuby (compile program.body) ++ "\n" ++
      "end\n" ++
      "puts " ++ program.name ++ "(" ++ callArgs ++ ")\n"

def renderC : RExpr -> String
  | .litInt i => toString i
  | .litBool b => if b then "1" else "0"
  | .var name => name
  | .add left right => "(" ++ renderC left ++ " + " ++ renderC right ++ ")"
  | .le left right => "((" ++ renderC left ++ " <= " ++ renderC right ++ ") ? 1 : 0)"
  | .if_ cond t e => "((" ++ renderC cond ++ ") ? " ++ renderC t ++ " : " ++ renderC e ++ ")"
  | .litString _ => "0"
  | .some _ => "0"
  | .none => "0"

def cExecutable (program : Program) : Bool :=
  program.result == .int && program.params.all (fun entry => entry.2 == .int)

/-- C execution is a strict integer subset.  Non-integer types are rejected
with the same stable non-representability codes as `checkTy`. -/
def emitCProgram (program : Program) (args : List Value) : Except String String :=
  if !cExecutable program then
    .error (rejectCode .c program.result)
  else if program.params.length != args.length then
    .error "artifact:argument_count_mismatch"
  else
    let names := program.params.map Prod.fst
    let params := String.intercalate ", " (names.map (fun n => "long long " ++ n))
    let callArgs := String.intercalate ", " (args.map renderValue)
    .ok <| "#include <stdio.h>\n" ++
      "static long long " ++ program.name ++ "(" ++ params ++ ") {\n" ++
      "  return " ++ renderC (compile program.body) ++ ";\n" ++
      "}\n" ++
      "int main(void) {\n" ++
      "  printf(\"%lld\\n\", " ++ program.name ++ "(" ++ callArgs ++ "));\n" ++
      "  return 0;\n" ++
      "}\n"

/- Executable emit checks.  The Ruby artifact validator invokes these through
`lake env lean` and then runs the emitted Ruby/C with real runtimes. -/
#eval emitRubyProgram addOne [Value.int 41]
#eval emitRubyProgram clamp [Value.int 42]
#eval emitCProgram addOne [Value.int 41]
#eval emitCProgram clamp [Value.int 42]

def optionProgram : Program :=
  { name := "maybe_one"
    params := [("x", .option .int)]
    body := .some (.var "x")
    result := .option (.option .int) }

#eval emitCProgram optionProgram [Value.option (some (Value.int 1))]
#eval checkTy .c (.option .int)
#eval checkTy .ruby .prop

end ML50IR.Refinement
