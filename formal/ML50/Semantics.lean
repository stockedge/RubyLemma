import ML50.Syntax

namespace ML50

-- Use decidable propositional equality for strings and integers here.
-- Their default BEq instances pull Classical.choice and Quot.sound into eval.

def lookupEnv (env : Env) (name : String) : Option Val :=
  match env with
  | [] => Option.none
  | (k, v) :: rest => if k = name then Option.some v else lookupEnv rest name

def intBounds (w : IntWidth) : Option (Int × Int) :=
  match w with
  | .unbounded => Option.none
  | .signed32 => Option.some (-2147483648, 2147483647)
  | .signed64 => Option.some (-9223372036854775808, 9223372036854775807)
  | .ieee754Safe => Option.some (-9007199254740991, 9007199254740991)

def normalizeInt (prof : SemanticProfile) (n : Int) : Outcome :=
  match intBounds prof.intWidth with
  | Option.none => .ok (.int n)
  | Option.some (lo, hi) =>
    if lo ≤ n ∧ n ≤ hi then
      .ok (.int n)
    else
      match prof.overflowMode with
      | .arbitrary => .ok (.int n)
      | .ubError => .err .overflowUB
      | .panic => .err .overflowPanic
      | .exactBinary64 =>
        if n.natAbs ≤ 2^53 then .ok (.int n) else .err .unsupported
      | .promoteReal =>
        if n.natAbs == 2^63 then .ok (.realInt n) else .err .unsupported
      | .wrap =>
        let span := hi - lo + 1
        let wrapped := ((n - lo).fmod span) + lo
        .ok (.int wrapped)

def isTruthy (mode : TruthinessMode) (v : Val) : Option Bool :=
  match mode, v with
  | .strictBool, .bool b => Option.some b
  | .strictBool, _ => Option.none
  | .rubyish, .bool b => Option.some b
  | .rubyish, .none => Option.some false
  | .rubyish, _ => Option.some true
  | .pythonic, .bool b => Option.some b
  | .pythonic, .none => Option.some false
  | .pythonic, .int n => Option.some (decide (n ≠ 0))
  | .pythonic, .str s => Option.some (!s.isEmpty)
  | .pythonic, .list xs => Option.some (!xs.isEmpty)
  | .pythonic, _ => Option.none
  | .ecmascript, .bool b => some b
  | .ecmascript, .none | .ecmascript, .nan => some false
  | .ecmascript, .int n | .ecmascript, .half n | .ecmascript, .realInt n => some (decide (n ≠ 0))
  | .ecmascript, .str s => some (!s.isEmpty)
  | .ecmascript, _ => some true

def toIntWithProfile (prof : SemanticProfile) (v : Val) : Option Int :=
  match v with
  | .int n => Option.some n
  | .bool b => if prof.boolAsInt then Option.some (if b then 1 else 0) else Option.none
  | _ => Option.none

/-- Exact integer and half-integer quotients only. No rounding or signed zero
is inferred for cases outside this fragment. -/
def exactNumberDiv (a b : Int) : Outcome :=
  if a.natAbs > 2^53 || b.natAbs > 2^53 then .err .unsupported
  else if b = 0 then
    if a = 0 then .ok .nan else .ok (.infinity (a < 0))
  else if a = 0 ∧ b < 0 then .err .unsupported
  else if a.tmod b = 0 then .ok (.int (a.tdiv b))
  else if (2*a).tmod b = 0 ∧ ((2*a).tdiv b).natAbs ≤ 2^53 then
    .ok (.half ((2*a).tdiv b))
  else .err .unsupported

def evalDiv (prof : SemanticProfile) (a b : Int) : Outcome :=
  match prof.divMode with
  | .binary64 => exactNumberDiv a b
  | .sqlite => if b = 0 then .ok .none else normalizeInt prof (a.tdiv b)
  | .floorDiv => if b = 0 then .err .divByZero else normalizeInt prof (a.fdiv b)
  | .truncDiv => if b = 0 then .err .divByZero else normalizeInt prof (a.tdiv b)

def evalMod (prof : SemanticProfile) (a b : Int) : Outcome :=
  if b = 0 then
    match prof.divMode with
    | .sqlite => .ok .none
    | .binary64 => .ok .nan
    | _ => .err .divByZero
  else
    match prof.divMode with
    | .floorDiv => normalizeInt prof (a.fmod b)
    | .sqlite | .binary64 => normalizeInt prof (a.tmod b)
    | .truncDiv =>
      -- Rust panics and C has undefined behavior if the quotient overflows,
      -- even when the mathematical remainder is zero. Wrapping profiles continue.
      match normalizeInt prof (a.tdiv b) with
      | .err reason => .err reason
      | .ok _ => normalizeInt prof (a.tmod b)

/-- Ruby, Python and ECMAScript select an operand, preserving its value. -/
def logicalResult (mode : TruthinessMode) (v : Val) (truth : Bool) : Outcome :=
  if mode = .strictBool then .ok (.bool truth) else .ok v

def logicalRight (mode : TruthinessMode) (v : Val) : Outcome :=
  if mode = .strictBool then
    match isTruthy mode v with
    | some b => .ok (.bool b)
    | none => .err .typeError
  else .ok v

@[simp] theorem logicalRight_bool (mode : TruthinessMode) (b : Bool) :
    logicalRight mode (.bool b) = .ok (.bool b) := by cases mode <;> rfl

@[simp] theorem logicalResult_bool (mode : TruthinessMode) (b : Bool) :
    logicalResult mode (.bool b) b = .ok (.bool b) := by simp [logicalResult]

def equalWithProfile (p : SemanticProfile) (lhs rhs : Val) : Bool :=
  match lhs, rhs with
  | .bool b, .int n | .int n, .bool b =>
    p.boolAsInt && decide (n = if b then 1 else 0)
  -- Derived BEq for recursive Val is opaque to kernel reduction.
  | .none, .none => true
  | .none, _ | _, .none => false
  | .int a, .int b => decide (a = b)
  | .bool a, .bool b => decide (a = b)
  | _, _ => lhs == rhs

def eval (prof : SemanticProfile) : Nat → Env → Expr → Outcome
  | 0, _, _ => .err .outOfFuel
  | _ + 1, _, .lit v =>
    match v with
    | .int n => normalizeInt prof n
    | other => .ok other
  | _ + 1, env, .var name =>
    match lookupEnv env name with
    | Option.some v => .ok v
    | Option.none => .err .unboundVar
  | fuel + 1, env, .neg e =>
    match eval prof fuel env e with
    | .ok v =>
      match toIntWithProfile prof v with
      | Option.some n => normalizeInt prof (-n)
      | Option.none => .err .typeError
    | errOut => errOut
  | fuel + 1, env, .not e =>
    match eval prof fuel env e with
    | .ok v =>
      match isTruthy prof.truthiness v with
      | Option.some b => .ok (.bool (!b))
      | Option.none => .err .typeError
    | errOut => errOut
  | fuel + 1, env, .bin .and lhs rhs =>
    match eval prof fuel env lhs with
    | .ok lv =>
      match isTruthy prof.truthiness lv with
      | Option.some false => logicalResult prof.truthiness lv false
      | Option.some true =>
        match eval prof fuel env rhs with
        | .ok rv => logicalRight prof.truthiness rv
        | errOut => errOut
      | Option.none => .err .typeError
    | errOut => errOut
  | fuel + 1, env, .bin .or lhs rhs =>
    match eval prof fuel env lhs with
    | .ok lv =>
      match isTruthy prof.truthiness lv with
      | Option.some true => logicalResult prof.truthiness lv true
      | Option.some false =>
        match eval prof fuel env rhs with
        | .ok rv => logicalRight prof.truthiness rv
        | errOut => errOut
      | Option.none => .err .typeError
    | errOut => errOut
  | fuel + 1, env, .bin op lhs rhs =>
    match eval prof fuel env lhs with
    | .ok lv =>
      match eval prof fuel env rhs with
      | .ok rv =>
        match op with
        | .eq => .ok (.bool (equalWithProfile prof lv rv))
        | .lt =>
          match toIntWithProfile prof lv, toIntWithProfile prof rv with
          | Option.some a, Option.some b => .ok (.bool (a < b))
          | _, _ => .err .typeError
        | .le =>
          match toIntWithProfile prof lv, toIntWithProfile prof rv with
          | Option.some a, Option.some b => .ok (.bool (a ≤ b))
          | _, _ => .err .typeError
        | .add =>
          match toIntWithProfile prof lv, toIntWithProfile prof rv with
          | Option.some a, Option.some b => normalizeInt prof (a + b)
          | _, _ => .err .typeError
        | .sub =>
          match toIntWithProfile prof lv, toIntWithProfile prof rv with
          | Option.some a, Option.some b => normalizeInt prof (a - b)
          | _, _ => .err .typeError
        | .mul =>
          match toIntWithProfile prof lv, toIntWithProfile prof rv with
          | Option.some a, Option.some b => normalizeInt prof (a * b)
          | _, _ => .err .typeError
        | .div =>
          match toIntWithProfile prof lv, toIntWithProfile prof rv with
          | Option.some a, Option.some b => evalDiv prof a b
          | _, _ => .err .typeError
        | .mod =>
          match toIntWithProfile prof lv, toIntWithProfile prof rv with
          | Option.some a, Option.some b => evalMod prof a b
          | _, _ => .err .typeError
        | .and => .err .typeError
        | .or => .err .typeError
      | errOut => errOut
    | errOut => errOut
  | fuel + 1, env, .ite cond thn els =>
    match eval prof fuel env cond with
    | .ok cv =>
      match isTruthy prof.truthiness cv with
      | Option.some true => eval prof fuel env thn
      | Option.some false => eval prof fuel env els
      | Option.none => .err .typeError
    | errOut => errOut
  | fuel + 1, env, .letIn name valExpr body =>
    match eval prof fuel env valExpr with
    | .ok v => eval prof fuel ((name, v) :: env) body
    | errOut => errOut

end ML50
