namespace Rails.CrubyYarvSemantics

def initializedExpr (live : Nat → Bool) : HighExpr → Bool
  | .var i => live i
  | .litInt _ => true
  | .add a b | .sub a b | .mul a b | .floorDiv a b | .floorMod a b => initializedExpr live a && initializedExpr live b
  | _ => false

def arithmetic := initializedExpr (fun _ => true)

def Initialized (live : Nat → Bool) (env : Nat → YarvVal) : Prop :=
  ∀ i, live i = true → ∃ x, env i = .int x

-- A faulting prefix is independent of the continuation and the caller's stack.
def zeroPrefix (env : Nat → YarvVal) (code : List YarvInstr) : Prop :=
  ∀ stack, ∃ pre suf x tail, ∃ instr : YarvInstr, (instr = .opt_div ∨ instr = .opt_mod) ∧
    code = pre ++ (instr :: suf) ∧
    execStraight pre stack env = some (.int 0 :: .int x :: tail)

theorem zeroLeft {env code} (fault : zeroPrefix env code) (more : List YarvInstr) :
    zeroPrefix env (code ++ more) := by
  intro stack
  obtain ⟨pre,suf,x,tail,instr,kind,eq,run⟩ := fault stack
  exact ⟨pre,suf ++ more,x,tail,instr,kind,by simp [eq],run⟩

theorem zeroRight {env code x} (a : HighExpr) (ok : evalHighExpr env a = some (.int x))
    (fault : zeroPrefix env code) : zeroPrefix env (compileHighExpr a ++ code) := by
  intro stack
  obtain ⟨pre,suf,y,tail,instr,kind,eq,run⟩ := fault (.int x :: stack)
  refine ⟨compileHighExpr a ++ pre,suf,y,tail,instr,kind,by simp [eq],?_⟩
  rw [execStraight_append _ _ _ _ (compileHighExpr_no_setlocal a),
    compileHighExpr_refines_evalHighExpr a env stack _ ok]
  exact run

theorem initializedCases {live : Nat → Bool} {env : Nat → YarvVal}
    (init : Initialized live env) (e : HighExpr) (typed : initializedExpr live e = true) :
    (∃ x, evalHighExpr env e = some (.int x)) ∨
    (evalHighExpr env e = none ∧ zeroPrefix env (compileHighExpr e)) := by
  induction e <;> simp only [initializedExpr, Bool.and_eq_true] at typed <;> try contradiction
  case litInt => exact .inl ⟨_,rfl⟩
  case var i =>
    obtain ⟨x,h⟩ := init i typed
    exact .inl ⟨x,by simp [evalHighExpr,h]⟩
  all_goals
    rename_i a b ihA ihB
    rcases ihA typed.1 with ⟨x,hx⟩ | ⟨hx,fault⟩
    case inr =>
      right
      exact ⟨by simp [evalHighExpr,hx], by rw [compileHighExpr]; exact zeroLeft (zeroLeft fault _) _⟩
    rcases ihB typed.2 with ⟨y,hy⟩ | ⟨hy,fault⟩
    case inr =>
      right
      exact ⟨by simp [evalHighExpr,hx,hy], by rw [compileHighExpr]; exact zeroLeft (zeroRight a hx fault) _⟩
  case add | sub | mul => left; simp [evalHighExpr,hx,hy]
  all_goals
    by_cases hz : y = 0
    · subst y
      right
      refine ⟨by simp [evalHighExpr,hx,hy],?_⟩
      intro stack
      refine ⟨compileHighExpr a ++ compileHighExpr b,[],x,stack,_,?_,rfl,?_⟩
      · first | exact Or.inl rfl | exact Or.inr rfl
      rw [execStraight_append _ _ _ _ (compileHighExpr_no_setlocal a),
        compileHighExpr_refines_evalHighExpr a env stack _ hx]
      exact compileHighExpr_refines_evalHighExpr b env (.int x :: stack) _ hy
    · left; simp [evalHighExpr,hx,hy,hz]

theorem arithmeticCases (args : Nat → Int) (e : HighExpr) (typed : arithmetic e = true) :
    let env := fun i => YarvVal.int (args i)
    (∃ x, evalHighExpr env e = some (.int x)) ∨
    (evalHighExpr env e = none ∧ zeroPrefix env (compileHighExpr e)) :=
  initializedCases (live := fun _ => true) (fun i _ => ⟨args i,rfl⟩) e typed

def arithmeticResult : Option YarvVal → YarvOutcome
  | some v => .returned v
  | none => .raised "ZeroDivisionError"

theorem arithmeticOutcome (args : Nat → Int) (e : HighExpr) (typed : arithmetic e = true)
    (prog : List YarvInstr) (same : prog = compileHighExpr e ++ [.leave]) :
    let env := fun i => YarvVal.int (args i)
    evalYarv prog.length prog env = arithmeticResult (evalHighExpr env e) := by
  intro env
  rcases arithmeticCases args e typed with ⟨x,h⟩ | ⟨h,fault⟩
  · rw [h]
    exact importedExpression_returns e prog same env _ h
  obtain ⟨pre,suf,x,tail,instr,kind,eq,run⟩ := fault []
  have straight : ∀ i ∈ pre, instrIsStraight i = true := by
    intro i hi
    exact compileHighExpr_all_straight e i (by rw [eq]; exact List.mem_append_left _ hi)
  have step := evalYarvLoop_append_straight [] pre (instr :: (suf ++ [.leave])) [] _
    env ((suf ++ [YarvInstr.leave]).length + 1) straight run
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at step
  rw [h, same, eq, List.append_assoc, List.cons_append]
  unfold evalYarv
  rw [List.length_append, List.length_cons, step, evalYarvLoop, getElem?_append_length]
  rcases kind with rfl | rfl <;> rfl

def runAfter (pre code : List YarvInstr) (env : Nat → YarvVal) (stack : List YarvVal) :=
  evalYarvLoop code.length (pre ++ code) pre.length stack env

theorem runExpression {live : Nat → Bool} {env : Nat → YarvVal}
    (init : Initialized live env) (e : HighExpr) (typed : initializedExpr live e = true)
    (pre rest : List YarvInstr) :
    runAfter pre (compileHighExpr e ++ rest) env [] =
      match evalHighExpr env e with
      | none => YarvOutcome.raised "ZeroDivisionError"
      | some v => runAfter (pre ++ compileHighExpr e) rest env [v] := by
  rcases initializedCases init e typed with ⟨x,h⟩ | ⟨h,fault⟩
  · rw [h]
    simpa only [runAfter, List.length_append, List.append_assoc] using
      evalYarvLoop_append_straight pre (compileHighExpr e) rest [] [.int x] env rest.length
        (compileHighExpr_all_straight e) (compileHighExpr_refines_evalHighExpr e env [] _ h)
  obtain ⟨xs,ys,x,tail,instr,kind,eq,run⟩ := fault []
  have straight : ∀ i ∈ xs, instrIsStraight i = true := by
    intro i hi
    exact compileHighExpr_all_straight e i (by rw [eq]; exact List.mem_append_left _ hi)
  have step := evalYarvLoop_append_straight pre xs (instr :: (ys ++ rest)) [] _ env
    ((ys ++ rest).length + 1) straight run
  rw [h, eq, List.append_assoc, List.cons_append]
  unfold runAfter
  rw [List.length_append, List.length_cons, ← List.append_assoc, step, evalYarvLoop,
      ← List.length_append, getElem?_append_length]
  rcases kind with rfl | rfl <;> rfl

theorem runInstruction (pre rest : List YarvInstr) (op : YarvInstr)
    (env env' : Nat → YarvVal) (stack stack' : List YarvVal)
    (step : evalYarvStep op pre.length stack env = .inr (pre.length+1,stack',env')) :
    runAfter pre (op :: rest) env stack = runAfter (pre ++ [op]) rest env' stack' := by
  simp only [runAfter, List.length_cons, List.length_append, List.length_nil, List.append_assoc,
    List.cons_append, List.nil_append]
  rw [evalYarvLoop_step_inr _ _ _ _ _ _ _ _ _ (by omega) (getElem?_append_length pre _) step]
  rfl

inductive LocalArithmetic where
  | result (e : HighExpr)
  | store (i : Nat) (e : HighExpr)
  | bind (i : Nat) (e : HighExpr) (tail : LocalArithmetic)

namespace LocalArithmetic

def check (live : Nat → Bool) : LocalArithmetic → Bool
  | .result e | .store _ e => initializedExpr live e
  | .bind i e tail => initializedExpr live e && check (fun j => j == i || live j) tail

def code : LocalArithmetic → List YarvInstr
  | .result e => compileHighExpr e ++ [.leave]
  | .store i e => compileHighExpr e ++ [.dup,.setlocal i,.leave]
  | .bind i e tail => compileHighExpr e ++ (.setlocal i :: code tail)

def denote (env : Nat → YarvVal) : LocalArithmetic → Option YarvVal
  | .result e | .store _ e => evalHighExpr env e
  | .bind i e tail => (evalHighExpr env e).bind fun x => denote (updateLocal env i x) tail

theorem leave (pre : List YarvInstr) (env : Nat → YarvVal) (v : YarvVal) :
    runAfter pre [.leave] env [v] = .returned v := by
  unfold runAfter
  rw [List.length_cons, evalYarvLoop, getElem?_append_length]
  rfl

theorem sound (p : LocalArithmetic) (pre : List YarvInstr) (env : Nat → YarvVal)
    (live : Nat → Bool) (init : Initialized live env) (valid : check live p = true) :
    runAfter pre (code p) env [] = arithmeticResult (denote env p) := by
  induction p generalizing pre env live with
  | result e =>
    rw [code, runExpression init e valid, denote]
    cases evalHighExpr env e with
    | none => rfl
    | some v => exact leave _ _ v
  | store i e =>
    rw [code, runExpression init e valid, denote]
    cases evalHighExpr env e with
    | none => rfl
    | some v =>
      simp only
      rw [runInstruction _ _ .dup env env [v] [v,v] rfl,
        runInstruction _ _ (.setlocal i) env (updateLocal env i v) [v,v] [v] rfl]
      exact leave _ _ v
  | bind i e tail ih =>
    simp only [check, Bool.and_eq_true] at valid
    rw [code, runExpression init e valid.1, denote]
    rcases initializedCases init e valid.1 with ⟨x,h⟩ | ⟨h,_⟩
    · rw [h]
      simp only [Option.bind_some]
      rw [runInstruction _ _ (.setlocal i) env (updateLocal env i (.int x)) [.int x] [] rfl]
      apply ih _ _ _ _ valid.2
      intro j hj
      by_cases eq : j = i
      · subst j; exact ⟨x,by simp [updateLocal]⟩
      · simp [eq] at hj
        simpa [updateLocal,eq] using init j hj
    · rw [h]; rfl

end LocalArithmetic
end Rails.CrubyYarvSemantics
