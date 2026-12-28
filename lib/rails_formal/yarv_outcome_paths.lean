namespace Rails.CrubyYarvSemantics

def validGuard (live : Nat → Bool) : HighExpr → Bool
  | .litBool _ => true
  | .eq a b | .neq a b | .lt a b | .le a b | .gt a b | .ge a b =>
    initializedExpr live a && initializedExpr live b
  | _ => false

variable {live : Nat → Bool} {env : Nat → YarvVal} {prog : List YarvInstr} {pc : Nat}

theorem guardCases (init : Initialized live env) (e : HighExpr) (typed : validGuard live e = true) :
    (∃ x, evalHighExpr env e = some x) ∨
    (evalHighExpr env e = none ∧ zeroPrefix env (compileHighExpr e)) := by
  cases e <;> simp only [validGuard, Bool.and_eq_true] at typed <;> try contradiction
  case litBool => exact .inl ⟨_,rfl⟩
  all_goals
    rename_i a b
    rcases initializedCases init a typed.1 with ⟨x,hx⟩ | ⟨hx,fault⟩
    case inr =>
      right
      exact ⟨by simp [evalHighExpr,hx], by rw [compileHighExpr]; exact zeroLeft (zeroLeft fault _) _⟩
    rcases initializedCases init b typed.2 with ⟨y,hy⟩ | ⟨hy,fault⟩
    case inr =>
      right
      exact ⟨by simp [evalHighExpr,hx,hy], by rw [compileHighExpr]; exact zeroLeft (zeroRight a hx fault) _⟩
    left
    simp [evalHighExpr,hx,hy]

def Reaches (prog : List YarvInstr) (env : Nat → YarvVal) (pc : Nat)
    (stack : List YarvVal) (out : YarvOutcome) : Prop :=
  ∀ fuel, prog.length ≤ pc + fuel → evalYarvLoop fuel prog pc stack env = out

def OutcomesAt (prog : List YarvInstr) (live : Nat → Bool) (pc : Nat) (t : ProcTree) :=
  ∀ env, Initialized live env → Reaches prog env pc [] (arithmeticResult (t.denote env))

namespace OutcomesAt

structure Segment (prog : List YarvInstr) (pc stop : Nat) (e : HighExpr) : Prop where
  part : prog = prog.take pc ++ compileHighExpr e ++ prog.drop stop
  valid : pc ≤ prog.length
  endPC : pc + (compileHighExpr e).length = stop

variable {e : HighExpr} {stop : Nat} {out : YarvOutcome}

theorem success (seg : Segment prog pc stop e) {x : YarvVal}
    (value : evalHighExpr env e = some x) (next : Reaches prog env stop [x] out) :
    Reaches prog env pc [] out := by
  obtain ⟨part,valid,rfl⟩ := seg
  let xs := compileHighExpr e
  let pre := prog.take pc
  let suf := prog.drop (pc + xs.length)
  have len : pre.length = pc := by simp [pre, Nat.min_eq_left valid]
  have size := congrArg List.length part
  simp only [List.length_append, List.length_take, Nat.min_eq_left valid] at size
  intro fuel h
  obtain ⟨extra, rfl⟩ : ∃ m, fuel = xs.length + m := ⟨fuel - xs.length, by unfold xs; omega⟩
  have step := evalYarvLoop_append_straight pre xs suf [] [x] env extra
    (compileHighExpr_all_straight e) (compileHighExpr_refines_evalHighExpr e env [] x value)
  have eq : pre ++ xs ++ suf = prog := part.symm
  rw [eq, len] at step
  rw [step]
  exact next _ (by unfold xs at h; omega)

theorem failure (seg : Segment prog pc stop e) (fault : zeroPrefix env (compileHighExpr e)) :
    Reaches prog env pc [] (.raised "ZeroDivisionError") := by
  obtain ⟨xs,ys,x,tail,instr,kind,eq,run⟩ := fault []
  have straight : ∀ i ∈ xs, instrIsStraight i = true := by
    intro i hi
    exact compileHighExpr_all_straight e i (by rw [eq]; exact List.mem_append_left _ hi)
  have len : (prog.take pc).length = pc := by simp [Nat.min_eq_left seg.valid]
  have part := seg.part
  rw [eq, ← List.append_assoc, List.append_assoc (prog.take pc ++ xs), List.cons_append] at part
  have size := congrArg List.length part
  simp only [List.length_append,len,List.length_cons] at size
  intro fuel h
  obtain ⟨k,rfl⟩ : ∃ k, fuel = xs.length + (k+1) := ⟨fuel-xs.length-1,by omega⟩
  have step := evalYarvLoop_append_straight (prog.take pc) xs (instr :: (ys ++ prog.drop stop))
    [] _ env (k+1) straight run
  have op := getElem?_append_length (prog.take pc ++ xs) (instr :: (ys ++ prog.drop stop))
  rw [← part,len] at step
  rw [← part,List.length_append,len] at op
  rw [step,evalYarvLoop,op]
  rcases kind with rfl | rfl <;> rfl

theorem leaf (a : HighExpr) (s : Nat) (seg : Segment prog pc s a)
    (typed : initializedExpr live a = true) (done : ∀ env v, AtPC prog env s [v] v) :
    OutcomesAt prog live pc (.leaf (.atom a)) := by
  intro env init
  rcases initializedCases init a typed with ⟨x,h⟩ | ⟨h,fault⟩
  · simp only [ProcTree.denote,ProcValue.eval,h,arithmeticResult]
    exact success seg h (done env _)
  · simp only [ProcTree.denote,ProcValue.eval,h,arithmeticResult]
    exact failure seg fault

theorem storeReturn (i : Nat) (a : HighExpr) (s : Nat)
    (seg : Segment prog pc s a) (typed : initializedExpr live a = true)
    (dupOp : prog[s]? = some .dup) (write : prog[s+1]? = some (.setlocal i))
    (done : ∀ env v, AtPC prog (updateLocal env i v) (s+2) [v] v) :
    OutcomesAt prog live pc (.storeReturn i (.atom a)) := by
  intro env init
  rcases initializedCases init a typed with ⟨x,h⟩ | ⟨h,fault⟩
  · simp only [ProcTree.denote,ProcValue.eval,h,arithmeticResult]
    apply success seg h
    obtain ⟨hp,_⟩ := List.getElem?_eq_some_iff.mp write
    intro fuel enough
    let v := YarvVal.int x
    rw [evalYarvLoop_step_inr fuel prog s (s+1) [v] [v,v] env env _ (by omega) dupOp rfl]
    rw [evalYarvLoop_step_inr _ prog (s+1) (s+2) [v,v] [v] env (updateLocal env i v) _
      (by omega) write rfl]
    exact done env v _ (by omega)
  · simp only [ProcTree.denote,ProcValue.eval,h,arithmeticResult]
    exact failure seg fault

theorem bind (i : Nat) (a : HighExpr) (s : Nat) {tail : ProcTree}
    (seg : Segment prog pc s a) (typed : initializedExpr live a = true)
    (op : prog[s]? = some (.setlocal i))
    (next : OutcomesAt prog (fun j => j == i || live j) (s+1) tail) :
    OutcomesAt prog live pc (.bind i (.atom a) tail) := by
  intro env init
  rcases initializedCases init a typed with ⟨x,h⟩ | ⟨h,fault⟩
  · simp only [ProcTree.denote,ProcValue.eval,h]
    apply success seg h
    intro fuel bound
    obtain ⟨hp,_⟩ := List.getElem?_eq_some_iff.mp op
    rw [evalYarvLoop_step_inr fuel prog s (s+1) [.int x] [] env (updateLocal env i (.int x)) _
      (by omega) op rfl]
    refine next _ ?_ _ (by omega)
    intro j hj
    by_cases eq : j = i
    · subst j; exact ⟨x,by simp [updateLocal]⟩
    · simp [eq] at hj
      simpa [updateLocal,eq] using init j hj
  · simp [ProcTree.denote,ProcValue.eval,h,arithmeticResult]
    exact failure seg fault

def GuardAt (prog : List YarvInstr) (live : Nat → Bool) (pc stop : Nat) (a : ProcValue) :=
  ∀ env, Initialized live env →
    (∃ x, a.eval env = some x ∧ ∀ out, Reaches prog env stop [x] out → Reaches prog env pc [] out) ∨
    (a.eval env = none ∧ Reaches prog env pc [] (.raised "ZeroDivisionError"))

theorem atom (a : HighExpr) (s : Nat) (seg : Segment prog pc s a)
    (typed : validGuard live a = true) : GuardAt prog live pc s (.atom a) := by
  intro env init
  rcases guardCases init a typed with ⟨x,h⟩ | ⟨h,fault⟩
  · exact .inl ⟨x,h,fun _ => success seg h⟩
  · exact .inr ⟨h,failure seg fault⟩

theorem short (flag : Bool) {a b : ProcValue} (mid s : Nat)
    (left : GuardAt prog live pc mid a)
    (dupOp : prog[mid]? = some .dup)
    (op : prog[mid+1]? = some (shortBranch flag s))
    (popOp : prog[mid+2]? = some .pop)
    (lt : mid+1 < s)
    (right : GuardAt prog live (mid+3) s b) :
    GuardAt prog live pc s (.short flag a b) := by
  intro env init
  rcases left env init with ⟨x,hx,l⟩ | ⟨hx,fault⟩
  case inr => exact .inr ⟨by simp [ProcValue.eval,hx],fault⟩
  obtain ⟨hp,_⟩ := List.getElem?_eq_some_iff.mp popOp
  by_cases hit : isTruthy x = flag
  · refine .inl ⟨x,by simp [ProcValue.eval,hx,hit],fun v done => l v ?_⟩
    intro fuel h
    rw [evalYarvLoop_step_inr fuel prog mid (mid+1) [x] [x,x] env env _ (by omega) dupOp rfl]
    rw [evalYarvLoop_step_inr _ prog (mid+1) s [x,x] [x] env env _ (by omega) op
      (by cases flag <;> simp [shortBranch,evalYarvStep,hit])]
    exact done _ (by omega)
  have skip : ∀ v, Reaches prog env (mid+3) [] v → Reaches prog env pc [] v := by
    intro v done
    apply l v
    intro fuel h
    rw [evalYarvLoop_step_inr fuel prog mid (mid+1) [x] [x,x] env env _ (by omega) dupOp rfl]
    rw [evalYarvLoop_step_inr _ prog (mid+1) (mid+2) [x,x] [x] env env _ (by omega) op
      (by cases flag <;> cases hx' : isTruthy x <;> simp [shortBranch,evalYarvStep,hx'] <;> simp [hx'] at hit)]
    rw [evalYarvLoop_step_inr _ prog (mid+2) (mid+3) [x] [] env env _ (by omega) popOp rfl]
    exact done _ (by omega)
  rcases right env init with ⟨y,hy,r⟩ | ⟨hy,fault⟩
  · exact .inl ⟨y,by simp [ProcValue.eval,hx,hit,hy],fun v done => skip v (r v done)⟩
  · exact .inr ⟨by simp [ProcValue.eval,hx,hit,hy],skip _ fault⟩

theorem predicate (a : ProcValue) (s : Nat) (guard : GuardAt prog live pc s a)
    (done : ∀ env v, AtPC prog env s [v] v) :
    OutcomesAt prog live pc (.leaf a) := by
  intro env init
  rcases guard env init with ⟨x,h,k⟩ | ⟨h,fault⟩
  · simp only [ProcTree.denote,h,arithmeticResult]
    exact k _ (done env x)
  · simp only [ProcTree.denote,h,arithmeticResult]
    exact fault

theorem choose (a : ProcValue) (s l r : Nat) {yes no : ProcTree}
    (guard : GuardAt prog live pc s a)
    (op : prog[s]? = some (.branchunless r)) (jump : prog[s+1]? = some (.jump l))
    (lt : s+1 < l) (rt : s < r)
    (t : OutcomesAt prog live l yes) (f : OutcomesAt prog live r no) :
    OutcomesAt prog live pc (.choose a yes no) := by
  intro env init
  rcases guard env init with ⟨x,h,k⟩ | ⟨h,fault⟩
  · apply k
    intro fuel bound
    obtain ⟨hp,_⟩ := List.getElem?_eq_some_iff.mp jump
    cases b : isTruthy x with
    | true =>
      simp [ProcTree.denote,h,b]
      rw [evalYarvLoop_step_inr fuel prog s (s+1) [x] [] env env _ (by omega) op
        (by simp [evalYarvStep,b])]
      rw [evalYarvLoop_step_inr _ prog (s+1) l [] [] env env _ (by omega) jump rfl]
      exact t env init _ (by omega)
    | false =>
      simp [ProcTree.denote,h,b]
      rw [evalYarvLoop_step_inr fuel prog s r [x] [] env env _ (by omega) op
        (by simp [evalYarvStep,b])]
      exact f env init _ (by omega)
  · simp [ProcTree.denote,h,arithmeticResult]
    exact fault

end OutcomesAt

-- The source guard evaluates its right operand only when the left demands it.
def ProcGuard.eval (env : Nat → YarvVal) : ProcGuard → Option Bool
  | .atom a => (a.eval env).map isTruthy
  | .both a b => (a.eval env).bind fun x => if x then b.eval env else some false
  | .either a b => (a.eval env).bind fun x => if x then some true else b.eval env

theorem ProcGuard.expand_eval (g : ProcGuard) (yes no : ProcTree) (env : Nat → YarvVal) :
    (g.expand yes no).denote env =
      (g.eval env).bind fun x => if x then yes.denote env else no.denote env := by
  induction g generalizing yes no with
  | atom a => cases h : a.eval env <;> simp [expand,eval,ProcTree.denote,h]
  | both a b ia ib | either a b ia ib =>
    rw [expand,ia,ib,eval]
    cases a.eval env with
    | none => rfl
    | some x => cases x <;> rfl

def ProcPlan.denote (env : Nat → YarvVal) : ProcPlan → Option YarvVal
  | .leaf e | .storeReturn _ e => e.eval env
  | .bind i a body => (a.eval env).bind fun x => body.denote (updateLocal env i x)
  | .choose g yes no => (g.eval env).bind fun x => if x then yes.denote env else no.denote env

theorem ProcPlan.expand_denote (p : ProcPlan) (env : Nat → YarvVal) :
    p.expand.denote env = p.denote env := by
  induction p generalizing env with
  | leaf | storeReturn => rfl
  | bind i a body ih => simp [expand,ProcTree.denote,denote,ih]
  | choose g yes no t f => simp [expand,ProcGuard.expand_eval,denote,t,f]

-- A VM failure cannot serve as a negative match or a Ruby exception.
def matcherResult : YarvOutcome → Option (Except String Bool)
  | .returned v => some (.ok (isTruthy v))
  | .raised exc => some (.error exc)
  | _ => none

def sourceMatcherResult : Option YarvVal → Except String Bool
  | some v => .ok (isTruthy v)
  | none => .error "ZeroDivisionError"

theorem matcherResult_eq (v : Option YarvVal) :
    matcherResult (arithmeticResult v) = some (sourceMatcherResult v) := by
  cases v <;> rfl

-- A statement prefix discards its result and shares a continuation.
inductive StatementPrefix where
  | done
  | store (i : Nat) (e : HighExpr) (rest : StatementPrefix)
  | branch (g : ProcGuard) (yes no rest : StatementPrefix)

def StatementPrefix.thenPlan : StatementPrefix → ProcPlan → ProcPlan
  | .done, k => k
  | .store i e rest, k => .bind i (.atom e) (rest.thenPlan k)
  | .branch g yes no rest, k =>
    let next := rest.thenPlan k
    .choose g (yes.thenPlan next) (no.thenPlan next)

def StatementPrefix.lower : StatementPrefix → Nat → List YarvInstr
  | .done, _ => []
  | .store i e rest, pc =>
    let code := compileHighExpr e
    code ++ [.setlocal i] ++ rest.lower (pc + code.length + 1)
  | .branch g yes no rest, pc =>
    let left := pc + g.width
    let first := yes.lower left
    let right := left + first.length + 1
    let second := no.lower right
    let joinPC := right + second.length
    g.lower pc left right ++ first ++ [.jump joinPC] ++ second ++ rest.lower joinPC

-- A shared suffix may only assume slots live on every incoming edge.
theorem OutcomesAt.weaken {needed : Nat → Bool} {tree : ProcTree}
    (next : OutcomesAt prog needed pc tree)
    (available : ∀ i, needed i = true → live i = true) :
    OutcomesAt prog live pc tree := by
  intro env init
  exact next env (fun i h => init i (available i h))

theorem OutcomesAt.forward {target : Nat} {tree : ProcTree}
    (op : prog[pc]? = some (.jump target)) (lt : pc < target)
    (next : OutcomesAt prog live target tree) : OutcomesAt prog live pc tree := by
  intro env init fuel h
  obtain ⟨hp, _⟩ := List.getElem?_eq_some_iff.mp op
  rw [evalYarvLoop_step_inr fuel prog pc target [] [] env env _ (by omega) op rfl]
  exact next env init _ (by omega)

end Rails.CrubyYarvSemantics
