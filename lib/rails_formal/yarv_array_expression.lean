namespace Rails.CrubyYarvSemantics

inductive ComparisonInsn where
  | putZero | putOne | putInt (n : Int)
  | getlocal (depth slot : Nat)
  | compare (opcode mid : String) (flags argc : Nat)
  | compare2 (opcode first : String) (flags argc : Nat) (second : String) (flags2 argc2 : Nat)
  | leave

inductive ArrayInsn where
  | plain (op : ExpressionInsn)
  | build (n : Nat)
  | duplicate (values : List YarvVal)
  | newSend (count selector : Nat)
  | dupSend (values : List YarvVal) (mid : String) (argc : Nat)
  | pushNil
  | call (opcode mid : String) (flags argc : Nat)
  | capture (slot : Nat)
  | blockSend (mid : String) (flags argc : Nat) (body : List ComparisonInsn)

def decodeOperand (outer inner : Nat) (stack : List ArrayBound)
    (ins : ComparisonInsn) : Option (List ArrayBound) := do
  match ins with
  | .putZero => return .literal 0 :: stack
  | .putOne => return .literal 1 :: stack
  | .putInt n => return .literal n :: stack
  | .getlocal 0 3 => return .element :: stack
  | .getlocal 1 slot =>
    guard (3 ≤ slot ∧ slot ≤ inner + 2)
    return .localSlot (outer + inner + 2 - slot) :: stack
  | .getlocal 2 slot =>
    guard (3 ≤ slot ∧ slot ≤ outer + 2)
    return .localSlot (outer + 2 - slot) :: stack
  | .compare opcode selector 16 1 =>
    let y :: x :: rest := stack | none
    let op ← match opcode, selector with
      | "opt_plus", "+" => some ArrayOp.plus
      | "opt_minus", "-" => some ArrayOp.minus
      | "opt_mult", "*" => some ArrayOp.mult
      | _, _ => none
    return .bin op x y :: rest
  | .compare "opt_send_without_block" "-@" 16 0 =>
    let x :: rest := stack | none
    return .bin .minus (.literal 0) x :: rest
  | _ => none

def ArrayOp.insn : ArrayOp → ComparisonInsn
  | .plus => .compare "opt_plus" "+" 16 1
  | .minus => .compare "opt_minus" "-" 16 1
  | .mult => .compare "opt_mult" "*" 16 1

def ArrayBound.scoped (arity : Nat) : ArrayBound → Prop
  | .localSlot i => i < arity
  | .bin _ l r => l.scoped arity ∧ r.scoped arity
  | _ => True

def ArrayBound.compile (outer inner : Nat) : ArrayBound → List ComparisonInsn
  | .element => [.getlocal 0 3]
  | .literal n => [if n = 0 then .putZero else if n = 1 then .putOne else .putInt n]
  | .localSlot i =>
    if i < outer then [.getlocal 2 (outer + 2 - i)]
    else [.getlocal 1 (outer + inner + 2 - i)]
  | .bin op l r => l.compile outer inner ++ r.compile outer inner ++ [op.insn]

theorem ArrayBound.decode_compile (outer inner : Nat) (expr : ArrayBound)
    (h : expr.scoped (outer + inner)) (stack : List ArrayBound) :
    (expr.compile outer inner).foldlM (decodeOperand outer inner) stack = some (expr :: stack) := by
  induction expr generalizing stack with
  | element => rfl
  | literal n =>
    by_cases hz : n = 0
    · subst n; rfl
    by_cases ho : n = 1
    · subst n; rfl
    simp [compile, hz, ho, decodeOperand]
  | localSlot i =>
    change i < outer + inner at h
    by_cases hi : i < outer
    · have hs : 3 ≤ outer + 2 - i ∧ outer + 2 - i ≤ outer + 2 := by omega
      have he : outer + 2 - (outer + 2 - i) = i := by omega
      simp [compile, hi, decodeOperand, hs, he, guard]
    · have hs : 3 ≤ outer + inner + 2 - i ∧ outer + inner + 2 - i ≤ inner + 2 := by omega
      have he : outer + inner + 2 - (outer + inner + 2 - i) = i := by omega
      simp [compile, hi, decodeOperand, hs, he, guard]
  | bin op l r il ir =>
    change l.scoped _ ∧ r.scoped _ at h
    simp only [compile, List.foldlM_append, il h.1, Option.bind_eq_bind, Option.bind, ir h.2]
    cases op <;> rfl

def comparisonParts (body : List ComparisonInsn) : Option (String × String × List ComparisonInsn) :=
  match body.reverse with
  | .leave :: .compare2 "opt_neq" "==" 16 1 "!=" 16 1 :: rev =>
    some ("opt_neq", "!=", rev.reverse)
  | .leave :: .compare op mid 16 1 :: rev =>
    if op == "opt_neq" then none else some (op, mid, rev.reverse)
  | _ => none

def decodeComparison (outer inner : Nat) (mid : String)
    (body : List ComparisonInsn) : Option YarvInstr := do
  let (opcode, selector, operands) ← comparisonParts body
  let [rhs, lhs] ← operands.foldlM (decodeOperand outer inner) [] | none
  let kind ← match mid with
    | "any?" => some ArrayTest.anyTrue
    | "all?" => some ArrayTest.allTrue
    | "none?" => some ArrayTest.noneTrue
    | "one?" => some ArrayTest.oneTrue
    | _ => none
  let cmp ← match opcode, selector with
    | "opt_lt", "<" => some ArrayCmp.lt
    | "opt_le", "<=" => some ArrayCmp.le
    | "opt_gt", ">" => some ArrayCmp.gt
    | "opt_ge", ">=" => some ArrayCmp.ge
    | "opt_eq", "==" => some ArrayCmp.eq
    | "opt_neq", "!=" => some ArrayCmp.neq
    | _, _ => none
  return .arrayCompare kind cmp lhs rhs

def ArrayBound.asInt (args : Nat → Int) (item : Int) : ArrayBound → Int
  | .element => item
  | .localSlot i => args i
  | .literal n => n
  | .bin op x y =>
    match op with
    | .plus => x.asInt args item + y.asInt args item
    | .minus => x.asInt args item - y.asInt args item
    | .mult => x.asInt args item * y.asInt args item

theorem ArrayBound.read_asInt (args : Nat → Int) (item : Int) (expr : ArrayBound) :
    expr.read (fun i => .int (args i)) (.int item) = .int (expr.asInt args item) := by
  induction expr with
  | bin op x y hx hy => cases op <;> simp [read, asInt, hx, hy]
  | _ => rfl

def runOperand (outer inner : Nat) (args : Nat → Int) (item : Int)
    (stack : List Int) (ins : ComparisonInsn) : Option (List Int) :=
  match ins with
  | .putZero => some (0 :: stack)
  | .putOne => some (1 :: stack)
  | .putInt n => some (n :: stack)
  | .getlocal 0 3 => some (item :: stack)
  | .getlocal 1 slot =>
    if 3 ≤ slot ∧ slot ≤ inner + 2 then some (args (outer + inner + 2 - slot) :: stack) else none
  | .getlocal 2 slot =>
    if 3 ≤ slot ∧ slot ≤ outer + 2 then some (args (outer + 2 - slot) :: stack) else none
  | .compare opcode selector 16 1 =>
    match stack with
    | y :: x :: rest =>
      match opcode, selector with
      | "opt_plus", "+" => some ((x + y) :: rest)
      | "opt_minus", "-" => some ((x - y) :: rest)
      | "opt_mult", "*" => some ((x * y) :: rest)
      | _, _ => none
    | _ => none
  | .compare "opt_send_without_block" "-@" 16 0 =>
    match stack with
    | x :: rest => some ((-x) :: rest)
    | [] => none
  | _ => none

theorem runOperand_decode (outer inner : Nat) (args : Nat → Int) (item : Int)
    (stack next : List ArrayBound) (ins : ComparisonInsn)
    (h : decodeOperand outer inner stack ins = some next) :
    runOperand outer inner args item (stack.map (ArrayBound.asInt args item)) ins =
      some (next.map (ArrayBound.asInt args item)) := by
  unfold decodeOperand at h
  split at h
  all_goals simp [guard] at h
  all_goals try subst next; rfl
  case h_5 =>
    split at h
    · simp at h
      subst next
      simp [runOperand, *, ArrayBound.asInt]
    · contradiction
  case h_6 =>
    split at h
    · simp at h
      subst next
      simp [runOperand, *, ArrayBound.asInt]
    · contradiction
  case h_8 =>
    split at h <;> simp at h
    subst next
    simp [runOperand, ArrayBound.asInt]
  split at h
  · split at h <;> simp at h
    all_goals subst next; rfl
  · contradiction

theorem runOperands_decode (outer inner : Nat) (args : Nat → Int) (item : Int)
    (code : List ComparisonInsn) (stack next : List ArrayBound)
    (h : code.foldlM (decodeOperand outer inner) stack = some next) :
    code.foldlM (runOperand outer inner args item) (stack.map (ArrayBound.asInt args item)) =
      some (next.map (ArrayBound.asInt args item)) := by
  induction code generalizing stack with
  | nil => simp at h; subst next; rfl
  | cons ins code ih =>
    cases hs : decodeOperand outer inner stack ins with
    | none => simp [List.foldlM_cons, hs] at h
    | some mid =>
      simp [List.foldlM_cons, hs] at h
      simpa [List.foldlM_cons, runOperand_decode outer inner args item stack mid ins hs] using
        ih mid h

def rawOperands (raw : List ArrayInsn) : Option (List ComparisonInsn) :=
  match raw.reverse with
  | .plain .leave :: .blockSend _ 0 0 body :: _ =>
    (comparisonParts body).map fun parts => parts.2.2
  | _ => none

def runRawTest (outer inner : Nat) (raw : List ArrayInsn) (args : Nat → Int)
    (item : Int) : Option YarvVal := do
  let [y, x] ← (rawOperands raw).bind (fun code => code.foldlM (runOperand outer inner args item) []) | none
  let .plain .leave :: .blockSend _ 0 0 body :: _ := raw.reverse | none
  let (op, mid, _) ← comparisonParts body
  match op, mid with
  | "opt_lt", "<" => return .bool (decide (x < y))
  | "opt_le", "<=" => return .bool (decide (x ≤ y))
  | "opt_gt", ">" => return .bool (decide (x > y))
  | "opt_ge", ">=" => return .bool (decide (x ≥ y))
  | "opt_eq", "==" => return .bool (decide (x = y))
  | "opt_neq", "!=" => return .bool (decide (x ≠ y))
  | _, _ => none

theorem rawOperands_agree (outer inner : Nat) (raw : List ArrayInsn) (lhs rhs : ArrayBound)
    (h : (rawOperands raw).bind (fun code => code.foldlM (decodeOperand outer inner) []) =
      some [rhs, lhs]) (args : Nat → Int) (item : Int) :
    (rawOperands raw).bind (fun code => code.foldlM (runOperand outer inner args item) []) =
      some [rhs.asInt args item, lhs.asInt args item] := by
  cases he : rawOperands raw with
  | none => rw [he] at h; contradiction
  | some code =>
    rw [he] at h
    exact runOperands_decode outer inner args item code [] [rhs,lhs] h

def decodeRawTest (outer inner : Nat) (raw : List ArrayInsn) : Option YarvInstr :=
  match raw.reverse with
  | .plain .leave :: .blockSend mid 0 0 body :: _ => decodeComparison outer inner mid body
  | _ => none

theorem runRawTest_decode (outer inner : Nat) (raw : List ArrayInsn) (kind : ArrayTest)
    (cmp : ArrayCmp) (lhs rhs : ArrayBound)
    (h : decodeRawTest outer inner raw = some (.arrayCompare kind cmp lhs rhs))
    (args : Nat → Int) (item : Int) :
    runRawTest outer inner raw args item =
      cmp.test lhs rhs (fun i => .int (args i)) (.int item) := by
  unfold decodeRawTest at h
  split at h <;> try contradiction
  rename_i mid body tail hr
  unfold decodeComparison at h
  cases hp : comparisonParts body with
  | none => simp [hp] at h
  | some parts =>
    obtain ⟨op, sel, code⟩ := parts
    simp only [hp, Option.bind_eq_bind, Option.bind] at h
    cases hd : code.foldlM (decodeOperand outer inner) [] with
    | none => simp [hd] at h
    | some stack =>
      simp only [hd] at h
      split at h <;> try contradiction
      rename_i y x
      have he := runOperands_decode outer inner args item code [] [y,x] hd
      unfold runRawTest rawOperands ArrayCmp.test
      simp only [hr, hp, Option.map_some, Option.bind_eq_bind, Option.bind, List.map_nil, List.map_cons] at he ⊢
      rw [he]
      simp only [ArrayBound.read_asInt]
      split at h <;> try contradiction
      all_goals split at h <;> simp at h
      all_goals obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl

theorem ArrayTest.scan_int_congr (kind : ArrayTest) (xs : List Int)
    (f g : YarvVal → Option YarvVal) (agree : ∀ i, f (.int i) = g (.int i)) :
    kind.scan f (xs.map YarvVal.int) = kind.scan g (xs.map YarvVal.int) := by
  induction xs generalizing kind with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, ArrayTest.scan, agree]
    cases g (.int x) with
    | none => rfl
    | some y =>
      simp only
      cases kind.advance (isTruthy y) with
      | inl b => rfl
      | inr k => simp [ih k]

theorem runRawScan_decode (outer inner : Nat) (raw : List ArrayInsn) (kind : ArrayTest)
    (cmp : ArrayCmp) (lhs rhs : ArrayBound)
    (h : decodeRawTest outer inner raw = some (.arrayCompare kind cmp lhs rhs))
    (args : Nat → Int) (xs : List Int) :
    kind.scan (fun v => match v with
      | .int i => runRawTest outer inner raw args i
      | _ => none) (xs.map YarvVal.int) =
    kind.scan (cmp.test lhs rhs (fun i => .int (args i))) (xs.map YarvVal.int) := by
  apply ArrayTest.scan_int_congr
  exact runRawTest_decode outer inner raw kind cmp lhs rhs h args

def decodeArrayInsn (arity : Nat) : ArrayInsn → Option YarvInstr
  | .blockSend mid 0 0 body => decodeComparison 0 arity mid body
  | .plain op => decodeExpressionInsn arity op
  | .build n => some (.newarray n)
  | .duplicate values => some (.putobject (.arr values))
  | .newSend (n+1) 6 => some (.arrayInclude n)
  | .dupSend values "include?" 1 => some (.literalInclude values)
  | .pushNil => some (.putobject .nilVal)
  | .call "opt_length" "length" 16 0 | .call "opt_size" "size" 16 0 => some .opt_length
  | .call "opt_send_without_block" "any?" 16 0 => some (.arrayTest .anyTrue)
  | .call "opt_send_without_block" "all?" 16 0 => some (.arrayTest .allTrue)
  | .call "opt_send_without_block" "none?" 16 0 => some (.arrayTest .noneTrue)
  | .call "opt_send_without_block" "one?" 16 0 => some (.arrayTest .oneTrue)
  | .call "opt_send_without_block" "include?" 16 1 => some .arrayMember
  | .call "opt_empty_p" "empty?" 16 0 => some .opt_empty_p
  | .call "opt_aref" "[]" 16 1 => some .opt_aref
  | .capture _ => none
  | _ => none

def decodeArrayClosure (outer inner : Nat) (raw : List ArrayInsn) : Option (List YarvInstr) :=
  raw.mapM (fun insn =>
    match insn with
    | .blockSend mid 0 0 body => decodeComparison outer inner mid body
    | .capture s =>
      if 3 ≤ s ∧ s ≤ outer + 2 then
        some (.getlocal (outer + 2 - s))
      else none
    | .plain (.getlocal_WC_0 s) =>
      if 3 ≤ s ∧ s ≤ inner + 2 then
        some (.getlocal (outer + inner + 2 - s))
      else none
    | op => decodeArrayInsn (outer + inner) op)

inductive ArrayItem where
  | expr (e : HighExpr)
  | nilItem
  | nested (items : List ArrayItem)

mutual
  def ArrayItem.eval (env : Nat → YarvVal) : ArrayItem → Option YarvVal
    | .expr e => evalHighExpr env e
    | .nilItem => some .nilVal
    | .nested items => (evalItems env items).map YarvVal.arr

  def evalItems (env : Nat → YarvVal) : List ArrayItem → Option (List YarvVal)
    | [] => some []
    | x :: xs => do return (← x.eval env) :: (← evalItems env xs)
end

def ArrayItem.literal : ArrayItem → Option YarvVal
  | .expr (.litInt n) => some (.int n)
  | .expr (.litBool b) => some (.bool b)
  | .nilItem => some .nilVal
  | _ => none

mutual
  def ArrayItem.compile : ArrayItem → List YarvInstr
    | .expr e => compileHighExpr e
    | .nilItem => [.putobject .nilVal]
    | .nested items =>
      match items.mapM ArrayItem.literal with
      | some (x :: xs) => [.putobject (.arr (x :: xs))]
      | _ => compileElements items ++ [.newarray items.length]

  def compileElements : List ArrayItem → List YarvInstr
    | [] => []
    | x :: xs => x.compile ++ compileElements xs
end

def compileArrayItems (items : List ArrayItem) : List YarvInstr :=
  ArrayItem.compile (.nested items)

variable {prog : List YarvInstr} {env : Nat → YarvVal} {pc : Nat}
    {rest : List YarvVal} {v : YarvVal}

theorem literalItemsEval (items : List ArrayItem) (values : List YarvVal)
    (h : items.mapM ArrayItem.literal = some values) :
    items.mapM (ArrayItem.eval env) = some values := by
  induction items generalizing values with
  | nil => simpa using h
  | cons x xs ih =>
    cases hx : x.literal with
    | none => simp [List.mapM_cons, hx] at h
    | some v =>
      have value : ArrayItem.eval env x = some v := by
        cases x with
        | nilItem => exact hx
        | nested _ => contradiction
        | expr e => cases e <;> simp_all [ArrayItem.literal, ArrayItem.eval, evalHighExpr]
      cases hs : xs.mapM ArrayItem.literal with
      | none => simp [List.mapM_cons, hx, hs] at h
      | some vs =>
        simp [List.mapM_cons, hx, hs] at h
        subst values
        simp [List.mapM_cons, value, ih vs hs]

theorem AtPC.literalArray (xs : List YarvVal)
    (op : prog[pc]? = some (.putobject (.arr xs)))
    (next : AtPC prog env (pc + 1) [.arr xs] v) :
    AtPC prog env pc [] v := by
  intro fuel h
  obtain ⟨hp, _⟩ := List.getElem?_eq_some_iff.mp op
  rw [evalYarvLoop_step_inr fuel prog pc (pc + 1) [] [.arr xs]
    env env _ (by omega) op rfl]
  exact next _ (by omega)

theorem evalItems_eq (items : List ArrayItem) :
    evalItems env items = items.mapM (ArrayItem.eval env) := by
  induction items with
  | nil => rfl
  | cons x xs ih => simp [evalItems, List.mapM_cons, ih]

def Pushes (env : Nat → YarvVal) (code : List YarvInstr) (xs : List YarvVal) : Prop :=
  (∀ i ∈ code, ∀ idx, i ≠ .setlocal idx) ∧
  ∀ stack, execStraight code stack env = some (xs.reverse ++ stack)

theorem buildAfter {code : List YarvInstr} {xs : List YarvVal}
    (h : Pushes env code xs) : Pushes env (code ++ [.newarray xs.length]) [.arr xs] := by
  constructor
  · intro i hi idx
    rcases List.mem_append.mp hi with hi | hi
    · exact h.1 i hi idx
    · simp at hi
      simp [hi]
  · intro stack
    rw [execStraight_append _ _ _ _ h.1, h.2]
    simp [execStraight, evalYarvStep, Nat.not_lt.mpr (Nat.le_add_right xs.length stack.length)]

mutual
  theorem itemPushes (item : ArrayItem) (value : YarvVal)
      (h : ArrayItem.eval env item = some value) : Pushes env item.compile [value] := by
    cases item with
    | nilItem =>
      simp [ArrayItem.eval] at h
      subst value
      simp [Pushes, ArrayItem.compile, execStraight, evalYarvStep]
    | expr e =>
      exact ⟨compileHighExpr_no_setlocal e, fun stack =>
        compileHighExpr_refines_evalHighExpr e env stack value h⟩
    | nested items =>
      simp only [ArrayItem.eval, Option.map_eq_some_iff] at h
      obtain ⟨vs, hv, rfl⟩ := h
      simp only [ArrayItem.compile]
      split
      · rename_i x xs lit
        have same := literalItemsEval (env := env) items (x :: xs) lit
        rw [← evalItems_eq, hv] at same
        cases same
        simp [Pushes, execStraight, evalYarvStep]
      · obtain ⟨len, run⟩ := elementsPushes items vs hv
        rw [← len]
        exact buildAfter run

  theorem elementsPushes (items : List ArrayItem) (vs : List YarvVal)
      (h : evalItems env items = some vs) :
      vs.length = items.length ∧ Pushes env (compileElements items) vs := by
    cases items with
    | nil =>
      simp [evalItems] at h
      subst vs
      simp [Pushes, compileElements, execStraight]
    | cons x xs =>
      simp only [evalItems, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨v,hv,tail,ht,rfl⟩ := h
      obtain ⟨lx,run⟩ := elementsPushes xs tail ht
      have first := itemPushes x v hv
      refine ⟨by simp [lx], ?_, ?_⟩
      · intro i hi idx
        rw [compileElements] at hi
        exact (List.mem_append.mp hi).elim (fun h => first.1 i h idx) (fun h => run.1 i h idx)
      · intro stack
        rw [compileElements, execStraight_append _ _ _ _ first.1, first.2]
        simp [run.2]
end

mutual
  theorem ArrayItem.compile_straight (item : ArrayItem) :
      item.compile.all instrIsStraight = true := by
    cases item with
    | expr e => exact List.all_eq_true.mpr (compileHighExpr_all_straight e)
    | nilItem => rfl
    | nested items =>
      simp only [ArrayItem.compile]
      split
      · rfl
      · rw [List.all_append, compileElements_straight items]
        rfl

  theorem compileElements_straight (items : List ArrayItem) :
      (compileElements items).all instrIsStraight = true := by
    cases items with
    | nil => rfl
    | cons x xs =>
      rw [compileElements, List.all_append, x.compile_straight, compileElements_straight xs]
      rfl
end

theorem compileArrayItems_straight (items : List ArrayItem) :
    (compileArrayItems items).all instrIsStraight = true :=
  ArrayItem.compile_straight (.nested items)

theorem AtPC.arrayOperands (items : List ArrayItem) (xs : List YarvVal)
    (suffix : List YarvInstr) (code : prog = compileElements items ++ suffix)
    (source : evalItems env items = some xs)
    (next : AtPC prog env (compileElements items).length xs.reverse v) :
    AtPC prog env 0 [] v := by
  have exec := (elementsPushes items xs source).2.2 []
  rw [List.append_nil] at exec
  intro fuel h
  let body := compileElements items
  have len : prog.length = body.length + suffix.length := by rw [code, List.length_append]
  obtain ⟨extra,rfl⟩ : ∃ m, fuel = body.length + m := ⟨fuel - body.length,by omega⟩
  have step := evalYarvLoop_append_straight [] body suffix [] xs.reverse env extra
    (List.all_eq_true.mp (compileElements_straight items)) exec
  change evalYarvLoop (body.length + extra) (body ++ suffix) 0 [] env =
    evalYarvLoop extra (body ++ suffix) (0 + body.length) xs.reverse env at step
  have same : body ++ suffix = prog := code.symm
  rw [same, Nat.zero_add] at step
  rw [step]
  exact next extra (by change prog.length ≤ body.length + extra; omega)

theorem AtPC.arrayInclude (xs : List YarvVal) (needle : YarvVal)
    (op : prog[pc]? = some (.arrayInclude xs.length))
    (next : AtPC prog env (pc+1) [.bool (xs.any (fun x => x == needle))] v) :
    AtPC prog env pc (needle :: xs.reverse) v := by
  intro fuel h
  obtain ⟨hp, _⟩ := List.getElem?_eq_some_iff.mp op
  rw [evalYarvLoop_step_inr fuel prog pc (pc+1) (needle :: xs.reverse)
    [.bool (xs.any (fun x => x == needle))] env env _ (by omega) op
    (by simp [evalYarvStep, List.take_of_length_le, List.drop_eq_nil_of_le])]
  exact next _ (by omega)

theorem AtPC.arrayMember (xs : List YarvVal) (needle : YarvVal)
    (op : prog[pc]? = some .arrayMember)
    (next : AtPC prog env (pc+1) [.bool (xs.any (fun x => x == needle))] v) :
    AtPC prog env pc [needle,.arr xs] v := by
  intro fuel h
  obtain ⟨hp, _⟩ := List.getElem?_eq_some_iff.mp op
  rw [evalYarvLoop_step_inr fuel prog pc (pc+1) [needle,.arr xs]
    [.bool (xs.any (fun x => x == needle))] env env _ (by omega) op rfl]
  exact next _ (by omega)

theorem AtPC.literalInclude (xs : List YarvVal) (needle : YarvVal)
    (op : prog[pc]? = some (.literalInclude xs))
    (next : AtPC prog env (pc+1) [.bool (xs.any (fun x => x == needle))] v) :
    AtPC prog env pc [needle] v := by
  intro fuel h
  obtain ⟨hp, _⟩ := List.getElem?_eq_some_iff.mp op
  rw [evalYarvLoop_step_inr fuel prog pc (pc+1) [needle]
    [.bool (xs.any (fun x => x == needle))] env env _ (by omega) op rfl]
  exact next _ (by omega)

theorem AtPC.nestedArray (items : List ArrayItem) (xs : List YarvVal)
    (suffix : List YarvInstr) (code : prog = compileArrayItems items ++ suffix)
    (source : evalItems env items = some xs)
    (next : AtPC prog env (compileArrayItems items).length [.arr xs] v) :
    AtPC prog env 0 [] v := by
  have evaluated : ArrayItem.eval env (.nested items) = some (.arr xs) := by
    simp [ArrayItem.eval, source]
  have exec : execStraight (compileArrayItems items) [] env = some [.arr xs] :=
    (itemPushes _ _ evaluated).2 []
  intro fuel h
  let body := compileArrayItems items
  have len : prog.length = body.length + suffix.length := by rw [code, List.length_append]
  obtain ⟨extra,rfl⟩ : ∃ m, fuel = body.length + m := ⟨fuel - body.length,by omega⟩
  have step := evalYarvLoop_append_straight [] body suffix [] [.arr xs] env extra
    (List.all_eq_true.mp (compileArrayItems_straight items)) exec
  change evalYarvLoop (body.length + extra) (body ++ suffix) 0 [] env =
    evalYarvLoop extra (body ++ suffix) (0 + body.length) [.arr xs] env at step
  have same : body ++ suffix = prog := code.symm
  rw [same, Nat.zero_add] at step
  rw [step]
  exact next extra (by change prog.length ≤ body.length + extra; omega)

theorem AtPC.pushNil (op : prog[pc]? = some (.putobject .nilVal))
    (next : AtPC prog env (pc+1) (.nilVal :: rest) v) :
    AtPC prog env pc rest v := by
  intro fuel h
  obtain ⟨hp, _⟩ := List.getElem?_eq_some_iff.mp op
  rw [evalYarvLoop_step_inr fuel prog pc (pc+1) rest (.nilVal :: rest)
    env env _ (by omega) op rfl]
  exact next _ (by omega)

theorem AtPC.arrayCompare (kind : ArrayTest) (cmp : ArrayCmp) (lhs rhs : ArrayBound)
    (xs ys : List YarvVal)
    (op : prog[pc]? = some (.arrayCompare kind cmp lhs rhs))
    (values : xs.mapM (cmp.test lhs rhs env) = some ys)
    (next : AtPC prog env (pc+1) [.bool (kind.eval ys)] v) :
    AtPC prog env pc [.arr xs] v := by
  intro fuel h
  obtain ⟨hp, _⟩ := List.getElem?_eq_some_iff.mp op
  rw [evalYarvLoop_step_inr fuel prog pc (pc+1) [.arr xs] [.bool (kind.eval ys)]
    env env _ (by omega) op (by simp [evalYarvStep, kind.scan_agrees _ _ _ values])]
  exact next _ (by omega)

theorem AtPC.arrayTest (kind : ArrayTest) (xs : List YarvVal)
    (op : prog[pc]? = some (.arrayTest kind))
    (next : AtPC prog env (pc+1) [.bool (kind.eval xs)] v) :
    AtPC prog env pc [.arr xs] v := by
  intro fuel h
  obtain ⟨hp, _⟩ := List.getElem?_eq_some_iff.mp op
  rw [evalYarvLoop_step_inr fuel prog pc (pc+1) [.arr xs] [.bool (kind.eval xs)]
    env env _ (by omega) op rfl]
  exact next _ (by omega)

theorem AtPC.arrayEmpty (xs : List YarvVal)
    (op : prog[pc]? = some .opt_empty_p)
    (next : AtPC prog env (pc+1) [.bool xs.isEmpty] v) :
    AtPC prog env pc [.arr xs] v := by
  intro fuel h
  obtain ⟨hp, _⟩ := List.getElem?_eq_some_iff.mp op
  rw [evalYarvLoop_step_inr fuel prog pc (pc+1) [.arr xs] [.bool xs.isEmpty]
    env env _ (by omega) op rfl]
  exact next _ (by omega)

theorem AtPC.arrayLength (xs : List YarvVal)
    (op : prog[pc]? = some .opt_length)
    (next : AtPC prog env (pc+1) [.int (Int.ofNat xs.length)] v) :
    AtPC prog env pc [.arr xs] v := by
  intro fuel h
  obtain ⟨hp, _⟩ := List.getElem?_eq_some_iff.mp op
  rw [evalYarvLoop_step_inr fuel prog pc (pc+1) [.arr xs] [.int (Int.ofNat xs.length)]
    env env _ (by omega) op rfl]
  exact next _ (by omega)


theorem AtPC.pushItem (e : HighExpr) (x : YarvVal)
    (part : prog = prog.take pc ++ compileHighExpr e ++ prog.drop (pc + (compileHighExpr e).length))
    (valid : pc ≤ prog.length)
    (value : evalHighExpr env e = some x)
    (next : AtPC prog env (pc + (compileHighExpr e).length) (x :: rest) v) :
    AtPC prog env pc rest v := by
  let xs := compileHighExpr e
  let pre := prog.take pc
  let suf := prog.drop (pc + xs.length)
  have len : pre.length = pc := by simp [pre, Nat.min_eq_left valid]
  have size := congrArg List.length part
  simp only [List.length_append, List.length_take, Nat.min_eq_left valid] at size
  intro fuel h
  obtain ⟨extra, rfl⟩ : ∃ m, fuel = xs.length + m := ⟨fuel - xs.length, by unfold xs; omega⟩
  have step := evalYarvLoop_append_straight pre xs suf rest (x :: rest) env extra
    (compileHighExpr_all_straight e) (compileHighExpr_refines_evalHighExpr e env rest x value)
  have eq : pre ++ xs ++ suf = prog := part.symm
  rw [eq, len] at step
  rw [step]
  exact next _ (by unfold xs at h; omega)


theorem AtPC.arrayBuild (xs : List YarvVal) {rest : List YarvVal}
    (op : prog[pc]? = some (.newarray xs.length))
    (next : AtPC prog env (pc + 1) (.arr xs :: rest) v) :
    AtPC prog env pc (xs.reverse ++ rest) v := by
  intro fuel h
  obtain ⟨hp, _⟩ := List.getElem?_eq_some_iff.mp op
  rw [evalYarvLoop_step_inr fuel prog pc (pc + 1) (xs.reverse ++ rest)
        (.arr xs :: rest) env env _ (by omega) op (by
      have htake : (xs.reverse ++ rest).take xs.length = xs.reverse := by
        simp
      have hdrop : (xs.reverse ++ rest).drop xs.length = rest := by
        simp
      simp [evalYarvStep, htake, hdrop])]
  exact next _ (by omega)

def rubyIndex (xs : List YarvVal) (i : Int) : YarvVal :=
  if i < 0 then
    let pos : Int := Int.ofNat xs.length + i
    if pos < 0 then .nilVal
    else (xs[pos.toNat]?.getD .nilVal)
  else
    (xs[i.toNat]?.getD .nilVal)

theorem AtPC.arrayIndex {prog : List YarvInstr} {env : Nat → YarvVal}
    {pc : Nat} {v : YarvVal}
    (xs : List YarvVal) (i : Int)
    (op : prog[pc]? = some .opt_aref)
    (next : AtPC prog env (pc + 1) [rubyIndex xs i] v) :
    AtPC prog env pc [.int i, .arr xs] v := by
  intro fuel h
  obtain ⟨hp, _⟩ := List.getElem?_eq_some_iff.mp op
  rw [evalYarvLoop_step_inr fuel prog pc (pc + 1)
    [.int i, .arr xs] [rubyIndex xs i] env env _ (by omega) op (by
      simp only [evalYarvStep, rubyIndex]
      split <;> simp_all <;> split <;> simp_all)]
  exact next _ (by omega)

theorem compileArrayItems_returns (items : List ArrayItem) (xs : List YarvVal)
    (source : items.mapM (ArrayItem.eval env) = some xs) :
    let code := compileArrayItems items ++ [.leave]
    evalYarv code.length code env = .returned (.arr xs) := by
  intro code
  suffices run : AtPC code env 0 [] (.arr xs) from run code.length (by omega)
  apply AtPC.nestedArray items xs [.leave] rfl
  · exact (evalItems_eq items).trans source
  · apply AtPC.leave
    simp

theorem intComparison_total (args : Nat → Int) (cmp : ArrayCmp) (lhs rhs : ArrayBound)
    (xs : List Int) :
    ∃ ys, (xs.map YarvVal.int).mapM (cmp.test lhs rhs (fun i => .int (args i))) = some ys := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨ys, hy⟩ := ih
    simp [List.mapM_cons, hy, ArrayCmp.test, ArrayBound.read_asInt, ArrayCmp.apply]

theorem rawArrayScan_returns (outer inner : Nat) (raw : List ArrayInsn)
    (kind : ArrayTest) (cmp : ArrayCmp) (lhs rhs : ArrayBound)
    (items : List ArrayItem) (args : Nat → Int) (xs : List Int)
    (decoded : decodeRawTest outer inner raw = some (.arrayCompare kind cmp lhs rhs))
    (full : decodeArrayClosure outer inner raw = some prog)
    (code : prog = compileArrayItems items ++ [.arrayCompare kind cmp lhs rhs, .leave])
    (source : evalItems (fun i => .int (args i)) items = some (xs.map YarvVal.int)) :
    ∃ b, (kind.scan (fun v => match v with
      | .int i => runRawTest outer inner raw args i
      | _ => none) (xs.map YarvVal.int)).1 = some b ∧
      (decodeArrayClosure outer inner raw).map (fun ops =>
        evalYarv ops.length ops (fun i => .int (args i))) = some (.returned (.bool b)) := by
  obtain ⟨ys, hy⟩ := intComparison_total args cmp lhs rhs xs
  refine ⟨kind.eval ys, ?_, ?_⟩
  · rw [runRawScan_decode outer inner raw kind cmp lhs rhs decoded args xs]
    exact kind.scan_agrees _ _ _ hy
  · rw [full, Option.map_some]
    suffices run : AtPC prog (fun i => .int (args i)) 0 [] (.bool (kind.eval ys)) from
      congrArg some (run prog.length (by omega))
    apply AtPC.nestedArray items _ _ code source
    apply AtPC.arrayCompare kind cmp lhs rhs _ ys _ hy
    · apply AtPC.leave
      rw [code, List.getElem?_append_right (by omega)]
      simp
    · rw [code, List.getElem?_append_right (by omega)]
      simp

def runNativeIndex (limit : Int) (ops : List YarvInstr) (locals : Nat → YarvVal) : YarvOutcome :=
  match execStraight (ops.take (ops.length - 2)) [] locals with
  | some [.int i, .arr _] =>
    if i < -limit ∨ i ≥ limit then .raised "RangeError"
    else evalYarv ops.length ops locals
  | _ => .invalidPc

theorem compileIndex_returns (items : List ArrayItem) (xs : List YarvVal)
    (e : HighExpr) (i : Int)
    (code : prog = compileArrayItems items ++ (compileHighExpr e ++ [.opt_aref,.leave]))
    (source : evalItems env items = some xs)
    (index : evalHighExpr env e = some (.int i)) :
    evalYarv prog.length prog env = .returned (rubyIndex xs i) := by
  suffices run : AtPC prog env 0 [] (rubyIndex xs i) from run prog.length (by omega)
  apply AtPC.nestedArray items xs _ code source
  apply AtPC.pushItem e (.int i) _ _ index
  · apply AtPC.arrayIndex xs i
    · rw [code, ← List.append_assoc, List.getElem?_append_right (by simp)]
      simp
    · apply AtPC.leave
      rw [code, ← List.append_assoc, List.getElem?_append_right (by simp)]
      simp
  · rw [code]
    simp [List.drop_append, List.append_assoc]
  · rw [code, List.length_append]; omega

theorem compileNativeIndex_returns (limit : Int) (items : List ArrayItem) (xs : List YarvVal)
    (e : HighExpr) (i : Int)
    (code : prog = compileArrayItems items ++ (compileHighExpr e ++ [.opt_aref,.leave]))
    (source : evalItems env items = some xs)
    (index : evalHighExpr env e = some (.int i)) :
    runNativeIndex limit prog env =
      if i < -limit ∨ i ≥ limit then .raised "RangeError" else .returned (rubyIndex xs i) := by
  have takeEq : prog.take (prog.length - 2) = compileArrayItems items ++ compileHighExpr e := by
    rw [code, ← List.append_assoc, List.length_append]
    rw [show [YarvInstr.opt_aref, .leave].length = 2 from rfl, Nat.add_sub_cancel, List.take_left]
  have pushed : Pushes env (compileArrayItems items) [.arr xs] :=
    itemPushes (.nested items) _ (by simp [ArrayItem.eval, source])
  have stack : execStraight (prog.take (prog.length - 2)) [] env = some [.int i, .arr xs] := by
    rw [takeEq, execStraight_append _ _ _ _ pushed.1, pushed.2]
    exact compileHighExpr_refines_evalHighExpr e env [.arr xs] (.int i) index
  unfold runNativeIndex
  rw [stack, compileIndex_returns items xs e i code source index]

end Rails.CrubyYarvSemantics
