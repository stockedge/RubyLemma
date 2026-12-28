namespace Rails.CrubyYarvSemantics

-- Expose the frame at termination, including exceptions, without changing
-- the outcome observed by the existing VM.
def runWithLocals (code : List YarvInstr) :
    Nat → Nat → List YarvVal → (Nat → YarvVal) → YarvOutcome × (Nat → YarvVal)
  | 0, _, _, env => (.outOfFuel,env)
  | fuel+1, pc, stack, env =>
    match code[pc]? with
    | none => (.invalidPc,env)
    | some op =>
      match evalYarvStep op pc stack env with
      | .inl result => (result,env)
      | .inr (next,s,l) => runWithLocals code fuel next s l

theorem runWithLocals_outcome (code : List YarvInstr) (fuel pc : Nat)
    (stack : List YarvVal) (env : Nat → YarvVal) :
    (runWithLocals code fuel pc stack env).1 = evalYarvLoop fuel code pc stack env := by
  induction fuel generalizing pc stack env with
  | zero => rfl
  | succ fuel ih =>
    rw [runWithLocals,evalYarvLoop]
    split
    · rfl
    split
    · rfl
    exact ih _ _ _

-- Back edges may consume more steps than the number of instructions.
-- A witnessed exception and its frame are stable at every larger budget.
theorem runWithLocals_raised_more (code : List YarvInstr) (fuel pc : Nat)
    (stack : List YarvVal) (env final : Nat → YarvVal) (error : String)
    (h : runWithLocals code fuel pc stack env = (.raised error,final)) (extra : Nat) :
    runWithLocals code (fuel + extra) pc stack env = (.raised error,final) := by
  induction fuel generalizing pc stack env with
  | zero => simp [runWithLocals] at h
  | succ fuel ih =>
    rw [Nat.succ_add]
    cases op : code[pc]? with
    | none => simp [runWithLocals,op] at h
    | some instr =>
      cases step : evalYarvStep instr pc stack env with
      | inl result => simpa only [runWithLocals,op,step] using h
      | inr state =>
        obtain ⟨next,s,l⟩ := state
        simp only [runWithLocals,op,step] at h ⊢
        exact ih next s l h

-- Evaluate the source independently. Commit only completed assignments.
def ProcPlan.finalEnv (env : Nat → YarvVal) : ProcPlan → (Nat → YarvVal)
  | .leaf _ => env
  | .storeReturn i e =>
    match e.eval env with
    | none => env
    | some v => updateLocal env i v
  | .bind i e rest =>
    match e.eval env with
    | none => env
    | some v => rest.finalEnv (updateLocal env i v)
  | .choose g yes no =>
    match g.eval env with
    | none => env
    | some b => if b then yes.finalEnv env else no.finalEnv env

-- Only stores on the executed path whose right-hand sides returned a value.
def ProcPlan.committed (env : Nat → YarvVal) : ProcPlan → List Nat
  | .leaf _ => []
  | .storeReturn i e => if (e.eval env).isSome then [i] else []
  | .bind i e rest =>
    match e.eval env with
    | none => []
    | some v => i :: rest.committed (updateLocal env i v)
  | .choose g yes no =>
    match g.eval env with
    | none => []
    | some b => if b then yes.committed env else no.committed env

theorem ProcPlan.unchanged_of_not_committed (p : ProcPlan) (env : Nat → YarvVal)
    (j : Nat) (h : j ∉ p.committed env) : p.finalEnv env j = env j := by
  induction p generalizing env with
  | leaf => rfl
  | storeReturn i e =>
    cases hv : e.eval env with
    | none => simp [finalEnv, hv]
    | some v =>
      simp [committed, hv] at h
      simp [finalEnv, hv, updateLocal, h]
  | bind i e rest ih =>
    cases hv : e.eval env with
    | none => simp [finalEnv, hv]
    | some v =>
      simp [committed, hv] at h
      simp only [finalEnv, hv]
      rw [ih _ h.2]
      simp [updateLocal, h.1]
  | choose g yes no iy ino =>
    cases hg : g.eval env with
    | none => simp [finalEnv, hg]
    | some b =>
      cases b <;> simp [finalEnv, committed, hg] at h ⊢
      · exact ino env h
      · exact iy env h

-- The source machine counts statements and guard evaluations. Running out
-- of steps is distinct from an arithmetic fault, even inside a nested loop.
abbrev EnsureStores := List (Nat × HighExpr)

def ensureCode (xs : EnsureStores) : List YarvInstr :=
  xs.flatMap fun (i,e) => compileHighExpr e ++ [.setlocal i]

inductive EnsureEnd where
  | evalStore (inner outer : Nat) (e : HighExpr) (keep : Bool)
  | evalDrop (i : Nat) (e : HighExpr)
  | raiseLiteral (message : List Nat) (keep : Bool)
  | nilResult
  | discard
  | drop (e : HighExpr)
  | value (e : HighExpr)
  | assign (i : Nat) (e : HighExpr)

def EnsureEnd.depth : EnsureEnd → Nat
  | .evalStore _ _ _ keep => if keep then 1 else 0
  | .evalDrop .. => 0
  | .raiseLiteral _ keep => if keep then 1 else 0
  | .nilResult => 1
  | .discard | .drop _ => 0
  | .value _ | .assign .. => 1

def EnsureEnd.code : EnsureEnd → List YarvInstr
  | .evalStore i j e keep =>
    compileHighExpr e ++ [.dup,.setlocal i] ++ (if keep then [.dup] else []) ++ [.setlocal j]
  | .evalDrop i e => compileHighExpr e ++ [.dup,.setlocal i,.pop]
  | .raiseLiteral msg keep => [.raiseLiteral msg] ++ (if keep then [] else [.pop])
  | .nilResult => [.putobject .nilVal]
  | .discard => []
  | .drop e => compileHighExpr e ++ [.pop]
  | .value e => compileHighExpr e
  | .assign i e => compileHighExpr e ++ [.dup,.setlocal i]

inductive ArmStep where
  | store (i : Nat) (e : HighExpr)
  | evalDrop (i : Nat) (e : HighExpr)
  | evalStore (i j : Nat) (e : HighExpr)
  | drop (e : HighExpr)

def ArmStep.run (env : Nat → YarvVal) : ArmStep → Option (Nat → YarvVal)
  | .store i e | .evalDrop i e => (evalHighExpr env e).map (updateLocal env i)
  | .evalStore i j e => (evalHighExpr env e).map fun v => updateLocal (updateLocal env i v) j v
  | .drop e => (evalHighExpr env e).map fun _ => env

def armCode (xs : List ArmStep) : List YarvInstr :=
  xs.flatMap fun step => match step with
    | .store i e => compileHighExpr e ++ [.setlocal i]
    | .evalDrop i e => (EnsureEnd.evalDrop i e).code
    | .evalStore i j e => (EnsureEnd.evalStore i j e false).code
    | .drop e => (EnsureEnd.drop e).code

inductive LoopPlan where
  | catchZero (body : List ArmStep) (last : EnsureEnd) (recovery success : Option (List ArmStep × EnsureEnd))
      (cleanup : List ArmStep) (keep : Bool) (tail : LoopPlan)
  | protect (body : List ArmStep) (last : EnsureEnd) (cleanup : List ArmStep) (tail : LoopPlan)
  | saved (v : YarvVal)
  | rethrow
  | runtimeFault
  | done
  | result (e : HighExpr)
  | store (slot : Nat) (rhs : HighExpr) (tail : LoopPlan)
  | clean (step : ArmStep) (tail : LoopPlan)
  | branch (guard : ProcGuard) (yes no tail : LoopPlan)
  | loop (postTest untilMode : Bool) (guard : ProcGuard) (body tail : LoopPlan)
  | control (exitLoop : Bool) (value : Option HighExpr) (tail : LoopPlan)
  | restart (tail : LoopPlan)
  | resume (inv : Bool) (g : ProcGuard) (body tail : LoopPlan)

-- Only a resume frame represents an active loop. Pending loops in a
-- branch's continuation are skipped when unwinding break and next.
def LoopPlan.seek (exitLoop : Bool) : List LoopPlan → List LoopPlan
  | [] => []
  | .resume inv g body tail :: rest =>
    (if exitLoop then tail else .loop false inv g body tail) :: rest
  | _ :: rest => seek exitLoop rest

-- Drop pending statements, retaining the innermost active loop frame.
def LoopPlan.restartTasks : List LoopPlan → List LoopPlan
  | [] => []
  | .resume inv g body tail :: rest => body :: .resume inv g body tail :: rest
  | _ :: rest => restartTasks rest

theorem LoopPlan.restart_innermost (pending rest : List LoopPlan)
    (inv : Bool) (g : ProcGuard) (body tail : LoopPlan)
    (h : ∀ a b c d, LoopPlan.resume a b c d ∉ pending) :
    restartTasks (pending ++ .resume inv g body tail :: rest) =
      body :: .resume inv g body tail :: rest := by
  induction pending with
  | nil => rfl
  | cons p ps ih =>
    have next := ih (fun a b c d hin => h a b c d (List.mem_cons_of_mem _ hin))
    cases p with
    | resume a b c d => exact False.elim (h a b c d (by simp))
    | _ => exact next

def LoopPlan.controlValue (env : Nat → YarvVal) : Option HighExpr → Option YarvVal
  | none => some .nilVal
  | some e => evalHighExpr env e

def LoopPlan.stores (xs : EnsureStores) (tail : LoopPlan) : LoopPlan :=
  xs.foldr (fun (i,e) next => .store i e next) tail

def LoopPlan.cleanupPlan (xs : List ArmStep) (tail : LoopPlan) : LoopPlan :=
  xs.foldr LoopPlan.clean tail

-- Preserve the value computed before ensure, even when cleanup changes
-- the same slot. A failed right-hand side never commits the store.
def LoopPlan.afterProtected (last : EnsureEnd) (tail : LoopPlan) (env : Nat → YarvVal) :
    LoopPlan × (Nat → YarvVal) :=
  match last with
  | .evalStore i j e keep =>
    match evalHighExpr env e with
    | some v => (if keep then .saved v else tail,updateLocal (updateLocal env i v) j v)
    | none => (.rethrow,env)
  | .evalDrop i e =>
    match evalHighExpr env e with
    | some v => (tail,updateLocal env i v)
    | none => (.rethrow,env)
  | .raiseLiteral _ _ => (.runtimeFault,env)
  | .nilResult => (.saved .nilVal,env)
  | .discard => (tail,env)
  | .drop e => if (evalHighExpr env e).isSome then (tail,env) else (.rethrow,env)
  | .value e =>
    match evalHighExpr env e with
    | some v => (.saved v,env)
    | none => (.rethrow,env)
  | .assign i e =>
    match evalHighExpr env e with
    | some v => (.saved v,updateLocal env i v)
    | none => (.rethrow,env)

-- The rescue arm runs with its own catch disabled. A second fault still
-- unwinds through the enclosing ensure, exactly once.
def LoopPlan.afterCatch (result : LoopPlan) (recovery success : Option (List ArmStep × EnsureEnd))
    (cleanup : List ArmStep) (keep : Bool) (tail : LoopPlan) : LoopPlan :=
  match result,recovery,success with
  | .runtimeFault,_,_ => cleanupPlan cleanup .runtimeFault
  | .rethrow,some (xs,e),_ => .catchZero xs e none none cleanup keep tail
  | .rethrow,none,_ => cleanupPlan cleanup .rethrow
  | _,_,some (xs,e) => .catchZero xs e none none cleanup keep tail
  | _,_,none => cleanupPlan cleanup (if keep then result else tail)

theorem LoopPlan.eval_store_fault (env : Nat → YarvVal) (i j : Nat)
    (e : HighExpr) (tail : LoopPlan) (keep : Bool) (fault : evalHighExpr env e = none) :
    afterProtected (.evalStore i j e keep) tail env = (.rethrow,env) := by
  simp [afterProtected,fault]

theorem LoopPlan.eval_result_store (env : Nat → YarvVal) (dst : Nat)
    (e : HighExpr) (tail : LoopPlan) :
    afterProtected (.assign dst e) tail env =
      match afterProtected (.value e) tail env with
      | (.saved v,frame) => (.saved v,updateLocal frame dst v)
      | other => other := by
  cases h : evalHighExpr env e <;> simp [afterProtected,h]

theorem eval_binding_isolation (env : Nat → YarvVal) (i j : Nat) (a b : YarvVal)
    (distinct : i ≠ j) :
    let final := updateLocal (updateLocal env i a) j b
    final i = a ∧ final j = b := by
  simp [updateLocal,distinct]

theorem eval_private_write_preserves_caller (env : Nat → YarvVal) (v : YarvVal)
    (callerSize tmp src : Nat) (caller : src < callerSize) (privateSlot : callerSize ≤ tmp) :
    updateLocal env tmp v src = env src := by
  have distinct : src ≠ tmp := Nat.ne_of_lt (Nat.lt_of_lt_of_le caller privateSlot)
  simp [updateLocal,distinct]

theorem eval_read_after_write (env : Nat → YarvVal) (v : YarvVal)
    (dst src pc : Nat) (stack : List YarvVal) :
    evalYarvStep (.getlocal src) pc stack (updateLocal env dst v) =
      .inr (pc+1,(if src = dst then v else env src) :: stack,updateLocal env dst v) := by
  simp [evalYarvStep,updateLocal]

theorem eval_drop_vm_suffix (code : List YarvInstr) (pc fuel i : Nat)
    (env : Nat → YarvVal) (v : YarvVal) (stack : List YarvVal)
    (dup : code[pc]? = some .dup) (write : code[pc+1]? = some (.setlocal i))
    (drop : code[pc+2]? = some .pop) :
    runWithLocals code (fuel+3) pc (v :: stack) env =
      runWithLocals code fuel (pc+3) stack (updateLocal env i v) := by
  simp only [runWithLocals,dup,write,drop,evalYarvStep,Nat.add_assoc]

theorem LoopPlan.eval_drop_preserves_write (i : Nat) (e : HighExpr)
    (env : Nat → YarvVal) (v : YarvVal) (tail : LoopPlan)
    (ok : evalHighExpr env e = some v) :
    afterProtected (.evalDrop i e) tail env = (tail,updateLocal env i v) := by
  simp [afterProtected,ok]

theorem LoopPlan.literal_raise_bypasses_zero
    (msg : List Nat) (keep : Bool) (env : Nat → YarvVal) (tail : LoopPlan)
    (recovery success : Option (List ArmStep × EnsureEnd)) (cleanup : List ArmStep) :
    afterCatch (afterProtected (.raiseLiteral msg keep) tail env).1
      recovery success cleanup keep tail = cleanupPlan cleanup .runtimeFault ∧
    evalYarvStep (.raiseLiteral msg) 0 [] env = .inl (.raised "RuntimeError") := by
  exact ⟨rfl,rfl⟩

def LoopPlan.run : Nat → List LoopPlan → (Nat → YarvVal) → YarvOutcome × (Nat → YarvVal)
  | 0, _, env => (.outOfFuel,env)
  | _+1, [], env => (.returned .nilVal,env)
  | n+1, .done :: rest, env => run n rest env
  | _+1, .rethrow :: _, env => (.raised "ZeroDivisionError",env)
  | _+1, .runtimeFault :: _, env => (.raised "RuntimeError",env)
  | _+1, .saved v :: _, env => (.returned v,env)
  | n+1, .catchZero [] last recovery success cleanup keep tail :: rest, env =>
    let next := afterProtected last tail env
    run n (afterCatch next.1 recovery success cleanup keep tail :: rest) next.2
  | n+1, .catchZero (step :: body) last recovery success cleanup keep tail :: rest, env =>
    match step.run env with
    | none => run n (afterCatch .rethrow recovery success cleanup keep tail :: rest) env
    | some next => run n (.catchZero body last recovery success cleanup keep tail :: rest) next
  | n+1, .protect [] last cleanup tail :: rest, env =>
    let next := afterProtected last tail env
    run n (cleanupPlan cleanup next.1 :: rest) next.2
  | n+1, .protect (step :: body) last cleanup tail :: rest, env =>
    match step.run env with
    | none => run n [cleanupPlan cleanup .rethrow] env
    | some next => run n (.protect body last cleanup tail :: rest) next
  | n+1, .restart _ :: rest, env => run n (restartTasks rest) env
  | n+1, .control exitLoop value _ :: rest, env =>
    match controlValue env value with
    | none => (.raised "ZeroDivisionError",env)
    | some _ => run n (seek exitLoop rest) env
  | _+1, .result e :: _, env => (arithmeticResult (evalHighExpr env e),env)
  | n+1, .clean step tail :: rest, env =>
    match step.run env with
    | none => (.raised "ZeroDivisionError",env)
    | some next => run n (tail :: rest) next
  | n+1, .store i e tail :: rest, env =>
    match evalHighExpr env e with
    | none => (.raised "ZeroDivisionError",env)
    | some v => run n (tail :: rest) (updateLocal env i v)
  | n+1, .branch g yes no tail :: rest, env =>
    match g.eval env with
    | none => (.raised "ZeroDivisionError",env)
    | some b => run n ((if b then yes else no) :: tail :: rest) env
  | n+1, .loop true inv g body tail :: rest, env =>
    run n (body :: .resume inv g body tail :: rest) env
  | n+1, .resume inv g body tail :: rest, env
  | n+1, .loop false inv g body tail :: rest, env =>
    match g.eval env with
    | none => (.raised "ZeroDivisionError",env)
    | some b => if b == inv then run n (tail :: rest) env
      else run n (body :: .resume inv g body tail :: rest) env

-- A successful prefix advances to its suffix with exactly the accumulated
-- writes, including when different eval calls reuse the same private slots.
theorem LoopPlan.catch_prefix_success (xs body : List ArmStep)
    (env final : Nat → YarvVal) (last : EnsureEnd)
    (recovery success : Option (List ArmStep × EnsureEnd)) (cleanup : List ArmStep)
    (keep : Bool) (tail : LoopPlan) (rest : List LoopPlan) (fuel : Nat)
    (ok : xs.foldlM ArmStep.run env = some final) :
    run (xs.length + fuel) (.catchZero (xs ++ body) last recovery success cleanup keep tail :: rest) env =
      run fuel (.catchZero body last recovery success cleanup keep tail :: rest) final := by
  induction xs generalizing env with
  | nil =>
    simp at ok
    subst final
    simp
  | cons step xs ih =>
    cases h : step.run env with
    | none => simp [List.foldlM,h] at ok
    | some next =>
      simp [List.foldlM,h] at ok
      rw [List.length_cons, Nat.succ_add, List.cons_append, run, h]
      exact ih next ok

theorem LoopPlan.catch_prefix_fault (step : ArmStep) (env : Nat → YarvVal)
    (body : List ArmStep) (last : EnsureEnd)
    (recovery success : Option (List ArmStep × EnsureEnd)) (cleanup : List ArmStep)
    (keep : Bool) (tail : LoopPlan) (rest : List LoopPlan) (fuel : Nat)
    (fault : step.run env = none) :
    run (fuel+1) (.catchZero (step :: body) last recovery success cleanup keep tail :: rest) env =
      run fuel (afterCatch .rethrow recovery success cleanup keep tail :: rest) env := by
  rw [run,fault]

theorem LoopPlan.eval_prefix_fault (env : Nat → YarvVal) (e : HighExpr)
    (body : List ArmStep) (last : EnsureEnd) (cleanup : List ArmStep) (tail : LoopPlan)
    (rest : List LoopPlan) (fuel : Nat) (fault : evalHighExpr env e = none) :
    run (fuel+1) (.protect (.drop e :: body) last cleanup tail :: rest) env =
      run fuel [cleanupPlan cleanup .rethrow] env := by
  simp only [run,ArmStep.run,fault,Option.map_none]

-- Evaluate only completed stores, independently of the pending result.
def evalEnsureStores : EnsureStores → (Nat → YarvVal) → Option (Nat → YarvVal)
  | [], env => some env
  | (i,e) :: xs, env =>
    (evalHighExpr env e).bind fun v => evalEnsureStores xs (updateLocal env i v)

theorem LoopPlan.cleanup_success (xs : EnsureStores) (env final : Nat → YarvVal)
    (h : evalEnsureStores xs env = some final) (tail : LoopPlan) (rest : List LoopPlan) (fuel : Nat) :
    run (xs.length + fuel) (stores xs tail :: rest) env = run fuel (tail :: rest) final := by
  induction xs generalizing env with
  | nil =>
    simp [evalEnsureStores] at h
    subst final
    simp [stores]
  | cons pair xs ih =>
    obtain ⟨i,e⟩ := pair
    cases he : evalHighExpr env e with
    | none => simp [evalEnsureStores,he] at h
    | some v =>
      simp [evalEnsureStores,he] at h
      rw [List.length_cons,Nat.succ_add]
      exact (show run (xs.length + fuel + 1) (.store i e (stores xs tail) :: rest) env =
          run fuel (tail :: rest) final from by
        rw [run,he]
        exact ih _ h)

theorem LoopPlan.cleanup_steps_success (xs : List ArmStep) (env final : Nat → YarvVal)
    (ok : xs.foldlM ArmStep.run env = some final) (tail : LoopPlan) (rest : List LoopPlan) (fuel : Nat) :
    run (xs.length + fuel) (cleanupPlan xs tail :: rest) env = run fuel (tail :: rest) final := by
  induction xs generalizing env with
  | nil =>
    simp at ok
    subst final
    simp [cleanupPlan]
  | cons step xs ih =>
    cases h : step.run env with
    | none => simp [List.foldlM,h] at ok
    | some next =>
      simp [List.foldlM,h] at ok
      rw [List.length_cons,Nat.succ_add]
      change run _ (.clean step (cleanupPlan xs tail) :: rest) env = _
      rw [run,h]
      exact ih next ok

theorem LoopPlan.cleanup_step_fault (step : ArmStep) (env : Nat → YarvVal)
    (pending : LoopPlan) (xs : List ArmStep) (rest : List LoopPlan) (fuel : Nat)
    (fault : step.run env = none) :
    run (fuel+1) (cleanupPlan (step :: xs) pending :: rest) env = (.raised "ZeroDivisionError",env) := by
  change run _ (.clean step (cleanupPlan xs pending) :: rest) env = _
  rw [run,fault]

theorem store_steps_eval (xs : EnsureStores) (env : Nat → YarvVal) :
    (xs.map fun p => ArmStep.store p.1 p.2).foldlM ArmStep.run env = evalEnsureStores xs env := by
  induction xs generalizing env with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨i,e⟩ := pair
    cases h : evalHighExpr env e <;> simp [List.foldlM,ArmStep.run,evalEnsureStores,h,ih]

theorem LoopPlan.saved_assignment (xs : EnsureStores) (env final : Nat → YarvVal)
    (i : Nat) (e : HighExpr) (v : YarvVal) (h : evalHighExpr env e = some v)
    (clean : evalEnsureStores xs (updateLocal env i v) = some final) :
    run (xs.length + 1 + 1) [.protect [] (.assign i e) (xs.map fun p => .store p.1 p.2) .done] env = (.returned v,final) := by
  rw [run]
  simp only [afterProtected,h]
  have ok := (store_steps_eval xs (updateLocal env i v)).trans clean
  simpa only [List.length_map,run] using cleanup_steps_success _ _ _ ok (.saved v) [] 1

theorem LoopPlan.postTest_entry (n : Nat) (env : Nat → YarvVal) (inv : Bool)
    (g : ProcGuard) (body tail : LoopPlan) (rest : List LoopPlan) :
    run (n+1) (.loop true inv g body tail :: rest) env =
      run n (body :: .resume inv g body tail :: rest) env := by rfl

theorem LoopPlan.raised_more (fuel : Nat) (tasks : List LoopPlan)
    (env final : Nat → YarvVal) (error : String)
    (h : run fuel tasks env = (.raised error,final)) (extra : Nat) :
    run (fuel + extra) tasks env = (.raised error,final) := by
  induction fuel generalizing tasks env with
  | zero => simp [run] at h
  | succ fuel ih =>
    rw [Nat.succ_add]
    cases tasks with
    | nil => simp [run] at h
    | cons t rest =>
      cases t with
      | done | restart => exact ih _ _ h
      | rethrow | runtimeFault | saved => simpa only [run] using h
      | catchZero body last recovery success cleanup keep tail =>
        cases body with
        | nil => exact ih _ _ h
        | cons step restBody =>
          cases hv : step.run env <;> simp only [run,hv] at h ⊢ <;> exact ih _ _ h
      | protect body last cleanup tail =>
        cases body with
        | nil => exact ih _ _ h
        | cons step restBody =>
          cases hv : step.run env <;> simp only [run,hv] at h ⊢ <;> exact ih _ _ h
      | control exitLoop value tail =>
        cases hv : controlValue env value <;> simp only [run,hv] at h ⊢
        · exact h
        · exact ih _ _ h
      | result => simpa only [run] using h
      | clean step tail =>
        cases hv : step.run env <;> simp only [run,hv] at h ⊢
        · exact h
        · exact ih _ _ h
      | store i e tail =>
        cases hv : evalHighExpr env e <;> simp only [run,hv] at h ⊢
        · exact h
        · exact ih _ _ h
      | branch g yes no tail =>
        cases hg : g.eval env <;> simp only [run,hg] at h ⊢
        · exact h
        · exact ih _ _ h
      | loop post inv g body tail =>
        cases post with
        | true => exact ih _ _ h
        | false =>
          cases hg : g.eval env with
          | none => simpa only [run,hg] using h
          | some b =>
            cases b <;> cases inv <;> simp [run,hg] at h ⊢ <;> exact ih _ _ h
      | resume inv g body tail =>
        cases hg : g.eval env with
        | none => simpa only [run,hg] using h
        | some b =>
          cases b <;> cases inv <;> simp [run,hg] at h ⊢ <;> exact ih _ _ h

def LoopPlan.controlCode : Option HighExpr → List YarvInstr
  | none => [.putobject .nilVal]
  | some e => compileHighExpr e

def successCode (success : Option (List ArmStep × EnsureEnd)) (keep : Bool) : List YarvInstr :=
  match success with
  | none => []
  | some (xs,e) => (if keep then [.pop] else []) ++ armCode xs ++ e.code

def catchCode (body : List ArmStep) (last : EnsureEnd)
    (success : Option (List ArmStep × EnsureEnd)) (cleanup : List ArmStep)
    (keep : Bool) : List YarvInstr :=
  armCode body ++ last.code ++ successCode success keep ++ (if keep then [] else [.pop]) ++ armCode cleanup

def LoopPlan.width : LoopPlan → Bool → Nat
  | .catchZero body last _ success cleanup keep tail, d =>
    (catchCode body last success cleanup keep).length + tail.width d
  | .protect body last cleanup tail, d =>
    (armCode body ++ last.code ++ armCode cleanup).length + tail.width d
  | .saved _, _ => 0
  | .rethrow, _ | .runtimeFault, _ => 0
  | .done, _ | .resume .., _ => 0
  | .result e, _ => (compileHighExpr e).length
  | .restart tail, d => 1 + tail.width d
  | .clean step tail, d => (armCode [step]).length + tail.width d
  | .store _ e tail, d => (compileHighExpr e).length + 1 + tail.width d
  | .control exitLoop value tail, d =>
    (controlCode value).length + (if exitLoop then 1 else 2) + tail.width d
  | .branch g yes no tail, d => g.width + yes.width true + 1 + no.width true + tail.width d
  | .loop _ _ g body tail, d =>
    let dropResult := match tail with | .done => d | _ => true
    4 + body.width true + g.width + (if dropResult then 2 else 1) + tail.width d

def LoopPlan.lowerAt : LoopPlan → Nat → Bool → Nat → Nat → Nat → List YarvInstr
  | .catchZero body last _ success cleanup keep tail, pc, d, testPC, exitPC, bodyPC =>
    let code := catchCode body last success cleanup keep
    code ++ tail.lowerAt (pc + code.length) d testPC exitPC bodyPC
  | .protect body last cleanup tail, pc, d, testPC, exitPC, bodyPC =>
    let code := armCode body ++ last.code ++ armCode cleanup
    code ++ tail.lowerAt (pc + code.length) d testPC exitPC bodyPC
  | .saved _, _, _, _, _, _ => []
  | .rethrow, _, _, _, _, _ | .runtimeFault, _, _, _, _, _ => []
  | .done, _, _, _, _, _ | .resume .., _, _, _, _, _ => []
  | .result e, _, _, _, _, _ => compileHighExpr e
  | .restart tail, pc, discard, testPC, exitPC, bodyPC =>
    .jump bodyPC :: tail.lowerAt (pc + 1) discard testPC exitPC bodyPC
  | .control exitLoop value tail, pc, discard, testPC, exitPC, bodyPC =>
    let ops := controlCode value ++ (if exitLoop then [.jump exitPC] else [.pop,.jump testPC])
    ops ++ tail.lowerAt (pc + ops.length) discard testPC exitPC bodyPC
  | .clean step tail, pc, discard, testPC, exitPC, bodyPC =>
    let code := armCode [step]
    code ++ tail.lowerAt (pc + code.length) discard testPC exitPC bodyPC
  | .store i e tail, pc, discard, testPC, exitPC, bodyPC =>
    let code := compileHighExpr e
    code ++ [.setlocal i] ++ tail.lowerAt (pc + code.length + 1) discard testPC exitPC bodyPC
  | .branch g yes no tail, pc, discard, testPC, exitPC, bodyPC =>
    let left := pc + g.width
    let first := yes.lowerAt left true testPC exitPC bodyPC
    let right := left + first.length + 1
    let second := no.lowerAt right true testPC exitPC bodyPC
    let joinPC := right + second.length
    g.lower pc left right ++ first ++ [.jump joinPC] ++ second ++ tail.lowerAt joinPC discard testPC exitPC bodyPC
  | .loop post inv g body tail, pc, discard, testPC, exitPC, bodyPC =>
    let start := pc + 4
    let test := start + body.width true
    let stop := test + g.width
    let inside := body.lowerAt start true test (stop + 1) start
    let branch := if inv then g.lower test stop start else g.lower test start stop
    let dropResult := match tail with | .done => discard | _ => true
    [.jump (if post then start else test), .putobject .nilVal, .pop, .jump test] ++ inside ++ branch ++
      [.putobject .nilVal] ++ (if dropResult then [.pop] else []) ++
      tail.lowerAt (stop + (if dropResult then 2 else 1)) discard testPC exitPC bodyPC

theorem LoopPlan.lowerAt_length (p : LoopPlan) (pc : Nat) (discard : Bool)
    (testPC exitPC bodyPC : Nat) : (p.lowerAt pc discard testPC exitPC bodyPC).length = p.width discard := by
  induction p generalizing pc discard testPC exitPC bodyPC with
  | done | result | resume | rethrow | runtimeFault | saved => rfl
  | catchZero body last recovery success cleanup keep tail ih => simp only [lowerAt,width,List.length_append,ih]
  | protect body last cleanup tail ih => simp only [lowerAt,width,List.length_append,ih]
  | restart tail ih => simp [lowerAt,width,ih] <;> omega
  | clean step tail ih => simp only [lowerAt,width,List.length_append,ih]
  | store i e tail ih => simp [lowerAt,width,ih] <;> omega
  | control exitLoop value tail ih =>
    cases exitLoop <;> simp [lowerAt,width,ih] <;> omega
  | branch g yes no tail iy ino it =>
    simp [lowerAt,width,iy,ino,it,ProcGuard.lower_length] <;> omega
  | loop post inv g body tail ib it =>
    simp only [lowerAt,width,List.length_append,List.length_cons,List.length_nil,ib,it]
    split <;> split <;> cases discard <;> simp [ProcGuard.lower_length] <;> omega

-- The first VM instruction changes only the PC. A pre-test jumps past
-- the actual body code, while a post-test enters it immediately.
theorem LoopPlan.entry_step (post inv : Bool) (g : ProcGuard) (body tail : LoopPlan)
    (pc testPC exitPC bodyPC : Nat) (discard : Bool) (stack : List YarvVal)
    (env : Nat → YarvVal) :
    let start := pc + 4
    let test := start + body.width true
    let inside := body.lowerAt start true test (test + g.width + 1) start
    let code := (LoopPlan.loop post inv g body tail).lowerAt pc discard testPC exitPC bodyPC
    code.head?.map (fun op => evalYarvStep op pc stack env) =
      some (.inr ((if post then start else start + inside.length),stack,env)) := by
  dsimp only
  rw [lowerAt_length]
  rfl

def LoopPlan.lower (plan : LoopPlan) (pc : Nat) (discard : Bool) :=
  plan.lowerAt pc discard 0 0 0

end Rails.CrubyYarvSemantics
