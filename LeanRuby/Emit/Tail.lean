import LeanRuby.Emit.Expr

/-! # Tail-call lowering

How a method's tail calls are compiled, chosen per method by `classifyTailModes`:

* `plain`: ordinary Ruby recursion.
* `selfLoop`: every self call is in tail position and no other method is involved, so the body
  becomes `while true ... next`.
* `trampoline`: the method is part of a cycle of tail calls (mutual recursion, or a join-point
  helper such as `_local_N` that tail-calls its parent). Tail calls inside the cycle return a
  `LeanRuntime::TailCall` and `LeanRuntime.run_tail_calls` bounces them, so the Ruby stack stays
  flat for any depth. Calls that are not tail calls stay ordinary calls to `_impl_*`, which run
  their own trampoline.

Recursion that is not a tail call (`x + f xs`) still uses the Ruby stack; the exported wrapper
turns the resulting `SystemStackError` into `LeanRuntime::StackDepthError`. -/

namespace LeanRuby.Emit

open LeanRuby.CoreToRuby

mutual
def hasAnySelfCall (fn : String) (e : RExpr) : Bool :=
  match e with
  | .litInt _ | .litBool _ | .litStr _ | .litNil | .raiseUnreach | .var _ => false
  | .prim _ args | .dataNew _ _ args => hasAnySelfCallList fn args
  | .dataField _ recv => hasAnySelfCall fn recv
  | .localAssign _ rhs body => hasAnySelfCall fn rhs || hasAnySelfCall fn body
  | .caseIn discr arms def? =>
    hasAnySelfCall fn discr ||
    hasAnySelfCallArms fn arms ||
    match def? with
    | some d => hasAnySelfCall fn d
    | none => false
  | .send f args => f == fn || hasAnySelfCallList fn args
termination_by sizeOf e

def hasAnySelfCallList (fn : String) (args : List RExpr) : Bool :=
  match args with
  | [] => false
  | a :: rest => hasAnySelfCall fn a || hasAnySelfCallList fn rest
termination_by sizeOf args

def hasAnySelfCallArms (fn : String) (arms : List (CaseArm RExpr)) : Bool :=
  match arms with
  | [] => false
  | { body, .. } :: rest => hasAnySelfCall fn body || hasAnySelfCallArms fn rest
termination_by sizeOf arms
end

mutual
/-- All self calls of `fn` are tail calls. A tail call to any other method is an ordinary call from
inside the loop, so it needs no check here; cycles through other methods are the `trampoline` case
and are excluded before this is consulted. -/
def isTailOnlySelfRec (fn : String) (e : RExpr) : Bool :=
  match e with
  | .litInt _ | .litBool _ | .litStr _ | .litNil | .raiseUnreach | .var _ => true
  | .prim _ args | .dataNew _ _ args => !hasAnySelfCallList fn args
  | .dataField _ recv => !hasAnySelfCall fn recv
  | .localAssign x rhs body =>
    if isVarNamed x body then isTailOnlySelfRec fn rhs
    else !hasAnySelfCall fn rhs && isTailOnlySelfRec fn body
  | .caseIn discr arms def? =>
    !hasAnySelfCall fn discr &&
    isTailOnlySelfRecArms fn arms &&
    match def? with
    | some d => isTailOnlySelfRec fn d
    | none => true
  | .send _ args => !hasAnySelfCallList fn args
termination_by sizeOf e

def isTailOnlySelfRecArms (fn : String) (arms : List (CaseArm RExpr)) : Bool :=
  match arms with
  | [] => true
  | { body, .. } :: rest => isTailOnlySelfRec fn body && isTailOnlySelfRecArms fn rest
termination_by sizeOf arms
end

mutual
/-- Methods called in tail position (the value of the call becomes the caller's result). -/
def tailCallTargets (e : RExpr) : List String :=
  match e with
  | .send f _ => [f]
  | .localAssign x rhs body => if isVarNamed x body then tailCallTargets rhs else tailCallTargets body
  | .caseIn _ arms def? =>
    tailCallTargetsArms arms ++
    match def? with
    | some d => tailCallTargets d
    | none => []
  | _ => []
termination_by sizeOf e

def tailCallTargetsArms (arms : List (CaseArm RExpr)) : List String :=
  match arms with
  | [] => []
  | { body, .. } :: rest => tailCallTargets body ++ tailCallTargetsArms rest
termination_by sizeOf arms
end

mutual
def countVar (v : String) (e : RExpr) : Nat :=
  match e with
  | .litInt _ | .litBool _ | .litStr _ | .litNil | .raiseUnreach => 0
  | .var x => if x == v then 1 else 0
  | .prim _ args | .dataNew _ _ args | .send _ args => countVarList v args
  | .dataField _ recv => countVar v recv
  | .localAssign x rhs body => countVar v rhs + (if x == v then 0 else countVar v body)
  | .caseIn discr arms def? =>
    countVar v discr +
    countVarArms v arms +
    match def? with
    | some d => countVar v d
    | none => 0
termination_by sizeOf e

def countVarList (v : String) (args : List RExpr) : Nat :=
  match args with
  | [] => 0
  | a :: rest => countVar v a + countVarList v rest
termination_by sizeOf args

def countVarArms (v : String) (arms : List (CaseArm RExpr)) : Nat :=
  match arms with
  | [] => 0
  | { binders, body, .. } :: rest =>
    (if binders.contains v then 0 else countVar v body) + countVarArms v rest
termination_by sizeOf arms
end

/-! #### Loop-owned accumulators

`List.map`/`filter`/`range` are compiled by Lean to a tail loop that conses onto an accumulator
parameter. `[x, *acc]` copies the whole accumulator, making 100k-element lists quadratic. When the
syntactic checks below prove that the accumulator is never aliased, the loop copies it once on
entry and then conses with the amortised O(1) `unshift`. Anything the checks cannot prove (the
accumulator escaping into a data value, being matched on, or being replaced by an unrelated
array) keeps the copying `[x, *acc]`. -/

mutual
/-- Every occurrence of `acc` is the operand of `arrayReverse`, which copies and so cannot alias. -/
def onlyReversed (acc : String) (e : RExpr) : Bool :=
  match e with
  | .var x => x != acc
  | .prim .arrayReverse [.var _] => true
  | .prim _ args | .dataNew _ _ args | .send _ args => onlyReversedList acc args
  | .dataField _ recv => onlyReversed acc recv
  | .localAssign x rhs body => x != acc && onlyReversed acc rhs && onlyReversed acc body
  | .caseIn discr arms def? =>
    onlyReversed acc discr &&
    onlyReversedArms acc arms &&
    match def? with
    | some d => onlyReversed acc d
    | none => true
  | _ => true
termination_by sizeOf e

def onlyReversedList (acc : String) (args : List RExpr) : Bool :=
  match args with
  | [] => true
  | a :: rest => onlyReversed acc a && onlyReversedList acc rest
termination_by sizeOf args

def onlyReversedArms (acc : String) (arms : List (CaseArm RExpr)) : Bool :=
  match arms with
  | [] => true
  | { binders, body, .. } :: rest =>
    !binders.contains acc && onlyReversed acc body && onlyReversedArms acc rest
termination_by sizeOf arms
end

mutual
/-- Every self tail call in `e` passes `consed` at `accIdx`. -/
def selfCallsPassOnly (selfFn consed : String) (accIdx arity : Nat) (e : RExpr) : Bool :=
  match e with
  | .send f args =>
    f != selfFn ||
      (args.length == arity &&
        match args[accIdx]? with
        | some arg => isVarNamed consed arg
        | none => false)
  | .localAssign x rhs body =>
    if isVarNamed x body then selfCallsPassOnly selfFn consed accIdx arity rhs
    else selfCallsPassOnly selfFn consed accIdx arity body
  | .caseIn _ arms def? =>
    selfCallsPassOnlyArms selfFn consed accIdx arity arms &&
    match def? with
    | some d => selfCallsPassOnly selfFn consed accIdx arity d
    | none => true
  | _ => true
termination_by sizeOf e

def selfCallsPassOnlyArms (selfFn consed : String) (accIdx arity : Nat)
    (arms : List (CaseArm RExpr)) : Bool :=
  match arms with
  | [] => true
  | { body, .. } :: rest =>
    selfCallsPassOnly selfFn consed accIdx arity body &&
    selfCallsPassOnlyArms selfFn consed accIdx arity rest
termination_by sizeOf arms
end

mutual
/-- `e` is a loop body whose accumulator parameter `acc` (argument `accIdx` of the self tail
calls) is only ever read through `reverse`, returned, handed unchanged to the next iteration, or
consed once and then handed on as the sole reference. -/
def accumulatorOwned (selfFn acc : String) (accIdx arity : Nat) (e : RExpr) : Bool :=
  match e with
  | .send f args =>
    if f == selfFn then
      args.length == arity &&
      (args.zipIdx.all fun (a, i) => if i == accIdx then isVarNamed acc a else onlyReversed acc a)
    else onlyReversedList acc args
  | .var _ => true
  | .localAssign x rhs body =>
    if x == acc then false
    else if isVarNamed x body then accumulatorOwned selfFn acc accIdx arity rhs
    else
      match rhs with
      | .prim .arrayCons [head, .var tailVar] =>
        if tailVar == acc then
          countVar acc head == 0 && countVar acc body == 0 && countVar x body <= 1 &&
          selfCallsPassOnly selfFn x accIdx arity body
        else onlyReversed acc rhs && accumulatorOwned selfFn acc accIdx arity body
      | _ => onlyReversed acc rhs && accumulatorOwned selfFn acc accIdx arity body
  | .caseIn discr arms def? =>
    onlyReversed acc discr &&
    accumulatorOwnedArms selfFn acc accIdx arity arms &&
    match def? with
    | some d => accumulatorOwned selfFn acc accIdx arity d
    | none => true
  | e => onlyReversed acc e
termination_by sizeOf e

def accumulatorOwnedArms (selfFn acc : String) (accIdx arity : Nat)
    (arms : List (CaseArm RExpr)) : Bool :=
  match arms with
  | [] => true
  | { binders, body, .. } :: rest =>
    !binders.contains acc && accumulatorOwned selfFn acc accIdx arity body &&
    accumulatorOwnedArms selfFn acc accIdx arity rest
termination_by sizeOf arms
end

mutual
def consesOnto (acc : String) (e : RExpr) : Bool :=
  match e with
  | .prim .arrayCons [_, .var tailVar] => tailVar == acc
  | .prim _ args | .dataNew _ _ args | .send _ args => consesOntoList acc args
  | .dataField _ recv => consesOnto acc recv
  | .localAssign _ rhs body => consesOnto acc rhs || consesOnto acc body
  | .caseIn discr arms def? =>
    consesOnto acc discr ||
    consesOntoArms acc arms ||
    match def? with
    | some d => consesOnto acc d
    | none => false
  | _ => false
termination_by sizeOf e

def consesOntoList (acc : String) (args : List RExpr) : Bool :=
  match args with
  | [] => false
  | a :: rest => consesOnto acc a || consesOntoList acc rest
termination_by sizeOf args

def consesOntoArms (acc : String) (arms : List (CaseArm RExpr)) : Bool :=
  match arms with
  | [] => false
  | { body, .. } :: rest => consesOnto acc body || consesOntoArms acc rest
termination_by sizeOf arms
end

/-- Core names of the accumulator parameters of a `selfLoop` method that may be consed in place. -/
def ownedAccumulatorParams (m : RMethod) : List String :=
  (m.params.zipIdx.filter fun (param, idx) =>
    consesOnto param.name m.body && accumulatorOwned m.name param.name idx m.params.length m.body).map fun p => p.1.name

inductive TailMode where
  | plain
  | selfLoop
  | trampoline (cycleMembers : Std.HashSet String)

/-- Methods reachable from `start` through tail calls only (`start` itself only when it lies on a
tail-call cycle). Breadth-first; `fuel` bounds the number of dequeued methods. -/
private def tailReachable (edges : Std.HashMap String (List String)) (start : String) (fuel : Nat) :
    Std.HashSet String :=
  let rec go : Nat -> List String -> Std.HashSet String -> Std.HashSet String
    | 0, _, seen => seen
    | _, [], seen => seen
    | n + 1, current :: rest, seen =>
      let (fresh, seen') := (edges.getD current []).foldl (init := ([], seen)) fun (fresh, seen) next =>
        if seen.contains next then (fresh, seen) else (next :: fresh, seen.insert next)
      go n (rest ++ fresh.reverse) seen'
  let firstHops := (Std.HashSet.ofList (edges.getD start [])).toList
  go fuel firstHops (Std.HashSet.ofList firstHops)

-- Why a method's cycle is computed over tail edges only: a cycle that contains a non-tail call
-- needs the stack regardless, and bouncing only the tail edges keeps the other calls ordinary.
def classifyTailModes (methods : List RMethod) : Std.HashMap String TailMode :=
  let edges : Std.HashMap String (List String) :=
    methods.foldl (fun acc m => acc.insert m.name (tailCallTargets m.body)) {}
  let fuel := 2 * methods.length + 2
  let reach : Std.HashMap String (Std.HashSet String) :=
    methods.foldl (fun acc m => acc.insert m.name (tailReachable edges m.name fuel)) {}
  methods.foldl (init := {}) fun modes m =>
    let reachable := reach.getD m.name {}
    let mode :=
      if !reachable.contains m.name then TailMode.plain
      else
        let cycle := reachable.fold (init := ({m.name} : Std.HashSet String)) fun acc other =>
          if (reach.getD other {}).contains m.name then acc.insert other else acc
        if cycle.size == 1 && !m.params.isEmpty && isTailOnlySelfRec m.name m.body then
          TailMode.selfLoop
        else TailMode.trampoline cycle
    modes.insert m.name mode

/-- How a tail call to `fn` is printed; `none` leaves it as an ordinary `return`. -/
structure TailStrategy where
  rewriteCall : PrintCtx -> String -> List RExpr -> Option String

def selfLoopStrategy (selfFn : String) (paramNames : List String) : TailStrategy :=
  { rewriteCall := fun ctx fn args =>
      if fn == selfFn && args.length == paramNames.length then
        let argStrs := args.map (fun a => wrapBlockArg a (printExpr ctx a false))
        some s!"{String.intercalate ", " paramNames} = {String.intercalate ", " argStrs}\nnext"
      else none }

def trampolineStrategy (cycleMembers : Std.HashSet String) : TailStrategy :=
  { rewriteCall := fun ctx fn args =>
      if cycleMembers.contains fn then
        let argStrs := args.map (fun a => wrapBlockArg a (printExpr ctx a false))
        let step := s!"_step_{ctx.methodNames.getD fn (methodRubyName fn)}"
        some s!"return LeanRuntime::TailCall.new(:{step}, [{String.intercalate ", " argStrs}])"
      else none }

mutual
def printExprTail (ctx : PrintCtx) (strategy : TailStrategy) (e : RExpr) : String :=
  let emitRet (expr : RExpr) : String :=
    match expr with
    | .raiseUnreach => "raise RuntimeError, \"unreachable Lean branch\""
    | _ =>
      let s := printExpr ctx expr false
      if isBlockExpr expr then s!"return begin\n{indentLines 1 s}\nend"
      else s!"return {s}"
  match e with
  | .send fn args => (strategy.rewriteCall ctx fn args).getD (emitRet e)
  | .localAssign name rhs body =>
    if isVarNamed name body then
      printExprTail ctx strategy rhs
    else
      let rhsStr := printExpr ctx rhs false
      let (rbName, ctx') := bindLocal ctx name
      let assignLine :=
        if isBlockExpr rhs then
          s!"{rbName} = begin\n{indentLines 1 rhsStr}\nend"
        else
          s!"{rbName} = {rhsStr}"
      s!"{assignLine}\n{printExprTail ctx' strategy body}"
  | .caseIn discr arms default? =>
    let dStr :=
      let raw := printExpr ctx discr false
      if isBlockExpr discr then s!"begin\n{indentLines 1 raw}\nend" else raw
    match default? with
    | none =>
      match printBoolTailBodies ctx strategy arms with
      | some (tBody, fBody) =>
        let tStr := indentLines 1 tBody
        let fStr := indentLines 1 fBody
        s!"if {dStr}\n{tStr}\nelse\n{fStr}\nend"
      | none =>
        if arms.isEmpty then
          "raise RuntimeError, \"empty Ruby case..in\""
        else
          let armBlocks := printTailArmBlocks ctx strategy arms
          s!"case {dStr}\n{String.intercalate "\n" armBlocks}\nend"
    | some d =>
      if arms.isEmpty then
        printExprTail ctx strategy d
      else
        let armBlocks := printTailArmBlocks ctx strategy arms
        let defBlock := [s!"else\n{indentLines 1 (printExprTail ctx strategy d)}"]
        s!"case {dStr}\n{String.intercalate "\n" (armBlocks ++ defBlock)}\nend"
  | _ => emitRet e
termination_by sizeOf e

def printTailArmBlocks (ctx : PrintCtx) (strategy : TailStrategy) (arms : List (CaseArm RExpr)) :
    List String :=
  match arms with
  | [] => []
  | { ctorName, binders, body } :: rest =>
    let (pattern, ctxArm) := printPattern ctx ctorName binders body
    let bStr := indentLines 1 (printExprTail ctxArm strategy body)
    s!"in {pattern}\n{bStr}" :: printTailArmBlocks ctx strategy rest
termination_by sizeOf arms

def printBoolTailBodies (ctx : PrintCtx) (strategy : TailStrategy) (arms : List (CaseArm RExpr)) :
    Option (Prod String String) :=
  match arms with
  | [{ ctorName := c1, body := b1, .. }, { ctorName := c2, body := b2, .. }] =>
    if c1 == "Bool.true" && c2 == "Bool.false" then
      some (printExprTail ctx strategy b1, printExprTail ctx strategy b2)
    else if c1 == "Bool.false" && c2 == "Bool.true" then
      some (printExprTail ctx strategy b2, printExprTail ctx strategy b1)
    else none
  | _ => none
termination_by sizeOf arms
end

end LeanRuby.Emit
