import ML50.Functional
open ML50.Functional
open Term

#print axioms loop_exhausts
#print axioms eager_demands
#print axioms lazy_ignores
#print axioms lexical_eager
#print axioms lexical_lazy
#print axioms insert_membership
#print axioms answers_membership
#print axioms order_observable
#print axioms same_answers
#print axioms repeated_solution
#print axioms reject_open

#check loop_exhausts
#check eager_demands
#check lazy_ignores
#check lexical_eager
#check lexical_lazy
#check insert_membership
#check answers_membership
#check order_observable
#check same_answers
#check repeated_solution
#check reject_open

def probe (label : String) (e : Term) : IO Unit := do
  for m in [Target.strict, .name, .need] do
    let tag := match m with
      | .strict => "strict"
      | .name => "name"
      | .need => "need"
    let s := if m = .strict then Strategy.eager else .byName
    let result ← match observe (eval s 64 [] e) with
      | .ok n => pure (toString n)
      | .error .forced => pure "forced"
      | .error .exhausted =>
        if m = .strict && label = "unused_loop" then pure "loop"
        else throw (IO.userError "unexpected fuel exhaustion")
      | _ => throw (IO.userError "invalid fixture")
    let some js := emit m 0 e | throw (IO.userError "open term")
    IO.println (String.intercalate "\t" [label, tag, result, js])

def main : IO Unit := do
  for x in [:5] do
    for y in [:5] do
      probe s!"capture_{x}_{y}" (capture x y)
  probe "unused_loop" (ignoreArg .loop)
  probe "unused_fail" (ignoreArg .fail)
  probe "forced" (app (lam (var 0)) .fail)
  probe "higher_ignore" (app (app applyFn (lam (lit 42))) (.tick .fail))
  probe "higher_twice" (app (app applyFn (lam (add (var 0) (var 0)))) (.tick (lit 21)))
  probe "higher_unused" (app (app applyFn (lam (lit 42))) (.tick (lit 3)))
  let facts : List Fact := [0,1,2].flatMap fun x => [0,1,2].map fun y => (x,y)
  for a in facts do
    for b in facts do
      for c in facts do
        for x in [:3] do
          let ps := [a,b,c]
          let trace := paths ps x
          IO.println ("[" ++ toString (ps.map fun (u,v) => [u,v]) ++ "," ++ toString x ++ ","
            ++ toString trace ++ "," ++ toString (answers trace) ++ "]")
