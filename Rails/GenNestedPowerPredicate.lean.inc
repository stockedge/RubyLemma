
namespace NestedAssign

def powerMatch (locals : List (Option Value)) (prefixOps : List Op)
    (updates : List (Prod Nat (List PowerOp)))
    (tests : List (Prod (List PowerOp) (Prod (List PowerOp) TestOp))) : Option Bool := do
  let (initial, _) <- run (prefixOps ++ [.pack 0, .leave]) locals []
  let state <- powerUpdates updates initial
  let [(lhs, rhs, comparison)] := tests | none
  let left <- powerRun state lhs []
  let right <- powerRun state rhs []
  testRun state [comparison] [right, left]

end NestedAssign
