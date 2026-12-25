import ML50.Relational
open ML50.ExtendedIR
open ML50.ExtendedIR.Relational

#print axioms where_and
#print axioms unknown_not_selected
#print axioms pushdown
#print axioms sorted
#print axioms order_preserves_bag
#print axioms empty_aggregate
#print axioms aggregate_perm
#print axioms query_preservation

#check where_and
#check unknown_not_selected
#check pushdown
#check sorted
#check order_preserves_bag
#check empty_aggregate
#check aggregate_perm
#check query_preservation

def cell : Cell → String
  | none => "null"
  | some x => toString x

def array (values : List String) : String :=
  "[" ++ String.intercalate "," values ++ "]"

def truth : SqlBool → String
  | .sqlTrue => "1"
  | .sqlFalse => "0"
  | .sqlNull => "null"

def result (rows : List Joined) : String :=
  let totals := aggregate rows
  let data := (ordered rows).map fun (i, t) =>
    array [toString i.id, toString t.id, cell i.amount]
  array [array data, array [toString totals.countAll, toString totals.countAmount, cell totals.total]]

def main : IO Unit := do
  let truthValues : List SqlBool := [.sqlTrue, .sqlFalse, .sqlNull]
  for x in truthValues do
    for y in truthValues do
      IO.println (array [truth x, truth y, truth (sqlAnd x y), truth (negated x)])
  let keys : List Cell := [none, some (-1), some 0]
  let amounts := keys ++ [some 1]
  for k in keys do
    for a in amounts do
      for l in keys do
        for b in amounts do
          for m in keys do
            for n in keys do
              let items : List Item := [⟨1,k,a⟩, ⟨2,l,b⟩]
              let tags : List Tag := [⟨1,m⟩, ⟨2,n⟩]
              let allRows := nested (fun _ => .sqlTrue) items tags
              let filtered := nested (fun i => negated (equal i.amount (some 0))) items tags
              IO.println (array [array ([k,a,l,b,m,n].map cell), result allRows, result filtered])
