namespace ArgumentPreservation.Conditional

deriving instance DecidableEq for FrameOp

structure BlockEntry where
  span : List Nat
  body : Option (Nat × List FrameOp)

-- Keep unprojected entries in the uniqueness check as well.
def selectBlock (blocks : List BlockEntry) (span : List Nat) : Option (Nat × List FrameOp) :=
  match blocks.filter (fun entry => entry.span == span) with
  | [entry] => entry.body
  | _ => none

def siteCode (selected : Option (Nat × List FrameOp)) (matcher outer : List Nat)
    (arity fuel : Nat) : Option Code :=
  selected.bind fun pair =>
    frameCode (extractOperands pair.2 matcher outer arity) pair.1 fuel

theorem liftSite (selected : Option (Nat × List FrameOp)) (locals : Nat) (ops : List FrameOp)
    (matcher outer : List Nat) (fuel : Nat) (env : Env) (stack : Stack) (args : List Term)
    (agree : selected = some (locals,ops))
    (preserve : (frameCode (extractOperands ops matcher outer args.length) locals fuel).bind
      (fun code => execute env code stack) = evalList env args stack) :
    (siteCode selected matcher outer args.length fuel).bind
      (fun code => execute env code stack) = evalList env args stack := by
  rw [agree]
  exact preserve

end ArgumentPreservation.Conditional
