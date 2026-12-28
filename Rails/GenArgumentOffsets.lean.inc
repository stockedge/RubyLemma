namespace ArgumentPreservation.Conditional

-- Widths exclude LF, retain CR, and include the empty line after a final LF.
def bytePosition : List Nat → Nat → Nat → Option (Nat × Nat)
  | [], _, _ => none
  | width :: rest, line, offset =>
    if offset ≤ width then some (line,offset)
    else bytePosition rest (line+1) (offset - (width+1))

def byteSpan (widths : List Nat) (start stop : Nat) : Option (List Nat) := do
  guard (start < stop)
  let (a,b) ← bytePosition widths 1 start
  let (c,d) ← bytePosition widths 1 stop
  return [a,b,c,d]

theorem liftOffsets (computed : Option (List Nat)) (span : List Nat)
    (blocks : List BlockEntry) (matcher outer : List Nat) (fuel : Nat)
    (env : Env) (stack : Stack) (args : List Term) (agree : computed = some span)
    (preserve : (siteCode (selectBlock blocks span) matcher outer args.length fuel).bind
      (fun code => execute env code stack) = evalList env args stack) :
    (siteCode (computed.bind (selectBlock blocks)) matcher outer args.length fuel).bind
      (fun code => execute env code stack) = evalList env args stack := by
  rw [agree]
  exact preserve

end ArgumentPreservation.Conditional
