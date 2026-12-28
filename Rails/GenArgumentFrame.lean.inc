namespace ArgumentPreservation.Conditional

deriving instance DecidableEq for OperandInsn

inductive FrameOp where
  | other
  | receiver
  | send (name : List Nat) (flag argc : Nat)
  | arg (op : OperandInsn)
  | leave

-- Ignore the setup prefix only until the first expect send.
def afterExpect : List FrameOp → Option (List FrameOp)
  | [] => none
  | .send mid flag argc :: rest =>
    if mid == [101, 120, 112, 101, 99, 116] then
      match rest with
      | .receiver :: body => if flag == 20 && argc == 1 then some body else none
      | _ => none
    else afterExpect rest
  | _ :: rest => afterExpect rest

def extractOperands (frame : List FrameOp) (matcher outer : List Nat) (arity : Nat) :
    Option (List OperandInsn) := do
  let tail ← afterExpect frame
  match tail.reverse with
  | .leave :: .send method 16 1 :: .send name 20 n :: body =>
    guard (method == outer && name == matcher && n == arity)
    body.reverse.mapM fun
      | .arg op => some op
      | .send mid flag argc => some (.opt_send_without_block mid flag argc)
      | _ => none
  | _ => none

def frameCode (input : Option (List OperandInsn)) (locals fuel : Nat) : Option Code :=
  input.bind fun ops => ((translateOperands locals ops).bind resolveLabels).bind
    (fun xs => decodeRaw xs fuel 0 [])

theorem liftFrame (input : Option (List OperandInsn)) (ops : List OperandInsn)
    (locals fuel : Nat) (env : Env) (stack : Stack) (args : List Term)
    (agree : input = some ops)
    (preserve : (((translateOperands locals ops).bind resolveLabels).bind
      (fun xs => decodeRaw xs fuel 0 [])).bind
      (fun code => execute env code stack) = evalList env args stack) :
    (frameCode input locals fuel).bind (fun code => execute env code stack) =
      evalList env args stack := by
  rw [agree]
  exact preserve

end ArgumentPreservation.Conditional
