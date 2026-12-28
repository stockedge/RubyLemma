namespace ArgumentPreservation.Conditional

deriving instance DecidableEq for LabeledInsn

inductive OperandInsn where
  | mark (id : Nat)
  | branchif (id : Nat)
  | branchunless (id : Nat)
  | jump (id : Nat)
  | dup
  | pop
  | getlocal_WC_0 (index : Nat)
  | putobject (n : Int)
  | putobject_INT2FIX_0_
  | putobject_INT2FIX_1_
  | opt_plus (mid : List Nat) (flag argc : Nat)
  | opt_minus (mid : List Nat) (flag argc : Nat)
  | opt_mult (mid : List Nat) (flag argc : Nat)
  | opt_div (mid : List Nat) (flag argc : Nat)
  | opt_mod (mid : List Nat) (flag argc : Nat)
  | opt_lt (mid : List Nat) (flag argc : Nat)
  | opt_le (mid : List Nat) (flag argc : Nat)
  | opt_eq (mid : List Nat) (flag argc : Nat)
  | opt_ge (mid : List Nat) (flag argc : Nat)
  | opt_gt (mid : List Nat) (flag argc : Nat)
  | opt_send_without_block (mid : List Nat) (flag argc : Nat)

def translateOperand (locals : Nat) : OperandInsn → Option LabeledInsn
  | .mark id => some (.mark id)
  | .branchif id => some (.emit (.plain (.brTrue id)))
  | .branchunless id => some (.emit (.plain (.brFalse id)))
  | .jump id => some (.emit (.plain (.jump id)))
  | .dup => some (.emit .dup)
  | .pop => some (.emit .pop)
  | .getlocal_WC_0 i =>
    if 3 ≤ i ∧ i ≤ locals + 2 then
      some (.emit (.plain (.step (.load (locals + 2 - i)))))
    else none
  | .putobject n => some (.emit (.plain (.step (.push n))))
  | .putobject_INT2FIX_0_ => some (.emit (.plain (.step (.push 0))))
  | .putobject_INT2FIX_1_ => some (.emit (.plain (.step (.push 1))))
  | .opt_plus mid flag argc =>
    if flag == 16 && argc == 1 && mid == [43] then some (.emit (.plain (.step (.binary .add)))) else none
  | .opt_minus mid flag argc =>
    if flag == 16 && argc == 1 && mid == [45] then some (.emit (.plain (.step (.binary .sub)))) else none
  | .opt_mult mid flag argc =>
    if flag == 16 && argc == 1 && mid == [42] then some (.emit (.plain (.step (.binary .mul)))) else none
  | .opt_div mid flag argc =>
    if flag == 16 && argc == 1 && mid == [47] then some (.emit (.plain (.step (.binary .div)))) else none
  | .opt_mod mid flag argc =>
    if flag == 16 && argc == 1 && mid == [37] then some (.emit (.plain (.step (.binary .mod)))) else none
  | .opt_lt mid flag argc =>
    if flag == 16 && argc == 1 && mid == [60] then some (.emit (.plain (.cmp .lt))) else none
  | .opt_le mid flag argc =>
    if flag == 16 && argc == 1 && mid == [60, 61] then some (.emit (.plain (.cmp .le))) else none
  | .opt_eq mid flag argc =>
    if flag == 16 && argc == 1 && mid == [61, 61] then some (.emit (.plain (.cmp .eq))) else none
  | .opt_ge mid flag argc =>
    if flag == 16 && argc == 1 && mid == [62, 61] then some (.emit (.plain (.cmp .ge))) else none
  | .opt_gt mid flag argc =>
    if flag == 16 && argc == 1 && mid == [62] then some (.emit (.plain (.cmp .gt))) else none
  | .opt_send_without_block mid flag argc =>
    if flag != 16 || argc != 0 then none
    else if mid == [43, 64] then some (.emit (.plain (.step (.unary .pos))))
    else if mid == [45, 64] then some (.emit (.plain (.step (.unary .neg))))
    else none

def translateOperands (locals : Nat) (ops : List OperandInsn) :=
  ops.mapM (translateOperand locals)

theorem liftOperands (input : Option (List LabeledInsn)) (labels : List LabeledInsn)
    (fuel : Nat) (env : Env) (stack : Stack) (args : List Term)
    (agree : input = some labels)
    (preserve : ((resolveLabels labels).bind (fun xs => decodeRaw xs fuel 0 [])).bind
      (fun code => execute env code stack) = evalList env args stack) :
    ((input.bind resolveLabels).bind (fun xs => decodeRaw xs fuel 0 [])).bind
      (fun code => execute env code stack) = evalList env args stack := by
  rw [agree]
  exact preserve

end ArgumentPreservation.Conditional
