namespace TrimDecode

open TrimVM

def decodeCall (op mid : String) (flag argc : Nat) : Option Op :=
  match op, mid, flag, argc with
  | "opt_gt", ">", 16, 1 => some (.cmp (fun a b => decide (a > b)))
  | "opt_lt", "<", 16, 1 => some (.cmp (fun a b => decide (a < b)))
  | "opt_eq", "==", 16, 1 => some (.cmp (fun a b => decide (a = b)))
  | "opt_ge", ">=", 16, 1 => some (.cmp (fun a b => decide (a >= b)))
  | "opt_le", "<=", 16, 1 => some (.cmp (fun a b => decide (a <= b)))
  | "opt_plus", "+", 16, 1 => some (.arithmetic (fun a b => a + b))
  | "opt_minus", "-", 16, 1 => some (.arithmetic (fun a b => a - b))
  | "opt_mult", "*", 16, 1 => some (.arithmetic (fun a b => a * b))
  | "opt_send_without_block", "eval", 20, 1 => some .invoke
  | "opt_send_without_block", "strip", 16, 0 => some (.trim0 0)
  | "opt_send_without_block", "lstrip", 16, 0 => some (.trim0 1)
  | "opt_send_without_block", "rstrip", 16, 0 => some (.trim0 2)
  | "opt_send_without_block", "chop", 16, 0 => some (.trim0 3)
  | "opt_send_without_block", "chomp", 16, 0 => some (.trim0 4)
  | "opt_send_without_block", "chomp", 16, 1 => some (.trim1 4)
  | "opt_send_without_block", "delete_prefix", 16, 1 => some (.trim1 5)
  | "opt_send_without_block", "delete_suffix", 16, 1 => some (.trim1 6)
  | _, _, _, _ => none

inductive Raw where
  | label (id : Nat)
  | plain (name : String)
  | integer (name : String) (n : Int)
  | text (name : String) (xs : List Nat)
  | target (name : String) (id : Nat)
  | call (name mid : String) (flag argc : Nat)

def distance (id : Nat) : List Raw → Option Nat
  | [] => none
  | .label found :: rest =>
      if found = id then some 0 else
        match distance id rest with
        | some d => some d
        | none => none
  | _ :: rest =>
      match distance id rest with
      | some d => some (Nat.succ d)
      | none => none

def decode (slots : Nat) : List Raw -> Option (List Op)
  | [] => some []
  | row :: rest => do
      let ops <- decode slots rest
      match row with
      | .label _ => pure ops
      | .plain name =>
          match name with
          | "putself" => pure (.push .receiver :: ops)
          | "putobject_INT2FIX_0_" => pure (.push (.num 0) :: ops)
          | "putobject_INT2FIX_1_" => pure (.push (.num 1) :: ops)
          | "leave" => pure (.leave :: ops)
          | _ => none
      | .integer name n =>
          match name with
          | "putobject" => pure (.push (.num n) :: ops)
          | "getlocal_WC_0" =>
              if 3 <= n && n <= Int.ofNat slots + 2 then
                pure (.load n.toNat :: ops)
              else none
          | "setlocal_WC_0" =>
              if 3 <= n && n <= Int.ofNat slots + 2 then
                pure (.store n.toNat :: ops)
              else none
          | _ => none
      | .text name xs =>
          match name with
          | "putobject" | "putstring" | "putchilledstring" =>
              pure (.push (.text xs) :: ops)
          | _ => none
      | .target name id =>
          match name, distance id rest with
          | "branchif", some skip => pure (.branch true skip :: ops)
          | "branchunless", some skip => pure (.branch false skip :: ops)
          | "jump", some skip => pure (.jump skip :: ops)
          | _, _ => none
      | .call name mid flag argc =>
          match decodeCall name mid flag argc with
          | some op => pure (op :: ops)
          | none => none

end TrimDecode
