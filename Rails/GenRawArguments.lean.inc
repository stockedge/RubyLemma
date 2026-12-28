namespace ArgumentPreservation.Conditional

inductive RawInsn where
  | plain (op : Insn)
  | dup
  | pop

-- Preserve original PCs. Explore both comparison outcomes, consuming the
-- saved Boolean one instruction at a time, independently of guard fusion.
def decodeRaw (ops : List RawInsn) : Nat → Nat → List Bool → Option Code
  | 0, _, _ => none
  | fuel+1, pc, flags =>
    if pc = ops.length then
      if flags.isEmpty then some .done else none
    else do
      match ← ops[pc]?, flags with
      | .plain (.step op), [] => return .step op (← decodeRaw ops fuel (pc+1) [])
      | .plain (.cmp op), [] =>
        return .branch op (← decodeRaw ops fuel (pc+1) [true])
                          (← decodeRaw ops fuel (pc+1) [false])
      | .plain (.jump target), [] => decodeRaw ops fuel target []
      | .dup, b::bs => decodeRaw ops fuel (pc+1) (b::b::bs)
      | .pop, _::bs => decodeRaw ops fuel (pc+1) bs
      | .plain (.brTrue target), b::bs =>
        decodeRaw ops fuel (if b then target else pc+1) bs
      | .plain (.brFalse target), b::bs =>
        decodeRaw ops fuel (if b then pc+1 else target) bs
      | _, _ => none

end ArgumentPreservation.Conditional
