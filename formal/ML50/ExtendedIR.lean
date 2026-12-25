import ML50.Core

namespace ML50.ExtendedIR

/-- #96 CFG / SSA IR -/
structure SsaAssign where
  target : String
  expr : Expr
  deriving BEq, Repr

structure BasicBlock where
  id : String
  assigns : List SsaAssign
  next : Option String
  deriving BEq, Repr

/-- #97 Effect / State IR -/
inductive EffectKind where
  | pure
  | dbRead
  | dbWrite
  | externalIo
  deriving DecidableEq, Repr

/-- #98 Relational / SQL three-valued logic -/
inductive SqlBool where
  | sqlTrue
  | sqlFalse
  | sqlNull
  deriving DecidableEq, Repr

def sqlAnd : SqlBool → SqlBool → SqlBool
  | .sqlFalse, _ => .sqlFalse
  | _, .sqlFalse => .sqlFalse
  | .sqlTrue, .sqlTrue => .sqlTrue
  | _, _ => .sqlNull

theorem sqlAnd_false_absorbs_null :
    sqlAnd .sqlFalse .sqlNull = .sqlFalse := rfl

/-- #99 Memory IR: bounded slice read/write -/
def readBounded (buf : List Val) (idx : Nat) : Outcome :=
  if h : idx < buf.length then .ok (buf[idx]) else .err .overflowUB

theorem readBounded_oob_is_err (buf : List Val) (idx : Nat) (h : ¬ idx < buf.length) :
    readBounded buf idx = .err .overflowUB := by
  simp [readBounded, h]

/-- #104 Round-trip boundary guard -/
inductive RoundTripCapability where
  | exactSubset
  | guardedRefinement
  | unidirectionalOnly
  deriving DecidableEq, Repr

def canRoundTrip : RoundTripCapability → Bool
  | .exactSubset => true
  | .guardedRefinement => true
  | .unidirectionalOnly => false

theorem unidirectional_cannot_claim_round_trip :
    canRoundTrip .unidirectionalOnly = false := rfl

end ML50.ExtendedIR
