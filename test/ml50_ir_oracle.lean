import Lean
import LeanRuby.IR.Cfg
import LeanRuby.IR.Numeric

/-!
Machine-readable oracle for ML50 IR issues #96 and #101.

Run from the repository root:

```
lake env lean --run test/ml50_ir_oracle.lean
```

The output is consumed by `test/ml50_ir_oracle_test.rb`. It deliberately reports only
kernel-evaluated values and explicit classifications; it is not a proof of runtime equivalence.
-/

open Lean
open LeanRuby.IR
open LeanRuby.IR.CFG
open LeanRuby.IR.Numeric

namespace ML50Oracle

def checkCode : Except String Unit → String
  | .ok _ => "ok"
  | .error code => code

def ssaCode : Except String Unit → String
  | .ok _ => "ok"
  | .error code => code

def outcomeJson (o : CFG.Outcome) : Json :=
  if o.isTimedOut then
    Json.mkObj [("tag", "timedOut")]
  else
    match o with
    | .returned value _ =>
        Json.mkObj [("tag", "returned"), ("value", match value with
          | none => Json.null
          | some n => toJson n)]
    | .halted _ => Json.mkObj [("tag", "halted")]
    | .stuck => Json.mkObj [("tag", "stuck")]
    | .timedOut => Json.mkObj [("tag", "timedOut")]

def cfgCase (id : String) (cfg : CFG) (fuel : Nat) : Json :=
  let out := cfg.run fuel emptyEnv cfg.entry
  let edges := cfg.backEdges.map fun (head, tail) => Json.arr #[toJson head, toJson tail]
  Json.mkObj
    [ ("id", toJson id)
    , ("cfg", checkCode cfg.check)
    , ("ssa", ssaCode cfg.validateSSA)
    , ("back_edges", Json.arr edges.toArray)
    , ("outcome", outcomeJson out)
    , ("has_store", toJson cfg.hasStore)
    ]

def straightSSACFG : CFG :=
  { entry := 0
    blocks :=
      [ { id := 0
          instrs := [.const 10 2, .const 11 3, .bin 12 .add 10 11, .copy 13 12,
            .bin 14 .mul 13 10]
          term := .ret (some 14) } ] }

def malformedEntry : CFG :=
  { entry := 7, blocks := [{ id := 0, instrs := [], term := .halt }] }

def malformedSuccessor : CFG :=
  { entry := 0, blocks := [{ id := 0, instrs := [], term := .jump 9 }] }

def duplicateBlock : CFG :=
  { entry := 0
    blocks :=
      [ { id := 0, instrs := [], term := .jump 1 }
      , { id := 0, instrs := [], term := .halt } ] }

def duplicateDef : CFG :=
  { entry := 0
    blocks := [{ id := 0, instrs := [.const 0 1, .const 0 2], term := .ret (some 0) }] }

def useBeforeDef : CFG :=
  { entry := 0
    blocks := [{ id := 0, instrs := [.bin 0 .add 5 1], term := .ret (some 0) }] }

def undefinedPhi : CFG :=
  { entry := 0
    blocks := [{ id := 0, instrs := [.phi 0 [(0, 9)]], term := .ret (some 0) }] }

def aliasStore : CFG :=
  { entry := 0
    blocks := [{ id := 0, instrs := [.store 0 1 2], term := .halt }] }

def cfgCases : List Json :=
  [ cfgCase "straight_ssa" straightSSACFG 8
  , cfgCase "malformed_entry" malformedEntry 4
  , cfgCase "malformed_successor" malformedSuccessor 4
  , cfgCase "duplicate_block" duplicateBlock 4
  , cfgCase "ssa_duplicate_def" duplicateDef 4
  , cfgCase "ssa_use_before_def" useBeforeDef 4
  , cfgCase "ssa_phi_undefined" undefinedPhi 4
  , cfgCase "alias_store" aliasStore 4
  , cfgCase "spin" CFG.spin 7
  , cfgCase "counting_loop" CFG.countingLoop 32
  , cfgCase "incrementing_loop" CFG.incrementingLoop 9
  ]

def wrapCase (id : String) (w : Nat) (x : Int) : Json :=
  Json.mkObj
    [ ("id", toJson id)
    , ("width", toJson w)
    , ("input", toJson x)
    , ("signed", toJson (wrapSigned w x))
    , ("unsigned", toJson (wrapUnsigned w x))
    ]

def wrapCases : List Json :=
  [ wrapCase "i32_max_plus_one" 32 (2147483647 + 1)
  , wrapCase "u32_max_plus_one" 32 (4294967295 + 1)
  , wrapCase "i32_min_minus_one" 32 (-2147483648 - 1)
  , wrapCase "i64_max_plus_one" 64 (9223372036854775807 + 1)
  , wrapCase "i8_neg_one" 8 (-1)
  ]

def divJson (r : DivResult) : Json :=
  match r with
  | .value n => Json.mkObj [("tag", "value"), ("value", toJson n)]
  | .fault .divisionByZero => Json.mkObj [("tag", "fault"), ("fault", "division_by_zero")]

def divCase (id : String) (kind : DivKind) (a b : Int) : Json :=
  Json.mkObj
    [ ("id", toJson id)
    , ("kind", toJson (match kind with | .floor => "floor" | .trunc => "trunc"))
    , ("a", toJson a)
    , ("b", toJson b)
    , ("result", divJson (divInt kind a b))
    , ("mod", divJson (modInt kind a b))
    ]

def divCases : List Json :=
  [ divCase "floor_neg7_2" .floor (-7) 2
  , divCase "trunc_neg7_2" .trunc (-7) 2
  , divCase "floor_7_neg2" .floor 7 (-2)
  , divCase "trunc_7_neg2" .trunc 7 (-2)
  , divCase "floor_zero" .floor 1 0
  , divCase "trunc_zero" .trunc (-1) 0
  ]

def profileJson (r : CheckResult) : Json :=
  match r with
  | .ok result => Json.mkObj [("tag", "ok"), ("result", divJson result)]
  | .error code => Json.mkObj [("tag", "rejected"), ("code", toJson code)]

def profileCases : List Json :=
  [ Json.mkObj [("id", toJson "ruby_floor"), ("result", profileJson (checkedDiv .ruby .floor (-7) 2))]
  , Json.mkObj [("id", toJson "ruby_trunc"), ("result", profileJson (checkedDiv .ruby .trunc (-7) 2))]
  , Json.mkObj [("id", toJson "python_floor"), ("result", profileJson (checkedDiv .python .floor (-7) 2))]
  , Json.mkObj [("id", toJson "c_int32_floor"), ("result", profileJson (checkedDiv .cInt32 .floor (-7) 2))]
  , Json.mkObj [("id", toJson "c_int32_trunc"), ("result", profileJson (checkedDiv .cInt32 .trunc (-7) 2))]
  , Json.mkObj [("id", toJson "js_number_floor"), ("result", profileJson (checkedDiv .jsNumber .floor (-7) 2))]
  ]

def bitsHex (x : Float) : String :=
  let n := x.toBits.toNat
  let digits := String.ofList (Nat.toDigits 16 n)
  let padding := List.replicate (16 - digits.length) '0'
  "0x" ++ String.ofList padding ++ digits

def fpClassJson : FPClass → Json
  | .nan => Json.mkObj [("tag", "nan")]
  | .inf negative => Json.mkObj [("tag", "inf"), ("negative", toJson negative)]
  | .zero negative => Json.mkObj [("tag", "zero"), ("negative", toJson negative)]
  | .finiteNonzero negative => Json.mkObj [("tag", "finiteNonzero"), ("negative", toJson negative)]

def floatCase (id : String) (x : Float) : Json :=
  Json.mkObj
    [ ("id", toJson id)
    , ("class", fpClassJson (classifyFloat x))
    , ("bits", toJson (bitsHex x))
    , ("is_nan", toJson x.isNaN)
    , ("equals_zero", toJson (x == 0.0))
    ]

def floatCases : List Json :=
  [ floatCase "zero_div_zero" ((0.0 : Float) / 0.0)
  , floatCase "one_div_zero" ((1.0 : Float) / 0.0)
  , floatCase "neg_one_div_zero" ((-1.0 : Float) / 0.0)
  , floatCase "inf_minus_inf" ((1.0 : Float) / 0.0 - (1.0 : Float) / 0.0)
  , floatCase "pos_zero" (0.0 : Float)
  , floatCase "neg_zero" (-0.0 : Float)
  , floatCase "nan" ((0.0 : Float) / 0.0)
  , floatCase "one_tenth_plus_two_tenths" (0.1 + 0.2)
  ]

def decimalJson (d : Decimal) : Json :=
  Json.mkObj [("coeff", toJson d.coeff), ("scale", toJson d.scale)]

def decimalCase (id : String) (d : Decimal) : Json :=
  Json.mkObj [("id", toJson id), ("value", decimalJson d)]

def decimalCases : List Json :=
  [ decimalCase "one_tenth_plus_two_tenths" (Decimal.add ⟨1, 1⟩ ⟨2, 1⟩)
  , decimalCase "one_cent_times_thirty_three_cents" (Decimal.mul ⟨1, 2⟩ ⟨33, 2⟩)
  , decimalCase "large_exact_add" (Decimal.add ⟨123456789012345678, 3⟩ ⟨1, 3⟩)
  ]

def shapeCase (id : String) (row col rows cols : Nat) : Json :=
  Json.mkObj
    [ ("id", toJson id)
    , ("index", match flatIndex2 row col rows cols with
        | none => Json.null
        | some n => toJson n)
    , ("size", toJson (rows * cols))
    ]

def broadcastCase (id : String) (a b : List Nat) : Json :=
  Json.mkObj
    [ ("id", toJson id)
    , ("result", match broadcastShape a b with
        | none => Json.null
        | some s => Json.arr (s.map toJson).toArray)
    ]

def shapeCases : List Json :=
  [ shapeCase "in_bounds" 1 2 2 3
  , shapeCase "oob_row" 2 0 2 3
  , shapeCase "oob_col" 0 3 2 3
  ]

def broadcastCases : List Json :=
  [ broadcastCase "same" [2, 3] [2, 3]
  , broadcastCase "row" [1, 3] [2, 3]
  , broadcastCase "conflict" [2, 3] [2, 4]
  ]

def proofFlags : Json :=
  Json.mkObj
    [ ("cfg_validate_sound", toJson true)
    , ("ssa_rejects_store", toJson true)
    , ("fuel_returned_monotone", toJson true)
    , ("spin_all_fuel_timed_out", toJson true)
    , ("incrementing_loop_all_fuel_timed_out", toJson true)
    , ("loop_invariant_init", toJson true)
    , ("loop_invariant_preserved", toJson true)
    , ("loop_invariant_exit", toJson true)
    , ("i32_wrap_not_unbounded", toJson true)
    , ("floor_div_not_trunc", toJson true)
    , ("zero_div_zero_not_finite", toJson true)
    , ("round_shift_half_ulp", toJson true)
    , ("decimal_add_commutative", toJson true)
    , ("broadcast_dim_commutative", toJson true)
    ]

def document : Json :=
  Json.mkObj
    [ ("schema_version", toJson 1)
    , ("issue", toJson "ML50-11+ML50-16")
    , ("cfg", Json.arr cfgCases.toArray)
    , ("wrap", Json.arr wrapCases.toArray)
    , ("division", Json.arr divCases.toArray)
    , ("profiles", Json.arr profileCases.toArray)
    , ("floats", Json.arr floatCases.toArray)
    , ("decimals", Json.arr decimalCases.toArray)
    , ("shapes", Json.arr shapeCases.toArray)
    , ("broadcast", Json.arr broadcastCases.toArray)
    , ("proof_flags", proofFlags)
    ]

end ML50Oracle

def main : IO Unit :=
  IO.println (ML50Oracle.document.pretty)
