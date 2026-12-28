/-!
# ML50-18 Hardware/Dataflow IR: multi-valued logic, delta cycles, scan cycles

Bounded model for #103.  It covers:

* four-valued logic (`0`, `1`, unknown `x`, high-impedance `z`) with explicit
  truth tables;
* synchronous delta-cycle settling for a neutral gate netlist, including a
  combinational-loop fixture that does not settle;
* a PLC scan-cycle model with a proved output/safety invariant;
* a synchronous-versus-sequential update-order fixture;
* explicit unsupported constructs (inertial/transport delay, arbitrary process
  interleaving, metastability, multiple clock domains, multiple drivers);
* a guarantee record that keeps hardware, vendor simulator, and neutral
  reference simulator claims separate.

No vendor HDL simulator is invoked in this file.  The Ruby runner probes
iverilog/verilator/yosys and records `blocked` when they are absent.
-/

namespace ML50IR.Hardware

/-! ## Four-valued logic -/

inductive Logic4 where
  | l0
  | l1
  | lx
  | lz
  deriving Repr, BEq, DecidableEq

def and4 : Logic4 -> Logic4 -> Logic4
  | .l0, _ => .l0
  | .l1, .l0 => .l0
  | .l1, .l1 => .l1
  | .l1, .lx => .lx
  | .l1, .lz => .lx
  | .lx, .l0 => .l0
  | .lx, .l1 => .lx
  | .lx, .lx => .lx
  | .lx, .lz => .lx
  | .lz, .l0 => .l0
  | .lz, .l1 => .lx
  | .lz, .lx => .lx
  | .lz, .lz => .lz

def or4 : Logic4 -> Logic4 -> Logic4
  | .l1, _ => .l1
  | .l0, .l0 => .l0
  | .l0, .l1 => .l1
  | .l0, .lx => .lx
  | .l0, .lz => .lx
  | .lx, .l1 => .l1
  | .lx, .l0 => .lx
  | .lx, .lx => .lx
  | .lx, .lz => .lx
  | .lz, .l1 => .l1
  | .lz, .l0 => .lx
  | .lz, .lx => .lx
  | .lz, .lz => .lz

def not4 : Logic4 -> Logic4
  | .l0 => .l1
  | .l1 => .l0
  | .lx => .lx
  | .lz => .lx

theorem and4_comm (a b : Logic4) : and4 a b = and4 b a := by
  cases a <;> cases b <;> rfl

theorem or4_comm (a b : Logic4) : or4 a b = or4 b a := by
  cases a <;> cases b <;> rfl

theorem and4_zero (a : Logic4) : and4 .l0 a = .l0 := by
  cases a <;> rfl

theorem and4_one_unknown : and4 .l1 .lz = .lx := rfl
theorem or4_zero_unknown : or4 .l0 .lz = .lx := rfl
theorem not4_unknown : not4 .lx = .lx := rfl
theorem not4_highz_is_unknown : not4 .lz = .lx := rfl

/-! ## Neutral netlist and delta-cycle settling -/

inductive Op where
  | and | or | not
  deriving Repr, BEq, DecidableEq

structure Gate where
  out : Nat
  op : Op
  a : Nat
  b : Nat
  deriving Repr, BEq, DecidableEq

abbrev Env := List (Prod Nat Logic4)

def Env.get (env : Env) (wire : Nat) : Logic4 :=
  match env.find? (fun entry => entry.1 == wire) with
  | some entry => entry.2
  | none => .lx

def evalGate (env : Env) (gate : Gate) : Logic4 :=
  match gate.op with
  | .and => and4 (env.get gate.a) (env.get gate.b)
  | .or => or4 (env.get gate.a) (env.get gate.b)
  | .not => not4 (env.get gate.a)

/-- Value of a wire after one synchronous update.  Inputs are preserved; gate
outputs are recomputed from the old environment. -/
def gateValue (gates : List Gate) (env : Env) (wire : Nat) : Logic4 :=
  match gates.find? (fun gate => gate.out == wire) with
  | some gate => evalGate env gate
  | none => env.get wire

/-- One synchronous update: every gate reads the old environment.  Input
wires that are not driven by a gate are preserved, so a cycle cannot silently
lose its inputs. -/
def deltaStep (gates : List Gate) (env : Env) : Env :=
  let updated := env.map (fun entry => (entry.1, gateValue gates env entry.1))
  let missing := gates.filterMap (fun gate =>
    if env.any (fun entry => entry.1 == gate.out) then none
    else some (gate.out, evalGate env gate))
  updated ++ missing

/-- Settle until a fixed point or the fuel bound.  The Boolean is `true` only
when a fixed point was reached; fuel exhaustion is not success. -/
def settle (fuel : Nat) (gates : List Gate) (env : Env) : Env × Bool :=
  match fuel with
  | 0 => (env, false)
  | fuel + 1 =>
    let env' := deltaStep gates env
    if env' = env then (env, true) else settle fuel gates env'

def outputWires (gates : List Gate) : List Nat :=
  gates.map Gate.out

def hasDuplicate : List Nat -> Bool
  | [] => false
  | x :: xs => xs.contains x || hasDuplicate xs

/-- Multiple drivers are outside the neutral model. -/
def analyzeDrivers (gates : List Gate) : Except String Unit :=
  if hasDuplicate (outputWires gates) then
    .error "multiple drivers are outside the neutral model"
  else
    .ok ()

/-- Acyclic fixture: `out1 = not in0`, `out2 = and out1 in1`. -/
def acyclicGates : List Gate :=
  [ { out := 1, op := .not, a := 0, b := 0 }
  , { out := 2, op := .and, a := 1, b := 3 } ]

def acyclicInit : Env := [(0, .l1), (3, .l1), (1, .lx), (2, .lx)]

/-- Combinational loop: `out1 = not out1`; starting at `0` it oscillates. -/
def loopGates : List Gate := [ { out := 1, op := .not, a := 1, b := 1 } ]
def loopInit : Env := [(1, .l0)]

def multiDriverGates : List Gate :=
  [ { out := 1, op := .and, a := 0, b := 0 }
  , { out := 1, op := .or, a := 0, b := 0 } ]

/-- Unsupported hardware constructs.  These must propagate as `unsupported`. -/
inductive HdlConstruct where
  | combinational
  | sequential
  | inertialDelay
  | transportDelay
  | arbitraryInterleaving
  | metastability
  | multipleClockDomains
  | multipleDrivers
  deriving Repr, BEq, DecidableEq

def constructSupport : HdlConstruct -> Except String Unit
  | .combinational | .sequential => .ok ()
  | .inertialDelay => .error "inertial delay is outside the neutral model"
  | .transportDelay => .error "transport delay is outside the neutral model"
  | .arbitraryInterleaving => .error "arbitrary process interleaving is outside the neutral model"
  | .metastability => .error "metastability is outside the neutral model"
  | .multipleClockDomains => .error "multiple clock domains are outside the neutral model"
  | .multipleDrivers => .error "multiple drivers are outside the neutral model"

theorem inertial_delay_unsupported :
    constructSupport .inertialDelay = .error "inertial delay is outside the neutral model" := rfl

theorem metastability_unsupported :
    constructSupport .metastability = .error "metastability is outside the neutral model" := rfl

/-! ## PLC scan cycle -/

structure PlcState where
  input : Bool
  safety : Bool
  output : Bool
  cycle : Nat
  deriving Repr, BEq, DecidableEq

/-- One scan: outputs are computed from the sampled inputs, then the cycle
counter advances.  The invariant is that an energised output implies both the
demand input and the safety input were true in that scan. -/
def scan (s : PlcState) : PlcState :=
  { s with output := s.input && s.safety, cycle := s.cycle + 1 }

theorem scan_preserves_safety_invariant (s : PlcState) :
    (scan s).output = true -> (scan s).input = true ∧ (scan s).safety = true := by
  intro h
  simp [scan] at h
  exact h

def scanTrace (s : PlcState) : List (Prod Bool Bool) -> List PlcState
  | [] => []
  | (input, safety) :: rest =>
    let s' := scan { s with input := input, safety := safety }
    s' :: scanTrace s' rest

def initialPlc : PlcState := { input := false, safety := false, output := false, cycle := 0 }

/-- The input schedule is external; the scan function itself is deterministic. -/
def plcInputs : List (Prod Bool Bool) := [(true, true), (true, false), (false, true), (true, true)]

/-! ## Update order: synchronous versus sequential -/

structure TwoState where
  a : Bool
  b : Bool
  deriving Repr, BEq, DecidableEq

def twoState0 : TwoState := { a := true, b := false }

/-- Both assignments read the old state. -/
def syncStep (s : TwoState) : TwoState := { a := s.b, b := s.a }

/-- Sequential update: the second assignment reads the already-updated `a`. -/
def asyncStep (s : TwoState) : TwoState :=
  let a' := s.b
  { a := a', b := a' }

def updateOrderDiffers : Bool := syncStep twoState0 != asyncStep twoState0

/-! ## Guarantee separation -/

structure Guarantee where
  hardwareVerified : Bool
  vendorSimulatorVerified : Bool
  neutralReferenceSimulatorVerified : Bool
  note : String
  deriving Repr, BEq, DecidableEq

/-- This repository has no hardware-in-the-loop or vendor HDL simulator
evidence.  The neutral reference simulator is the only executable comparison. -/
def neutralGuarantee : Guarantee :=
  { hardwareVerified := false
    vendorSimulatorVerified := false
    neutralReferenceSimulatorVerified := true
    note := "neutral reference simulator only; iverilog/verilator/yosys are probed separately" }

/-- Executable fixture summaries used by the cross-implementation test. -/
def acyclicResult : Env × Bool := settle 10 acyclicGates acyclicInit
def acyclicChecks : Bool :=
  acyclicResult.2 && Env.get acyclicResult.1 1 == .l0 && Env.get acyclicResult.1 2 == .l0
def loopChecks : Bool := !(settle 4 loopGates loopInit).2
def plcOutputs : List Bool := (scanTrace initialPlc plcInputs).map (fun state => state.output)
def plcChecks : Bool := plcOutputs == [true, false, false, true]
def updateOrderChecks : Bool := updateOrderDiffers
def acyclicReport : String := if acyclicChecks then "hardware-acyclic-ok" else "hardware-acyclic-fail"
def loopReport : String := if loopChecks then "hardware-loop-ok" else "hardware-loop-fail"
def plcReport : String := if plcChecks then "hardware-plc-ok" else "hardware-plc-fail"
def updateOrderReport : String :=
  if updateOrderChecks then "hardware-update-order-ok" else "hardware-update-order-fail"

/- Executable checks. -/
#eval (settle 10 acyclicGates acyclicInit)
#eval (settle 4 loopGates loopInit)
#eval analyzeDrivers multiDriverGates
#eval analyzeDrivers acyclicGates
#eval constructSupport .inertialDelay
#eval scan (initialPlc)
#eval scanTrace initialPlc plcInputs
#eval syncStep twoState0
#eval asyncStep twoState0
#eval updateOrderDiffers
#eval neutralGuarantee

end ML50IR.Hardware
