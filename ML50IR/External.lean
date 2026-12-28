/-!
# ML50-20 External formal semantics / verifier integration

Bounded contract layer for #105.  It separates:

* kernel proofs, external deductive checkers, native compilers, dynamic
  sanitizers, and unverified tests;
* adapter metadata (license, version pin, TCB, supported subset, unsupported
  constructs, timeout, unknown policy);
* fail-closed gate composition: `unknown`, `timeout`, `unavailable`, `error`,
  or `violated` never count as `verified`.

The Ruby runner probes the actual tools and binds command lines, versions,
exit codes and output hashes into the evidence JSON.  Toolchains that are not
installed are recorded as `unavailable`, with the probe command as evidence.
-/

namespace ML50IR.External

inductive Verdict where
  | verified
  | violated
  | unknown
  | timeout
  | unavailable
  | error
  deriving Repr, BEq, DecidableEq

inductive TrustClass where
  | leanKernel
  | smtSolver
  | nativeCompiler
  | dynamicSanitizer
  | externalProofTool
  | unchecked
  deriving Repr, BEq, DecidableEq

structure Check where
  id : String
  tool : String
  version : String
  command : String
  trust : TrustClass
  verdict : Verdict
  timeoutMs : Nat
  outputSha256 : String
  assumptions : List String
  deriving Repr

structure Gate where
  required : List String
  checks : List (Prod String Verdict)
  deriving Repr

def verdictOf (checks : List (Prod String Verdict)) (id : String) : Option Verdict :=
  (checks.find? (fun entry => entry.1 == id)).map Prod.snd

/-- Recursive conjunction over the required check ids. -/
def allVerified : List String -> List (Prod String Verdict) -> Bool
  | [], _ => true
  | id :: rest, checks =>
    decide (verdictOf checks id = some .verified) && allVerified rest checks

def anyVerdict (checks : List (Prod String Verdict)) (v : Verdict) : Bool :=
  checks.any (fun entry => entry.2 == v)

def failureVerdict (checks : List (Prod String Verdict)) : Verdict :=
  if anyVerdict checks .timeout then .timeout
  else if anyVerdict checks .unknown then .unknown
  else if anyVerdict checks .unavailable then .unavailable
  else if anyVerdict checks .violated then .violated
  else .error

def gate (g : Gate) : Verdict :=
  if allVerified g.required g.checks then .verified else failureVerdict g.checks

theorem failureVerdict_ne_verified (checks : List (Prod String Verdict)) :
    failureVerdict checks = .verified -> False := by
  intro h
  unfold failureVerdict at h
  repeat' split at h
  all_goals cases h

/-- If the gate is `verified`, every required check is `verified`. -/
theorem allVerified_eq_true {required : List String} {checks : List (Prod String Verdict)}
    (h : allVerified required checks = true) :
    forall id, List.Mem id required -> verdictOf checks id = some .verified := by
  induction required with
  | nil =>
    intro id hid
    cases hid
  | cons head tail ih =>
    intro id hid
    simp [allVerified, Bool.and_eq_true] at h
    rcases h with ⟨hhead, htail⟩
    cases hid with
    | head => exact hhead
    | tail _ hmem => exact ih htail id hmem

theorem gate_verified_implies_all (g : Gate) (h : gate g = .verified) :
    allVerified g.required g.checks = true := by
  unfold gate at h
  split at h
  · assumption
  · exact False.elim ((failureVerdict_ne_verified g.checks) h)

/-- Any required `unknown` blocks the gate; it cannot be promoted to verified. -/
theorem gate_not_verified_of_unknown (g : Gate) (id : String)
    (hid : List.Mem id g.required) (h : verdictOf g.checks id = some .unknown) :
    gate g = .verified -> False := by
  intro hg
  have hall := gate_verified_implies_all g hg
  have hreq := allVerified_eq_true hall id hid
  rw [h] at hreq
  cases hreq

theorem gate_not_verified_of_timeout (g : Gate) (id : String)
    (hid : List.Mem id g.required) (h : verdictOf g.checks id = some .timeout) :
    gate g = .verified -> False := by
  intro hg
  have hall := gate_verified_implies_all g hg
  have hreq := allVerified_eq_true hall id hid
  rw [h] at hreq
  cases hreq

theorem gate_not_verified_of_unavailable (g : Gate) (id : String)
    (hid : List.Mem id g.required) (h : verdictOf g.checks id = some .unavailable) :
    gate g = .verified -> False := by
  intro hg
  have hall := gate_verified_implies_all g hg
  have hreq := allVerified_eq_true hall id hid
  rw [h] at hreq
  cases hreq

/-- Adapter contract.  `availability` is a probe result, not a proof claim. -/
structure AdapterContract where
  name : String
  license : String
  versionPin : String
  tcb : List String
  supportedSubset : List String
  unsupported : List String
  timeoutMs : Nat
  unknownPolicy : String
  availability : Verdict
  deriving Repr

def z3Contract : AdapterContract :=
  { name := "z3"
    license := "MIT"
    versionPin := "observed at runtime"
    tcb := ["SMT solver soundness", "SMT-LIB encoding", "timeout handling"]
    supportedSubset := ["quantifier-free integer/boolean obligations", "bounded VC checks"]
    unsupported := ["unbounded induction", "heap separation logic without encoding"]
    timeoutMs := 5000
    unknownPolicy := "unknown is propagated and blocks the gate"
    availability := .unavailable }

def rustcContract : AdapterContract :=
  { name := "rustc"
    license := "MIT/Apache-2.0"
    versionPin := "observed at runtime"
    tcb := ["Rust compiler/borrow checker", "LLVM backend"]
    supportedSubset := ["borrow/move compile-time diagnostics", "safe executable subset"]
    unsupported := ["unsafe aliasing proofs", "Miri UB detection when Miri is absent"]
    timeoutMs := 60000
    unknownPolicy := "compiler error is a failure, not a proof of safety"
    availability := .unavailable }

def gccContract : AdapterContract :=
  { name := "gcc-asan-ubsan"
    license := "GPL-3.0-or-later"
    versionPin := "observed at runtime"
    tcb := ["GCC frontend/backend", "AddressSanitizer", "UndefinedBehaviorSanitizer"]
    supportedSubset := ["dynamic UAF/OOB/uninitialised fixtures", "exit-status classification"]
    unsupported := ["proof of absence of UB", "all undefined behaviour classes"]
    timeoutMs := 60000
    unknownPolicy := "sanitizer silence is bounded dynamic evidence, not a proof"
    availability := .unavailable }

def aeneasContract : AdapterContract :=
  { name := "aeneas-charon"
    license := "Apache-2.0"
    versionPin := "not installed"
    tcb := ["Charon frontend", "Aeneas translation", "LLBC semantics"]
    supportedSubset := ["evaluated candidate; no local execution"]
    unsupported := ["source translation", "proof binding"]
    timeoutMs := 0
    unknownPolicy := "unavailable blocks the gate"
    availability := .unavailable }

def kContract : AdapterContract :=
  { name := "k-framework"
    license := "BSD-3-Clause"
    versionPin := "not installed"
    tcb := ["K frontend", "K semantics", "matching logic"]
    supportedSubset := ["evaluated candidate; no local execution"]
    unsupported := ["source translation", "proof binding"]
    timeoutMs := 0
    unknownPolicy := "unavailable blocks the gate"
    availability := .unavailable }

def llvmContract : AdapterContract :=
  { name := "llvm"
    license := "Apache-2.0-with-LLVM-exception"
    versionPin := "not installed"
    tcb := ["LLVM IR semantics", "optimisation passes", "backend"]
    supportedSubset := ["evaluated candidate; no local execution"]
    unsupported := ["IR translation", "refinement proof"]
    timeoutMs := 0
    unknownPolicy := "unavailable blocks the gate"
    availability := .unavailable }

def candidates : List AdapterContract :=
  [z3Contract, rustcContract, gccContract, aeneasContract, kContract, llvmContract]

theorem aeneas_unavailable : aeneasContract.availability = .unavailable := rfl
theorem k_unavailable : kContract.availability = .unavailable := rfl
theorem llvm_unavailable : llvmContract.availability = .unavailable := rfl

/-- Claim status.  `tested` is deliberately weaker than `proved` or
`externallyChecked`. -/
inductive ClaimStatus where
  | proved
  | externallyChecked
  | tested
  | blocked
  deriving Repr, BEq, DecidableEq

structure Claim where
  id : String
  kernelProved : Bool
  externalChecks : List String
  testedOnly : Bool
  tcb : List String
  deriving Repr

def statusOf (c : Claim) : ClaimStatus :=
  if c.kernelProved then .proved
  else if c.externalChecks.length > 0 && !c.testedOnly then .externallyChecked
  else if c.testedOnly then .tested
  else .blocked

theorem tested_is_not_proved (c : Claim) (hk : c.kernelProved = false)
    (ht : c.testedOnly = true) : statusOf c = .proved -> False := by
  intro h
  unfold statusOf at h
  simp [hk, ht] at h

/-- Proof/TCB boundary record. -/
structure Boundary where
  claim : String
  kernel : List String
  external : List String
  tcb : List String
  outOfScope : List String
  deriving Repr

def memoryBoundary : Boundary :=
  { claim := "bounded memory IR detects UAF/OOB/uninitialised reads"
    kernel := ["ML50IR.Memory.read_ok_implies_initialized", "ML50IR.Memory.move_twice_fails"]
    external := ["gcc AddressSanitizer probe", "rustc borrow-check probe"]
    tcb := ["GCC/ASan", "rustc borrow checker", "Ruby reference interpreter"]
    outOfScope := ["provenance", "atomics", "volatile", "custom allocators"] }

def refinementBoundary : Boundary :=
  { claim := "representable Lean expressions preserve observations in Ruby/C"
    kernel := ["ML50IR.Refinement.readback_compile", "ML50IR.Refinement.compile_sound",
               "ML50IR.Refinement.guarded_ok_implies_guards"]
    external := ["CRuby execution of emitted Ruby", "GCC execution of emitted C"]
    tcb := ["Lean printer", "CRuby", "GCC", "artifact validator"]
    outOfScope := ["functions", "dependent types", "quotients", "Prop data"] }

/- Executable checks. -/
#eval failureVerdict [("c", .timeout), ("d", .verified)]
#eval failureVerdict [("c", .unknown)]
#eval failureVerdict [("c", .unavailable)]
#eval failureVerdict [("c", .violated)]
#eval gate { required := ["c"], checks := [("c", .verified)] }
#eval gate { required := ["c", "d"], checks := [("c", .verified), ("d", .unknown)] }
#eval statusOf { id := "x", kernelProved := true, externalChecks := [], testedOnly := false, tcb := [] }
#eval statusOf { id := "x", kernelProved := false, externalChecks := ["z3"], testedOnly := false, tcb := [] }
#eval statusOf { id := "x", kernelProved := false, externalChecks := [], testedOnly := true, tcb := [] }
#eval candidates.map (fun c => (c.name, c.availability))
#eval memoryBoundary
#eval refinementBoundary

end ML50IR.External
