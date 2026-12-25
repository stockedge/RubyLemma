import ML50.ExtendedIR

namespace ML50.ExtendedIR.Dart

inductive Target where
  | vm
  | js
  deriving DecidableEq, Repr

inductive Result where
  | missing
  | uninitialized
  | reject
  | quote (price : Int)
  deriving DecidableEq, Repr

inductive Event where
  | start
  | pending
  | resume
  | read
  | complete
  deriving DecidableEq, Repr

def safe : Int := 9007199254740991

def checkedFee (base delta : Int) : Result :=
  if base < 0 || base > safe || delta < 0 || delta > safe then .reject
  else if base > safe - delta then .reject
  else .quote (base + delta)

def specification (base delta : Int) : Result :=
  if 0 ≤ base ∧ 0 ≤ delta ∧ base + delta ≤ safe then .quote (base + delta)
  else .reject

theorem checked_correct (base delta : Int) :
    checkedFee base delta = specification base delta := by
  unfold checkedFee specification
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  unfold safe
  split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)

theorem portable (base delta n : Int) (h : checkedFee base delta = .quote n) :
    0 ≤ n ∧ n ≤ safe ∧ n = base + delta := by
  rw [checked_correct] at h
  unfold specification at h
  split at h
  · cases h
    omega
  · contradiction

abbrev Observation := List Event × Result

def run (base lateFee : Option Int) : Observation :=
  let trace := [Event.start, .pending, .resume]
  match base with
  | none => (trace ++ [.complete], .missing)
  | some b =>
    let events := trace ++ [.read, .complete]
    match lateFee with
    | none => (events, .uninitialized)
    | some d => (events, checkedFee b d)

theorem lazyNull (d : Option Int) :
    run none d = ([.start, .pending, .resume, .complete], .missing) := rfl

theorem lateError (b : Int) :
    (run (some b) none).2 = .uninitialized := rfl

theorem afterAwait (b d : Int) :
    run (some b) (some d) =
      ([.start, .pending, .resume, .read, .complete], specification b d) := by
  simp [run, checked_correct]

/-- Only the two exact backend probes used by this fixture. -/
def probe (t : Target) (x : Int) : Option Int :=
  match t with
  | .vm => if x = 9223372036854775807 then some (-9223372036854775808)
           else if x = safe + 1 then some (x + 1) else none
  | .js => if x = safe + 1 then some x else none

theorem different : probe .vm (safe + 1) ≠ probe .js (safe + 1) := by decide
theorem noUnsafeIncrement : checkedFee safe 1 = .reject := by decide

/-- Canonical source for the single supported tariff. -/
def emit : String :=
  String.intercalate "\n" [
    "class Tariff {",
    "  late final int extra;",
    "}",
    "",
    "Future<String> quote(int? base, Tariff tariff, List<String> trace) async {",
    "  trace.add('start');",
    "  await Future<void>.value();",
    "  trace.add('resume');",
    "  if (base == null) return 'missing';",
    "  trace.add('read');",
    "  final d = tariff.extra;",
    "  const safe = " ++ toString safe ++ ";",
    "  if (base < 0 || base > safe || d < 0 || d > safe) return 'reject';",
    "  if (safe - d < base) return 'reject';",
    "  return 'quote ${base + d}';",
    "}"]

end ML50.ExtendedIR.Dart
