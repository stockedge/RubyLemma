import ML50.ExtendedIR

namespace ML50.ExtendedIR.ObjC

inductive Receiver where
  | absent
  | base
  | premium
  deriving DecidableEq, Repr

structure Observation where
  result : Int
  calls : Nat
  liveInside : Bool
  released : Nat
  weakCleared : Bool
  deriving DecidableEq, Repr

def maxInt : Int := 9223372036854775807
def minInt : Int := -9223372036854775808

def increment (x : Int) : Int := if x = maxInt then x else x + 1

def dispatch (r : Receiver) (x : Int) : Int :=
  match r with
  | .absent => 0
  | .base => x
  | .premium => increment x

inductive Ref where
  | nil
  | live (kind : Receiver)
  | expired
  deriving DecidableEq, Repr

def weakLoad : Ref → Option Receiver
  | .live k => some k
  | _ => none

def dropLast : Ref → Ref × Nat
  | .live _ => (.expired, 1)
  | other => (other, 0)

def observe (k : Receiver) (x : Int) : Option Observation :=
  if minInt ≤ x ∧ x ≤ maxInt then
    let ref := if k = .absent then Ref.nil else Ref.live k
    let before := weakLoad ref
    let (after, count) := dropLast ref
    some ⟨dispatch k x, before.isSome.toNat, before.isSome, count, (weakLoad after).isNone⟩
  else none

theorem nil_message (x : Int) : dispatch .absent x = 0 := rfl

theorem dispatch_override (x : Int) (h : x < maxInt) :
    dispatch .premium x = dispatch .base x + 1 := by
  simp [dispatch, increment, show x ≠ maxInt by omega]

theorem saturates : dispatch .premium maxInt = maxInt := by
  simp [dispatch, increment]

theorem width_guard (k : Receiver) (x : Int) :
    (observe k x).isSome = true ↔ minInt ≤ x ∧ x ≤ maxInt := by
  simp [observe]

theorem no_signed_overflow (k : Receiver) (x : Int) (lo : minInt ≤ x) (hi : x ≤ maxInt) :
    minInt ≤ dispatch k x ∧ dispatch k x ≤ maxInt := by
  cases k <;> simp [dispatch, increment, minInt, maxInt] at * <;>
    first | omega | split <;> omega

theorem weak_zeroing (r : Ref) : weakLoad (dropLast r).1 = none := by
  cases r <;> rfl

theorem no_double_release (r : Ref) : (dropLast (dropLast r).1).2 = 0 := by
  cases r <;> rfl

theorem one_release (k : Receiver) (h : k ≠ .absent) (x : Int)
    (lo : minInt ≤ x) (hi : x ≤ maxInt) :
    observe k x = some ⟨dispatch k x, 1, true, 1, true⟩ := by
  simp [observe, lo, hi, h, weakLoad, dropLast]

def emit (delta : Int) (_ : delta = 1) : String :=
  "#import <Foundation/Foundation.h>\n" ++
  "#include <stdio.h>\n" ++
  "#include <inttypes.h>\n" ++
  "\n" ++
  "_Static_assert(sizeof(NSInteger) == 8, \"requires LP64\");\n" ++
  "static unsigned calls;\n" ++
  "static unsigned releases;\n" ++
  "\n" ++
  "@interface Standard : NSObject\n" ++
  "- (NSInteger)value:(NSInteger)x;\n" ++
  "@end\n" ++
  "\n" ++
  "@implementation Standard\n" ++
  "- (NSInteger)value:(NSInteger)x {\n" ++
  "    ++calls;\n" ++
  "    return x;\n" ++
  "}\n" ++
  "- (void)dealloc {\n" ++
  "    ++releases;\n" ++
  "}\n" ++
  "@end\n" ++
  "\n" ++
  "@interface Premium : Standard\n" ++
  "@end\n" ++
  "\n" ++
  "@implementation Premium\n" ++
  "- (NSInteger)value:(NSInteger)x {\n" ++
  "    ++calls;\n" ++
  "    if (x == NSIntegerMax) return x;\n" ++
  "    return x + " ++ toString delta ++ ";\n" ++
  "}\n" ++
  "@end\n" ++
  "\n" ++
  "static void observe(int tag, NSInteger x) {\n" ++
  "    calls = releases = 0;\n" ++
  "    __weak Standard *weakRef = nil;\n" ++
  "    NSInteger result;\n" ++
  "    int alive;\n" ++
  "    @autoreleasepool {\n" ++
  "        __attribute__((objc_precise_lifetime)) Standard *owner = nil;\n" ++
  "        if (tag == 1) owner = [[Standard alloc] init];\n" ++
  "        if (tag == 2) owner = [[Premium alloc] init];\n" ++
  "        weakRef = owner;\n" ++
  "        result = [owner value:x];\n" ++
  "        alive = weakRef != nil;\n" ++
  "    }\n" ++
  "    printf(\"%ld %u %d %u %d\\n\", (long)result, calls, alive, releases, weakRef == nil);\n" ++
  "}\n" ++
  "\n" ++
  "int main(void) {\n" ++
  "    int tag;\n" ++
  "    int64_t x;\n" ++
  "    while (scanf(\"%d %\" SCNd64, &tag, &x) == 2) {\n" ++
  "        if (tag < 0 || tag > 2) return 2;\n" ++
  "        observe(tag, (NSInteger)x);\n" ++
  "    }\n" ++
  "    return feof(stdin) ? 0 : 1;\n" ++
  "}\n"

end ML50.ExtendedIR.ObjC
