import ML50.ExtendedIR

namespace ML50.ExtendedIR.PowerShell

inductive Item where
  | nullRow | nullField | stop | textNeg | textTen
  | flag (b : Bool)
  | number (i : Int32)
  deriving DecidableEq, Repr

structure Stats where
  seen : Nat := 0
  missing : Nat := 0
  errors : Nat := 0
  used : Nat := 0
  total : Int := 0
  halted : Bool := false
  deriving DecidableEq, Repr

def add (s : Stats) (n : Int) : Stats :=
  { s with used := s.used + 1, total := s.total + n }

def step (s : Stats) (x : Item) : Stats :=
  if s.halted then s else
  let t := { s with seen := s.seen + 1 }
  match x with
  | .nullRow => { t with missing := s.missing + 1 }
  | .nullField => { t with errors := s.errors + 1 }
  | .stop => { t with halted := true }
  | .textNeg => add t (-2)
  | .textTen => add t 10
  | .flag b => add t (if b then 1 else 0)
  | .number i => add t i.toInt

def passed (s : Stats) (limit : Int) : Bool :=
  !s.halted && decide (limit ≤ s.total)

def partition (s : Stats) : Prop :=
  s.seen = s.used + s.missing + s.errors + (if s.halted then 1 else 0)

theorem preserves (s : Stats) (x : Item) (h : partition s) :
    partition (step s x) := by
  cases e : s.halted <;> cases x <;> simp [partition,step,add,e] at * <;> omega

theorem accounting (xs : List Item) (s : Stats) (h : partition s) :
    partition (xs.foldl step s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih => exact ih _ (preserves s x h)

theorem stopped (s : Stats) (xs : List Item) :
    (Item.stop :: xs).foldl step s = step s .stop := by
  have e : (step s .stop).halted = true := by cases h : s.halted <;> simp [step,h]
  change xs.foldl step (step s .stop) = _
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have a : step (step s .stop) x = step s .stop := by rw [step]; simp [e]
    simpa only [List.foldl_cons,a] using ih

theorem noApproval (s : Stats) (limit : Int) (h : s.halted = true) :
    passed s limit = false := by simp [passed,h]

theorem nonterminating :
    [Item.nullField,.textTen].foldl step {} =
      { seen := 2, used := 1, errors := 1, total := 10 } := rfl

theorem widened :
    ([Item.number Int32.maxValue, .number Int32.maxValue].foldl step {}).total =
      4294967294 := by decide

/-- The canonical output reverses the comparison on integer operands. -/
def emit (limit : Nat) : String :=
  String.intercalate "\n" [
    "function Measure-Batch {",
    "    param([object[]]$Rows)",
    "    $seen = 0",
    "    $missing = 0",
    "    $used = 0",
    "    $sum = 0L",
    "    $state = 'ok'",
    "    try {",
    "        $Rows | ForEach-Object {",
    "            $seen += 1",
    "            if ($null -eq $_) {",
    "                $missing += 1",
    "            } elseif ($_.Amount -is [string] -and $_.Amount -eq 'stop') {",
    "                throw 'halt'",
    "            } elseif ($null -eq $_.Amount) {",
    "                Write-Error -Message 'missing amount' -ErrorId MissingAmount -ErrorAction Continue",
    "            } else {",
    "                $sum += [int]$_.Amount",
    "                $used += 1",
    "            }",
    "        }",
    "    } catch {",
    "        if ($_.Exception.Message -ne 'halt') { throw }",
    "        $state = 'halt'",
    "    }",
    "    [pscustomobject]@{",
    "        Seen = $seen",
    "        Missing = $missing",
    "        Used = $used",
    "        Sum = $sum",
    "        State = $state",
    "        Passed = ($state -eq 'ok' -and " ++ toString limit ++ "L -le $sum)",
    "    }",
    "}"]

end ML50.ExtendedIR.PowerShell
