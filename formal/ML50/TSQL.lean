import ML50.ExtendedIR

namespace ML50.ExtendedIR.TSQL

inductive Tag where
  | absent | upper | lower | other
  deriving DecidableEq, Repr

inductive Truth where
  | yes | no | unknown
  deriving DecidableEq, Repr

def equalA (foldCase : Bool) : Tag → Truth
  | .absent => .unknown
  | .upper => .yes
  | .lower => if foldCase then .yes else .no
  | .other => .no

def roundCents (n : Int) : Int :=
  if n < 0 then -((-n + 5) / 10) else (n + 5) / 10

structure Result where
  error : Int
  caught : Int
  ledger : List Int
  finalState : Int
  deriving DecidableEq, Repr

def transact (before : List Int) (delta : Int) (abort fail : Bool) : Result :=
  let staged := delta :: before
  if fail then ⟨2627, if abort then -1 else 1, before, 0⟩
  else ⟨0,0,staged,0⟩

def contribution (tag : Tag) (mills : Option Int) : Int :=
  if equalA true tag = .yes then (mills.map roundCents).getD 0 else 0

theorem null_unknown (ci : Bool) : equalA ci .absent = .unknown := rfl

theorem case_distinction :
    equalA true .lower = .yes ∧ equalA false .lower = .no := ⟨rfl,rfl⟩

theorem null_no_credit (m : Option Int) : contribution .absent m = 0 := rfl

theorem missing_amount (tag : Tag) : contribution tag none = 0 := by
  simp [contribution]

theorem half_away (n : Int) (h : n ≥ 0) :
    roundCents (10*n+5) = n+1 ∧ roundCents (-(10*n+5)) = -(n+1) := by
  unfold roundCents
  constructor <;> split <;> omega

theorem safe_aggregate (n : Int) (h : -2147483648 ≤ n ∧ n ≤ 2147483647) :
    -2147483648 ≤ 125 + roundCents n ∧ 125 + roundCents n ≤ 2147483647 := by
  unfold roundCents
  split <;> omega

theorem commit_sum (s : List Int) (v : Int) (a : Bool) :
    (transact s v a false).ledger.sum = v + s.sum := by simp [transact]

theorem rollback (s : List Int) (v : Int) (a : Bool) :
    (transact s v a true).ledger = s := rfl

theorem abort_effect (s : List Int) (v : Int) :
    (transact s v true true).caught = -1 ∧ (transact s v false true).caught = 1 := by
  exact ⟨rfl,rfl⟩

theorem no_open_transaction (s : List Int) (v : Int) (a f : Bool) :
    (transact s v a f).finalState = 0 := by cases f <;> rfl

def emit (scale : Nat) (_ : scale = 2) : String :=
  "CREATE PROCEDURE #aggregate\n" ++
  "  @tag varchar(8), @mills int, @abort bit, @fail bit\n" ++
  "AS\n" ++
  "BEGIN\n" ++
  "  SET NOCOUNT ON;\n" ++
  "  IF @abort = 0 SET XACT_ABORT OFF ELSE SET XACT_ABORT ON;\n" ++
  "  DECLARE @ci int = CASE WHEN @tag COLLATE Latin1_General_100_CI_AS = 'A' THEN 1\n" ++
  "                         WHEN @tag COLLATE Latin1_General_100_CI_AS <> 'A' THEN 0 ELSE -1 END;\n" ++
  "  DECLARE @cs int = CASE WHEN @tag COLLATE Latin1_General_100_CS_AS = 'A' THEN 1\n" ++
  "                         WHEN @tag COLLATE Latin1_General_100_CS_AS <> 'A' THEN 0 ELSE -1 END;\n" ++
  "  DECLARE @amount decimal(12,3) = CAST(@mills AS decimal(14,3)) / 1000;\n" ++
  "  DECLARE @cents int = CONVERT(int, ROUND(@amount, " ++ toString scale ++ ") * 100);\n" ++
  "  DECLARE @state int = 0, @code int = 0;\n" ++
  "  BEGIN TRY\n" ++
  "    BEGIN TRANSACTION;\n" ++
  "    INSERT #ledger VALUES (1, CASE WHEN @ci = 1 THEN ISNULL(@cents, 0) ELSE 0 END);\n" ++
  "    IF @fail = 1 INSERT #ledger VALUES (0, 999);\n" ++
  "    COMMIT TRANSACTION;\n" ++
  "  END TRY\n" ++
  "  BEGIN CATCH\n" ++
  "    SET @state = XACT_STATE();\n" ++
  "    SET @code = ERROR_NUMBER();\n" ++
  "    IF @state <> 0 ROLLBACK TRANSACTION;\n" ++
  "  END CATCH;\n" ++
  "  SELECT @ci, @cs, ISNULL(CONVERT(varchar(16), @cents), 'N'),\n" ++
  "         @code, @state, COUNT(*), SUM(cents), XACT_STATE() FROM #ledger;\n" ++
  "END;\n"

end ML50.ExtendedIR.TSQL
