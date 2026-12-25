import ML50.ExtendedIR

namespace ML50.ExtendedIR.FoxPro

structure Row where
  code : List Char
  cents : Option Int
  deriving Repr

inductive Area where
  | sales | returns
  deriving Repr

structure Session where
  sales : List Row
  returns : List Row

def selectArea (s : Session) : Area → List Row
  | .sales => s.sales
  | .returns => s.returns

-- Codes are right-trimmed uppercase ASCII, the query is fixed to "A".
def matchesCode (exact : Bool) (cs : List Char) : Bool :=
  if exact then cs == ['A'] else cs.head? == some 'A'

def contribution (exact : Bool) (r : Row) : Int :=
  if matchesCode exact r.code then r.cents.getD 0 else 0

def scan (exact : Bool) : List Row → Int → Int
  | [], n => n
  | r :: rs, n => scan exact rs (n + contribution exact r)

def report (s : Session) (a : Area) (exact : Bool) : Int :=
  scan exact (selectArea s a) 0

theorem aggregate (exact : Bool) (xs : List Row) (n : Int) :
    scan exact xs n = n + (xs.map (contribution exact)).sum := by
  induction xs generalizing n with
  | nil => simp [scan]
  | cons r rs ih => simp [scan,ih,Int.add_assoc]

theorem nullAmount (e : Bool) (c : List Char) :
    contribution e ⟨c,none⟩ = 0 := by simp [contribution]

theorem emptyCode (e : Bool) (v : Option Int) :
    contribution e ⟨[],v⟩ = 0 := by cases e <;> rfl

theorem isolation (xs ys zs : List Row) (e : Bool) :
    report ⟨xs,ys⟩ .sales e = report ⟨xs,zs⟩ .sales e ∧
    report ⟨ys,xs⟩ .returns e = report ⟨zs,xs⟩ .returns e := ⟨rfl,rfl⟩

theorem prefixMode (v : Int) :
    contribution true ⟨['A','B'],some v⟩ = 0 ∧
    contribution false ⟨['A','B'],some v⟩ = v := by simp [contribution,matchesCode]

def emit : String := String.intercalate "\n" [
  "LPARAMETERS tlExact, tnArea",
  "LOCAL lnTotal",
  "IF tlExact",
  "    SET EXACT ON",
  "ELSE",
  "    SET EXACT OFF",
  "ENDIF",
  "SELECT (tnArea)",
  "lnTotal = 0",
  "SCAN",
  "    IF NOT ISNULL(amount) AND NOT EMPTY(code)",
  "        IF code = \"A\"",
  "            lnTotal = ROUND(amount * 100, 0) + lnTotal",
  "        ENDIF",
  "    ENDIF",
  "ENDSCAN",
  "RETURN lnTotal"]

end ML50.ExtendedIR.FoxPro
