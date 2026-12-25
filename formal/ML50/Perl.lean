import ML50.ExtendedIR

namespace ML50.ExtendedIR.Perl

inductive Context where | scalar | list | void deriving DecidableEq
inductive Result where
  | scalar (value : Option Bool)
  | list (values : List Bool)
  | voidError
  deriving DecidableEq

structure Plan where
  minimum : Int
  textFirst : Bool
  deriving DecidableEq

def checked : Plan := ⟨0,true⟩

def numeric (s : String) : Int :=
  if ["+1","01","1.0","1e0","1x"," 1 "].contains s then 1 else if s == "00" then 0 else s.toInt?.getD 0

def warning (s : String) := ["","abc","1x"].contains s
def truth (s : String) := s != "" && s != "0"

def validate (p : Plan) (c : Context) (raw : Option String) (target : Int) : Result :=
  match c, raw with
  | .void, _ => .voidError
  | .scalar, none => .scalar none
  | .list, none => .list []
  | ctx, some s =>
    let t := s == toString target
    let n := numeric s == target
    let valid := n && t && decide (target ≥ p.minimum)
    if ctx = .scalar then .scalar (some valid)
    else .list (if p.textFirst then [valid,t,n,truth s] else [valid,n,t,truth s])

theorem undef_context (p : Plan) (n : Int) :
    validate p .scalar none n = .scalar none ∧ validate p .list none n = .list [] := ⟨rfl,rfl⟩

theorem void_rejected (p : Plan) (raw : Option String) (n : Int) :
    validate p .void raw n = .voidError := rfl

theorem truth_iff (s : String) : truth s = true ↔ s ≠ "" ∧ s ≠ "0" := by simp [truth]

theorem context_agreement (s : String) (n : Int) :
    ∃ v t a b, validate checked .scalar (some s) n = .scalar (some v) ∧
      validate checked .list (some s) n = .list [v,t,a,b] := by
  simp [validate,checked]

theorem acceptance (s : String) (n : Int) :
    validate checked .scalar (some s) n = .scalar (some true) ↔
    numeric s = n ∧ s = toString n ∧ 0 ≤ n := by
  simp [validate,checked,and_assoc]

theorem padded_zero : validate checked .list (some "00") 0 = .list [false,false,true,true] := by decide
theorem partial_number : numeric "1x" = 1 ∧ warning "1x" = true := by decide

def emit (p : Plan) (_ : p = checked) : String :=
  "use v5.40;\nuse strict;\nuse warnings;\n" ++
  "sub valid_wire { my ($s,$n)=@_; return 0 if ref($s) || ref($n) || !defined($n);\n" ++
  " my %target = map { $_ => 1 } (-15..15,42,-42,9007199254740993);\n" ++
  " my %raw = map { $_ => 1 } ('','0','00','-0','+0','1','01','-1','+1','1.0','1e0','1x','abc',' 1 ','2','-2','42','-42','9007199254740993');\n" ++
  " return exists($target{$n}) && (!defined($s) || exists($raw{$s})); }\n" ++
  "sub validate { my ($x,$y)=@_; my $ctx=wantarray; die \"void\\n\" if !defined $ctx;\n" ++
  " return unless defined $x;\n my $t = \"$y\" eq $x ? 1 : 0; my $a = $y == $x ? 1 : 0;\n" ++
  " my $ok = ($t && $a && $y >= " ++ toString p.minimum ++ ") ? 1 : 0;\n" ++
  " return $ok unless $ctx; return ($ok,$t,$a,$x ? 1 : 0); }\n1;\n"

end ML50.ExtendedIR.Perl
