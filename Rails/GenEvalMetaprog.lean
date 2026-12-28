import Std
namespace GenEvalMetaprog

abbrev ConstTable := String → Option Int

inductive EvalMode where
  | stringEval
  | blockEval
  deriving DecidableEq

def resolveConst (mode : EvalMode) (lexical target parent : ConstTable)
    (name : String) : Option Int :=
  match mode with
  | .stringEval =>
      match target name with
      | some v => some v
      | none => parent name
  | .blockEval => lexical name

theorem string_class_eval_uses_target_const
    (lexical target parent : ConstTable) (name : String) (v : Int)
    (h : target name = some v) :
    resolveConst .stringEval lexical target parent name = some v := by
  simp [resolveConst, h]

theorem string_class_eval_falls_back_to_parent
    (lexical target parent : ConstTable) (name : String) (v : Int)
    (ht : target name = none) (hp : parent name = some v) :
    resolveConst .stringEval lexical target parent name = some v := by
  simp [resolveConst, ht, hp]

theorem block_class_eval_uses_lexical_const
    (lexical target parent : ConstTable) (name : String) (v : Int)
    (h : lexical name = some v) :
    resolveConst .blockEval lexical target parent name = some v := by
  simp [resolveConst, h]

def sampleLexical : ConstTable :=
  fun s => if s = "K" then some 10 else none

def sampleTarget : ConstTable :=
  fun s => if s = "K" then some 100 else none

def sampleParent : ConstTable :=
  fun _ => none

theorem string_vs_block_scope_divergence_exists :
    ∃ (lexical target parent : ConstTable) (name : String),
      lexical name = some 10 ∧ target name = some 100 ∧
      resolveConst .stringEval lexical target parent name = some 100 ∧
      resolveConst .blockEval lexical target parent name = some 10 ∧
      (100 : Int) ≠ 10 := by
  refine ⟨sampleLexical, sampleTarget, sampleParent, "K", ?_⟩
  simp [sampleLexical, sampleTarget, resolveConst]

structure ExInfo where
  classTag : Nat
  msgOpaque : String

inductive RescueBody where
  | constInt (v : Int)
  | usesClassTagOnly (tag : Nat) (hit : Int) (miss : Int)

def evalRescueBody : RescueBody → ExInfo → Int
  | .constInt v, _ => v
  | .usesClassTagOnly tag hit miss, e =>
      if e.classTag = tag then hit else miss

theorem rescue_var_message_noninterference
    (b : RescueBody) (e1 e2 : ExInfo) (hTag : e1.classTag = e2.classTag) :
    evalRescueBody b e1 = evalRescueBody b e2 := by
  cases b with
  | constInt v => rfl
  | usesClassTagOnly tag hit miss =>
      simp [evalRescueBody, hTag]

inductive YarvIns where
  | loadArg
  | pushConst (c : Int)
  | optAdd
  | leave

def runYarv (x : Int) : List YarvIns → List Int → Option Int
  | [], s =>
      match s with
      | [v] => some v
      | _ => none
  | .loadArg :: rest, s => runYarv x rest (x :: s)
  | .pushConst c :: rest, s => runYarv x rest (c :: s)
  | .optAdd :: rest, s =>
      match s with
      | b :: a :: stack => runYarv x rest ((a + b) :: stack)
      | _ => none
  | .leave :: [], s =>
      match s with
      | [v] => some v
      | _ => none
  | .leave :: _, _ => none

def compileAddConst (k : Int) : List YarvIns :=
  [.loadArg, .pushConst k, .optAdd, .leave]

def evalAddWithResolved (x : Int) : Option Int → Option Int
  | some c => some (x + c)
  | none => none

theorem class_eval_method_correspondence
    (lexical target parent : ConstTable) (x k : Int)
    (h : target "K" = some k) :
    evalAddWithResolved x (resolveConst .stringEval lexical target parent "K") =
      runYarv x (compileAddConst k) [] := by
  simp [evalAddWithResolved, resolveConst, h, compileAddConst, runYarv]

end GenEvalMetaprog
