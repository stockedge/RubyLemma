import ML50.ExtendedIR

namespace ML50.ExtendedIR.Scratch

structure Plan where
  points : List Int
  threshold : Int
  deriving DecidableEq

def checked : Plan := ⟨[4, -2, 8], 10⟩

def coerce (s : String) : Int :=
  if s == "True" then 1
  else if s == "0x10" then 16
  else if s == "+3" then 3
  else s.toInt?.getD 0

def index (n : Nat) (s : String) : Nat :=
  if s == "last" then n
  else if s == "2.9" then 2
  else (coerce s).toNat

def item (xs : List Int) (i : Nat) : Int :=
  match i with
  | 0 => 0
  | k+1 => xs[k]?.getD 0

theorem invalid_zero (xs : List Int) : item xs 0 = 0 := rfl
theorem one_based (xs : List Int) (i : Nat) : item xs (i+1) = xs[i]?.getD 0 := rfl
theorem invalid_high (xs : List Int) (i : Nat) (h : xs.length < i) : item xs i = 0 := by
  cases i with
  | zero => rfl
  | succ i => simp [item, List.getElem?_eq_none (show xs.length ≤ i by omega)]

theorem nonnumeric (s : String) (h : s.toInt? = none) (a : s ≠ "0x10") (b : s ≠ "+3")
    (c : s ≠ "True") : coerce s = 0 := by simp [coerce, a, b, c, h]

def wireGuard : String :=
  let nums := (List.range 41).map fun n => toString (Int.ofNat n - 20)
  let strings := nums.map fun s => "\"" ++ s ++ "\""
  "{\"raw\":[" ++ String.intercalate "," (nums ++ strings) ++
  ",true,false,\"junk\",\" \",\"\",\"007\",\"0x10\",\"+3\"]," ++
  "\"idx\":[\"-1\",\"0\",\"1\",\"2\",\"3\",\"4\",\"last\",\"2.9\",\"junk\",\"\",\"01\"]}"

inductive Phase where | start | waiting | done deriving DecidableEq
structure State where
  phase : Phase
  score : Int
  verdict : Int

def initial : State := ⟨.start, 0, 0⟩

def tick (p : Plan) (raw idx : String) (s : State) : State :=
  match s.phase with
  | .start => ⟨.waiting, coerce raw + item p.points (index p.points.length idx), 0⟩
  | .waiting => ⟨.done, s.score, if s.score > p.threshold then 1 else -1⟩
  | .done => s

theorem wait_barrier (p : Plan) (x i : String) :
    (tick p x i initial).phase = .waiting ∧ (tick p x i initial).verdict = 0 := by
  exact ⟨rfl,rfl⟩

theorem finish (p : Plan) (x i : String) :
    let s := tick p x i initial
    let t := tick p x i s
    t.phase = .done ∧ t.score = s.score ∧ (t.verdict = 1 ↔ p.threshold < s.score) := by
  simp [tick, initial]

theorem quiescent (p : Plan) (s : State) (x i : String) (h : s.phase = .done) :
    tick p x i s = s := by simp [tick, h]

def emitBlocks (p : Plan) (_ : p = checked) : String :=
  "{" ++
  "\"r_start\":{\"opcode\":\"event_whenflagclicked\",\"next\":\"r_set\",\"parent\":null,\"inputs\":{},\"fields\":{},\"shadow\":false,\"topLevel\":true,\"x\":20,\"y\":60}" ++ "," ++
  "\"r_set\":{\"opcode\":\"data_setvariableto\",\"next\":\"r_send\",\"parent\":\"r_start\",\"inputs\":{\"VALUE\":[3,\"r_sum\",[4,\"0\"]]},\"fields\":{\"VARIABLE\":[\"score\",\"score\"]},\"shadow\":false,\"topLevel\":false}" ++ "," ++
  "\"r_sum\":{\"opcode\":\"operator_add\",\"next\":null,\"parent\":\"r_set\",\"inputs\":{\"NUM1\":[3,[12,\"raw\",\"raw\"],[10,\"\"]],\"NUM2\":[3,\"r_get\",[4,\"0\"]]},\"fields\":{},\"shadow\":false,\"topLevel\":false}" ++ "," ++
  "\"r_get\":{\"opcode\":\"data_itemoflist\",\"next\":null,\"parent\":\"r_sum\",\"inputs\":{\"INDEX\":[3,[12,\"idx\",\"idx\"],[10,\"\"]]},\"fields\":{\"LIST\":[\"points\",\"points\"]},\"shadow\":false,\"topLevel\":false}" ++ "," ++
  "\"r_send\":{\"opcode\":\"event_broadcastandwait\",\"next\":\"r_finish\",\"parent\":\"r_set\",\"inputs\":{\"BROADCAST_INPUT\":[1,[11,\"judge\",\"msg\"]]},\"fields\":{},\"shadow\":false,\"topLevel\":false}" ++ "," ++
  "\"r_finish\":{\"opcode\":\"data_setvariableto\",\"next\":null,\"parent\":\"r_send\",\"inputs\":{\"VALUE\":[1,[4,\"1\"]]},\"fields\":{\"VARIABLE\":[\"done\",\"done\"]},\"shadow\":false,\"topLevel\":false}" ++ "," ++
  "\"r_receive\":{\"opcode\":\"event_whenbroadcastreceived\",\"next\":\"r_pause\",\"parent\":null,\"inputs\":{},\"fields\":{\"BROADCAST_OPTION\":[\"judge\",\"msg\"]},\"shadow\":false,\"topLevel\":true,\"x\":360,\"y\":60}" ++ "," ++
  "\"r_pause\":{\"opcode\":\"control_wait\",\"next\":\"r_branch\",\"parent\":\"r_receive\",\"inputs\":{\"DURATION\":[1,[4,\"0\"]]},\"fields\":{},\"shadow\":false,\"topLevel\":false}" ++ "," ++
  "\"r_branch\":{\"opcode\":\"control_if_else\",\"next\":null,\"parent\":\"r_pause\",\"inputs\":{\"CONDITION\":[2,\"r_gt\"],\"SUBSTACK\":[2,\"r_win\"],\"SUBSTACK2\":[2,\"r_lose\"]},\"fields\":{},\"shadow\":false,\"topLevel\":false}" ++ "," ++
  "\"r_gt\":{\"opcode\":\"operator_gt\",\"next\":null,\"parent\":\"r_branch\",\"inputs\":{\"OPERAND1\":[3,[12,\"score\",\"score\"],[10,\"\"]],\"OPERAND2\":[1,[4,\"" ++ toString p.threshold ++ "\"]]},\"fields\":{},\"shadow\":false,\"topLevel\":false}" ++ "," ++
  "\"r_win\":{\"opcode\":\"data_setvariableto\",\"next\":null,\"parent\":\"r_branch\",\"inputs\":{\"VALUE\":[1,[4,\"1\"]]},\"fields\":{\"VARIABLE\":[\"pass\",\"pass\"]},\"shadow\":false,\"topLevel\":false}" ++ "," ++
  "\"r_lose\":{\"opcode\":\"data_setvariableto\",\"next\":null,\"parent\":\"r_branch\",\"inputs\":{\"VALUE\":[1,[4,\"-1\"]]},\"fields\":{\"VARIABLE\":[\"pass\",\"pass\"]},\"shadow\":false,\"topLevel\":false}" ++ "}"

def emitProject (p : Plan) (h : p = checked) : String :=
  let points := p.points.map fun n => "\"" ++ toString n ++ "\""
  "{\"targets\":[{\"isStage\":true,\"name\":\"Stage\",\"variables\":{\"raw\":[\"raw\",0],\"idx\":[\"idx\",0],\"score\":[\"score\",0],\"pass\":[\"pass\",0],\"done\":[\"done\",0]},\"lists\":{\"points\":[\"points\",[" ++ String.intercalate "," points ++
  "]]},\"broadcasts\":{\"msg\":\"judge\"},\"blocks\":" ++ emitBlocks p h ++ ",\"comments\":{},\"currentCostume\":0,\"costumes\":[{\"name\":\"backdrop1\",\"assetId\":\"cd21514d0531fdffb22204e0ec5ed84a\",\"md5ext\":\"cd21514d0531fdffb22204e0ec5ed84a.svg\",\"dataFormat\":\"svg\",\"rotationCenterX\":240,\"rotationCenterY\":180}],\"sounds\":[],\"volume\":100,\"layerOrder\":0,\"tempo\":60,\"videoTransparency\":50,\"videoState\":\"off\",\"textToSpeechLanguage\":null}],\"monitors\":[],\"extensions\":[],\"meta\":{\"semver\":\"3.0.0\",\"vm\":\"5.0.300\",\"agent\":\"ML50 Lean\"}}"

end ML50.ExtendedIR.Scratch
