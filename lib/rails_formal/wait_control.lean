namespace WaitCoverage.Control

inductive Cmd where
  | fault (name : Nat)
  | guarded (target resource : Nat) (timed : Bool) (handlers : List (Nat × Nat))
  | move (skip : Nat)
  | acquire (key : Nat)
  | release (key : Nat)
  | access (key : Nat)
  | join (target resource : Nat)
  | poll (target skip : Nat)
  | save (target slot : Nat) (timed : Bool)
  | copy (src dst : Nat)
  | branchSaved (slot skip : Nat)
  | joinSaved (slot : Nat) (resources : List Nat)

  | read (k r : Nat)
  | write (k r : Nat)
  | inc (r : Nat) (n : Int)
  | add (k : Nat) (n : Int)
  | branchMemory (k cmp : Nat) (rhs : Int) (skip : Nat)

structure Program where
  ops : List (List Cmd)
  mutexes : List Nat
  memory : List Int
  regCount : Nat
-- Missing, timed out, or a saved thread identifier.
abbrev Handles := List (Option (Option Nat))
abbrev State := List Nat × List (Option Nat) × Handles × List (Option Nat) × List Int × List (Option Int)

def initial (p : Program) (keys : Nat × Nat) : State :=
  (List.replicate p.ops.length 0, List.replicate keys.1 none, List.replicate keys.2 none,
   List.replicate p.ops.length none, p.memory, List.replicate p.regCount none)

inductive Outcome where
  | done
  | invalid
  | wait (owner key : Nat)
  | advance (next : State)

def execute (p : Program) (s : State) (i : Nat) : Outcome := Id.run do
  let some pc := s.1[i]? | return .invalid
  let some ops := p.ops[i]? | return .invalid
  let some cmd := ops[pc]? | return if pc == ops.length then .done else .invalid
  let advance := fun (skip : Nat) => s.1.set i (pc + 1 + skip)
  let handles := s.2.2.1
  let failures := s.2.2.2.1
  let (mem, regs) := s.2.2.2.2
  let failed := fun (name : Nat) =>
    Outcome.advance (s.1.set i ops.length,
      s.2.1.map (fun owner => if owner == some i then none else owner),
      handles, failures.set i (some name), mem, regs)
  let store := fun (slot : Nat) (value : Option Nat) =>
    if slot < handles.length then
      Outcome.advance (advance 0, s.2.1, handles.set slot (some value), failures, mem, regs)
    else Outcome.invalid
  let updateMemory := fun (newmem : List Int) (newregs : List (Option Int)) (skip : Nat) =>
    Outcome.advance (advance skip, s.2.1, handles, failures, newmem, newregs)
  let updateRegister := fun (newregs : List (Option Int)) =>
    Outcome.advance (advance 0, s.2.1, handles, failures, mem, newregs)
  match cmd with
  | .read k r =>
    let some value := mem[k]? | return .invalid
    if r < regs.length then return updateRegister (regs.set r (some value)) else return .invalid
  | .write k r =>
    let some (some value) := regs[r]? | return .invalid
    if k < mem.length then return updateMemory (mem.set k value) regs 0 else return .invalid
  | .inc r n =>
    let some (some value) := regs[r]? | return .invalid
    if r < regs.length then return updateRegister (regs.set r (some (value + n))) else return .invalid
  | .add k n =>
    let some value := mem[k]? | return .invalid
    return updateMemory (mem.set k (value + n)) regs 0
  | .branchMemory k cmp rhs skip =>
    let some value := mem[k]? | return .invalid
    let condition := match cmp with
      | 0 => decide (value == rhs)
      | 1 => decide (value != rhs)
      | 2 => decide (value < rhs)
      | 3 => decide (value <= rhs)
      | 4 => decide (value > rhs)
      | 5 => decide (value >= rhs)
      | _ => false
    if cmp > 5 then return .invalid
    return updateMemory mem regs (if condition then 0 else skip)
  | .fault name => return failed name
  | .guarded j k timed handlers =>
    let some target := p.ops[j]? | return .invalid
    let some atPC := s.1[j]? | return .invalid
    if !timed && atPC != target.length then return .wait j k
    let some name := failures[j]?.join | return .advance (advance 0, s.2)
    let some (_, skip) := handlers.find? (fun h => h.1 == name) | return .invalid
    return .advance (advance skip, s.2)
  | .save j slot timed =>
    if timed then
      if let some name := failures[j]?.join then return failed name
    let some target := p.ops[j]? | return .invalid
    let some atPC := s.1[j]? | return .invalid
    return store slot (if timed && atPC != target.length then none else some j)
  | .copy src dst =>
    let some (some value) := handles[src]? | return .invalid
    return store dst value
  | .branchSaved slot skip =>
    let some (some value) := handles[slot]? | return .invalid
    return .advance (advance (if value.isSome then 0 else skip), s.2)
  | .joinSaved slot resources =>
    let some (some (some j)) := handles[slot]? | return .invalid
    let some target := p.ops[j]? | return .invalid
    let some atPC := s.1[j]? | return .invalid
    let some k := resources[j]? | return .invalid
    if let some name := failures[j]?.join then return failed name
    return if atPC == target.length then .advance (advance 0, s.2) else .wait j k
  | .move n => return .advance (advance n, s.2)
  | .acquire k | .release k | .access k =>
    let some held := s.2.1[k]? | return .invalid
    match cmd, held with
    | .acquire _, none => return .advance (advance 0, s.2.1.set k (some i), s.2.2)
    | .acquire _, some j => return .wait j k
    | .release _, some j =>
      return if i == j then .advance (advance 0, s.2.1.set k none, s.2.2) else .invalid
    | .access _, some j =>
      return if i == j then .advance (advance 0, s.2) else .wait j k
    | .access _, none => return .advance (advance 0, s.2)
    | _, _ => return .invalid
  | .join j _ | .poll j _ =>
    if let some name := failures[j]?.join then return failed name
    let some target := p.ops[j]? | return .invalid
    let some atPC := s.1[j]? | return .invalid
    if atPC == target.length then return .advance (advance 0, s.2)
    match cmd with
    | .join _ k => return .wait j k
    | .poll _ n => return .advance (advance n, s.2)
    | _ => return .invalid

def step (p : Program) (s : State) (i : Nat) : Outcome :=
  match execute p s i with
  | .advance t =>
    if t.2.2.2.1[i]? == some none && t.1[i]? == (p.ops[i]?).map List.length then
      let owners := p.mutexes.foldl (fun held k =>
        if held[k]? == some (some i) then held.set k none else held) t.2.1
      .advance (t.1, owners, t.2.2)
    else .advance t
  | other => other

-- Project the actual transition independently of the proposed branch table.
def memoryEdge (p : Program) (s : State) (worker cell : Nat) : Option (Int × Nat) := do
  let value ← s.2.2.2.2.1[cell]?
  let .advance t := step p s worker | none
  let nextPC ← t.1[worker]?
  return (value,nextPC)

def waits (p : Program) (s : State) : Graph :=
  (List.range p.ops.length).filterMap fun i =>
    match step p s i with
    | .wait j k => some (i,j,k)
    | _ => none

inductive Reach (p : Program) (keys : Nat × Nat) : State → Prop where
  | start : Reach p keys (initial p keys)
  | advance {s t i} : Reach p keys s → i < p.ops.length → step p s i = .advance t → Reach p keys t

-- Each link points backwards into the already verified prefix.
def replayTree (p : Program) (seen : List State) : List State → List (Nat × Nat) → Bool
  | [], [] => true
  | t :: ts, (offset,i) :: links =>
    match seen[offset]? with
    | none => false
    | some s =>
      match step p s i with
      | .advance u => decide (i < p.ops.length) && decide (u ∈ [t]) && replayTree p (t :: seen) ts links
      | _ => false
  | _, _ => false

theorem replayTree_sound {p : Program} {keys : Nat × Nat} {seen states : List State}
    {links : List (Nat × Nat)} (prefixReach : ∀ s ∈ seen, Reach p keys s)
    (ok : replayTree p seen states links = true) : ∀ s ∈ states, Reach p keys s := by
  induction states generalizing seen links with
  | nil => simp
  | cons t ts ih =>
    cases links with
    | nil => simp [replayTree] at ok
    | cons link links =>
      obtain ⟨offset,i⟩ := link
      simp only [replayTree] at ok
      split at ok
      · contradiction
      next s found =>
        split at ok
        next u transition =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_singleton] at ok
          obtain ⟨⟨bound,eq⟩,rest⟩ := ok
          subst u
          have ht := Reach.advance (prefixReach s (List.mem_of_getElem? found)) bound transition
          have extended : ∀ v ∈ t :: seen, Reach p keys v := by
            intro v hv
            rcases List.mem_cons.mp hv with rfl | prev
            · exact ht
            · exact prefixReach v prev
          intro v hv
          rcases List.mem_cons.mp hv with rfl | prev
          · exact ht
          · exact ih extended rest v prev
        all_goals contradiction

def closed (p : Program) (states : List State) : Bool :=
  states.all fun s => (List.range p.ops.length).all fun i =>
    match step p s i with
    | .invalid => false
    | .advance t => decide (t ∈ states)
    | _ => true

theorem reachable_mem {p : Program} {keys : Nat × Nat} {states : List State}
    (start : initial p keys ∈ states) (ok : closed p states = true)
    {s : State} (h : Reach p keys s) : s ∈ states := by
  induction h with
  | start => exact start
  | advance prev bound eq ih =>
    have checked := List.all_eq_true.mp (List.all_eq_true.mp ok _ ih) _ (List.mem_range.mpr bound)
    simpa [eq] using checked

end WaitCoverage.Control
