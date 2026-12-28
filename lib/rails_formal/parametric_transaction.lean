theorem runStartHead {s : State} {rest : List Op} {events : List (Nat × Op)}
    (ht : s.todo = [Op.startTx :: rest]) (hs : s.stale = none) (ho : s.owner = none) :
    run s ((0, .startTx) :: events) =
      run { s with todo := [rest], owner := some 0, pending := s.db } events := by
  simp [run, step, ht, hs, ho, guard, bind, Option.bind] <;> rfl

theorem runCommitHead {s : State} {rest : List Op} {events : List (Nat × Op)}
    (ht : s.todo = [Op.commit :: rest]) (hs : s.stale = none) (ho : s.owner = some 0)
    (hsave : s.saves = []) :
    run s ((0, .commit) :: events) =
      run { s with todo := [rest], owner := none, pending := [], db := s.pending } events := by
  simp [run, step, ht, hs, ho, hsave, guard, bind, Option.bind] <;> rfl

theorem runSaveHead {s : State} {rest : List Op} {events : List (Nat × Op)}
    (ht : s.todo = [Op.savepoint :: rest]) (hs : s.stale = none) (ho : s.owner = some 0) :
    run s ((0, .savepoint) :: events) =
      run { s with todo := [rest], saves := s.pending :: s.saves } events := by
  simp [run, step, ht, hs, ho, guard, bind, Option.bind] <;> rfl

theorem runReleaseHead {s : State} {rest : List Op} {events : List (Nat × Op)}
    {saved : List Int} {tail : List (List Int)}
    (ht : s.todo = [Op.release :: rest]) (hs : s.stale = none) (ho : s.owner = some 0)
    (hsave : s.saves = saved :: tail) :
    run s ((0, .release) :: events) =
      run { s with todo := [rest], saves := tail } events := by
  simp [run, step, ht, hs, ho, hsave, guard, bind, Option.bind] <;> rfl

theorem runAddHead (s : State) (k : Nat) (n : Int) (rest : List Op) (events : List (Nat × Op)) (v : Int)
    (ht : s.todo = [Op.dbAdd k n :: rest]) (ho : s.owner = some 0) (hs : s.stale = none)
    (hv : s.pending[k]? = some v) :
    run s ((0, .dbAdd k n) :: events) =
      run {s with todo := [rest], pending := s.pending.set k (v + n)} events := by
  have same : (Op.dbAdd k n == Op.dbAdd k n) = true := by
    change (k == k && n == n) = true
    simp
  simp [run, step, ht, ho, hs, hv, same, guard, bind, Option.bind]
