namespace Rails.CrubyYarvSemantics

-- Stop immediately before the caller dispatches the argument.
abbrev ArgState := List YarvVal × (Nat → YarvVal)
def execArgument (code : List YarvInstr) : Nat → Nat → List YarvVal → (Nat → YarvVal) → Option ArgState
  | 0, pc, stack, env => if pc = code.length then some (stack,env) else none
  | fuel+1, pc, stack, env =>
    if pc = code.length then some (stack,env) else
    match code[pc]? with
    | none => none
    | some op =>
      match evalYarvStep op pc stack env with
      | .inl _ => none
      | .inr (next,s,l) => execArgument code fuel next s l

theorem execArgument_continuation (code : List YarvInstr) (fuel pc : Nat) (stack : List YarvVal)
    (env : Nat → YarvVal) (final : ArgState) (ok : execArgument code fuel pc stack env = some final) :
    ∃ used, used ≤ fuel ∧ ∀ (rest : List YarvInstr) (more : Nat),
      evalYarvLoop (more+used) (code ++ rest) pc stack env =
      evalYarvLoop more (code ++ rest) code.length final.1 final.2 := by
  induction fuel generalizing pc stack env with
  | zero =>
    rw [execArgument] at ok
    split at ok
    · subst pc
      cases ok
      exact ⟨0,by omega,fun _ _ => rfl⟩
    · contradiction
  | succ fuel ih =>
    rw [execArgument] at ok
    split at ok
    · subst pc
      cases ok
      exact ⟨0,by omega,fun _ _ => rfl⟩
    split at ok
    · contradiction
    rename_i op lookup
    split at ok
    · contradiction
    obtain ⟨used,le,run⟩ := ih _ _ _ ok
    refine ⟨used+1,by omega,?_⟩
    intro rest more
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp lookup
    rw [Nat.add_succ,evalYarvLoop,List.getElem?_append_left lt,lookup]
    simp_all only
end Rails.CrubyYarvSemantics
