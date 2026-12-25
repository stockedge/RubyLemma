namespace Rails.LookupRules

def lookup {α : Type} [BEq String] (table : List (String × α)) (key : String) : Option α :=
  match table.find? (fun row => row.1 == key) with
  | some row => some row.2
  | none => none

theorem lookup_hit {α : Type} [BEq String] [LawfulBEq String]
    (table : List (String × α)) (key : String) (value : α)
    (found : (key, value) ∈ table)
    (unique : ∀ other, (key, other) ∈ table → other = value) :
    lookup table key = some value := by
  induction table with
  | nil => cases found
  | cons row rest ih =>
    cases row with
    | mk k v =>
      simp [lookup, List.find?]
      by_cases hk : k == key
      · have : k = key := LawfulBEq.eq_of_beq hk
        subst this
        have : v = value := unique v (List.mem_cons_self)
        simp [this]
      · have not_head : (key, value) ≠ (k, v) := by
          intro eq
          cases eq
          simp at hk
        have mem_rest : (key, value) ∈ rest := (List.mem_cons.mp found).resolve_left not_head
        have unique_rest : ∀ other, (key, other) ∈ rest → other = value :=
          fun other mem => unique other (List.mem_cons_of_mem _ mem)
        simpa [lookup, List.find?, hk] using ih mem_rest unique_rest

theorem lookup_miss {α : Type} [BEq String] [LawfulBEq String]
    (table : List (String × α)) (key : String)
    (absent : ∀ value, (key, value) ∉ table) :
    lookup table key = none := by
  induction table with
  | nil => simp [lookup, List.find?]
  | cons row rest ih =>
    cases row with
    | mk k v =>
      have hk : ¬ k == key := by
        intro h
        have : k = key := LawfulBEq.eq_of_beq h
        subst this
        exact absent v List.mem_cons_self
      have absent_rest : ∀ value, (key, value) ∉ rest :=
        fun value mem => absent value (List.mem_cons_of_mem _ mem)
      simpa [lookup, List.find?, hk] using ih absent_rest

theorem mutated_output_differs {α : Type} [DecidableEq α]
    (value other : α) (changed : value ≠ other) :
    some value ≠ some other := by
  intro h
  exact changed (Option.some.inj h)

end Rails.LookupRules
