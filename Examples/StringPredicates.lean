import LeanRuby.CoreToRuby.Core

namespace Examples.StringPredicates

def startsWith (hay needle : String) : Bool :=
  LeanRuby.CoreToRuby.rubyStringStartsWith hay needle

def endsWith (hay needle : String) : Bool :=
  LeanRuby.CoreToRuby.rubyStringEndsWith hay needle

def contains (hay needle : String) : Bool :=
  LeanRuby.CoreToRuby.rubyStringContains hay needle

def optionStringListContains (values : List (Option String)) (needle : String) : Bool :=
  values.contains (some needle)

/-- Option-list string membership is equivalent to containing the requested `some` value. -/
theorem optionStringListContains_iff_mem (values : List (Option String)) (needle : String) :
    optionStringListContains values needle = true ↔ some needle ∈ values := by
  simp [optionStringListContains]

/-- The Core prefix operation agrees with Lean's standard String predicate for
every pair of strings. -/
theorem startsWith_standard (hay needle : String) :
    startsWith hay needle = hay.startsWith needle := rfl

/-- The Core suffix operation agrees with Lean's standard String predicate for
every pair of strings. -/
theorem endsWith_standard (hay needle : String) :
    endsWith hay needle = hay.endsWith needle := rfl

/-- The Core substring operation agrees with Lean's standard String predicate
for every pair of strings. -/
theorem contains_standard (hay needle : String) :
    contains hay needle = hay.contains needle := rfl

end Examples.StringPredicates
