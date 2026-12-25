import Lean

namespace LeanRuby

open Lean

/-- Axioms every Lean user may rely on; theorems depending on anything else are not certified. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def disallowedAxioms (decl : Name) : CoreM (List Name) := do
  return (← collectAxioms decl).toList.filter (fun axiomName => !standardAxioms.contains axiomName)

end LeanRuby
