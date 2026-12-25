import ML50.RoundTrip
open ML50 ML50.RoundTrip

#print axioms guard_complete
#print axioms guard_sound
#print axioms lean_roundtrip
#print axioms source_roundtrip
#print axioms preserve_forward
#print axioms preserve_reverse
#print axioms reject_prop_reference
#print axioms reject_nullable
#print axioms reject_division
#print axioms insufficient_fuel

#check guard_complete
#check guard_sound
#check lean_roundtrip
#check source_roundtrip
#check preserve_forward
#check preserve_reverse
#check reject_prop_reference
#check reject_nullable
#check reject_division
#check insufficient_fuel

def imported (text : String) : IO Term := do
  let some e := ingest (text.splitOn " ") | throw (IO.userError "invalid wire expression")
  let some t := liftTerm e | throw (IO.userError "unrepresentable term")
  return t

def value (p : SemanticProfile) (a : Args) (t : Term) : IO Int := do
  let .ok (.int n) := eval p 32 (env a) (lower t) | throw (IO.userError "non-success outcome")
  return n

def main (args : List String) : IO Unit := do
  IO.println (encode forward)
  if args.isEmpty then return
  let profiles := [rubyProfile, pythonProfile, tsProfile, jsProfile, cProfile, cppProfile,
    goProfile, rustProfile, javaProfile, csharpProfile, sqliteProfile, perlIntegerProfile,
    vbIntegerProfile, kotlinProfile, scalaProfile, fortranProfile, luaProfile,
    vbscriptProfile, assemblyProfile,
    { cProfile with id := "powershell_7_6_9_int32_add_mul" }]
  if args.length != profiles.length * 2 then throw (IO.userError "missing directions")
  let mut inputs := args
  for p in profiles do
    let f :: g :: tail := inputs | throw (IO.userError "missing source")
    inputs := tail
    let back ← imported f
    let src ← imported g
    if back != forward then throw (IO.userError "changed forward term")
    IO.println (p.id ++ ":" ++ encode src)
    for u in [:32] do
      for q in [:32] do
        match guardArgs (.int u) (.int q) with
        | .error .predicate => pure ()
        | .error _ => throw (IO.userError "unexpected rejection")
        | .ok a =>
          let x ← value p a forward
          let y ← value p a back
          let z ← value p a src
          IO.println (String.intercalate " " [toString u,toString q,toString x,toString y,toString z])
