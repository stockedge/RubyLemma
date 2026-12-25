import Lean
import Std.Data.HashMap
import Std.Data.HashSet
import LeanRuby.CoreToRuby.Core

/-!
Identifier mangling and fresh-name allocation for the Ruby-facing names produced by the
frontend, plus the set of Lean types that have a native Ruby representation (no ADT class is
generated for them).
-/

namespace LeanRuby.Frontend

open Lean
open Lean.Compiler.LCNF
open LeanRuby.CoreToRuby

private def encodeIdentChar (c : Char) : String :=
  if c.isAlphanum && c.toNat < 128 || c == '_' then
    String.singleton c
  else if c.toNat >= 128 then
    s!"u{String.ofList (Nat.toDigits 16 c.toNat)}"
  else
    "_"

def cleanIdentBase (n : Name) : String :=
  let clean := n.eraseMacroScopes
  let raw :=
    match clean with
    | .str _ s => s
    | _ => clean.toString
  let encoded := String.join (raw.toList.map encodeIdentChar)
  let base := if encoded.isEmpty then "v" else encoded
  if base.front.isDigit then s!"v_{base}" else base

def isAnonymousOrHygienic (n : Name) : Bool :=
  n.hasMacroScopes || n.isInternal || n == .anonymous ||
  let s := n.toString
  s.startsWith "_" || s == "[anonymous]" || (s.splitOn "._@.").length > 1

/-- Same result as `Core.freshName`, without materialising `used.size` candidates per call. -/
def freshNameIn (used : Std.HashSet String) (base : String) : String :=
  if !used.contains base then base
  else Id.run do
    let mut suffix := 2
    while used.contains s!"{base}_{suffix}" do
      suffix := suffix + 1
    return s!"{base}_{suffix}"

/-- Types with a native Ruby representation; no ADT class is generated for them. -/
def builtinAdtNames : List Name := [``Bool, ``List, ``Option, ``Unit, ``PUnit, ``Prod]

def isBuiltinAdtName (n : Name) : Bool := builtinAdtNames.contains n

/-- Insertion-ordered set: the emission order of ADTs must stay deterministic. -/
structure OrderedNameSet where
  order : Array Name := #[]
  members : Std.HashSet Name := {}

def OrderedNameSet.insert (set : OrderedNameSet) (n : Name) : OrderedNameSet :=
  if set.members.contains n then set
  else { order := set.order.push n, members := set.members.insert n }

end LeanRuby.Frontend
