import Std

namespace OpenNonStructMatcher

-- (a) Stateful counting matcher model.
-- The matcher carries a Nat call counter and accepts while state < limit.

def statefulCountStep (limit : Nat) (state : Nat) (_actual : Int) : Prod Bool Nat :=
  if state < limit then (true, state + 1) else (false, state)

def countingLimitOne : Nat -> Int -> Prod Bool Nat :=
  statefulCountStep 1

theorem stateful_matcher_not_idempotent_witness :
    (countingLimitOne 0 5).1 = true /\
    (countingLimitOne (countingLimitOne 0 5).2 5).1 = false /\
    ((countingLimitOne 0 5).1 !=
      (countingLimitOne (countingLimitOne 0 5).2 5).1) = true := by
  decide

-- (b) Pure closed satisfy block predicate over Int.

def evalSatisfy (p : Int -> Bool) (x : Int) : Bool :=
  p x

def intAbs (n : Int) : Int :=
  if n < 0 then -n else n

def intMod (a b : Int) : Int :=
  a % b

def negatedSatisfy (p : Int -> Bool) (x : Int) : Bool :=
  !(evalSatisfy p x)

def pureSatisfyPositiveEven (x : Int) : Bool :=
  decide (x > 0) && decide (x % 2 = 0)

theorem pure_satisfy_block_sound (p : Int -> Bool) (x : Int) :
    evalSatisfy p x = evalSatisfy p x /\
    evalSatisfy p x = p x /\
    negatedSatisfy p x = !(evalSatisfy p x) /\
    negatedSatisfy p x = !(p x) := by
  exact And.intro rfl (And.intro rfl (And.intro rfl rfl))

-- (c) Duck-typed respond_to? over a finite declared method set.

structure DuckReceiver where
  className : String
  methods : List String

def hasMethod (name : String) (methods : List String) : Bool :=
  methods.contains name

def respondsTo (receiver : DuckReceiver) (required : List String) : Bool :=
  required.all (fun name => hasMethod name receiver.methods)

theorem duck_typed_respond_to_sound
    (required available : List String) (nameA nameB : String) :
    (respondsTo { className := nameA, methods := available } required =
      respondsTo { className := nameB, methods := available } required) /\
    (respondsTo { className := nameA, methods := available } required = true <->
      required.all (fun name => hasMethod name available) = true) := by
  exact And.intro rfl Iff.rfl

-- (d) Bounded anchored ASCII character-class regex matchers.
-- Anchors are modeled by matching the whole list; plus requires non-empty.

def lowerAsciiChars : List Char :=
  ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l', 'm',
   'n', 'o', 'p', 'q', 'r', 's', 't', 'u', 'v', 'w', 'x', 'y', 'z']

def digitAsciiChars : List Char :=
  ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9']

def isLowerAsciiChar (c : Char) : Bool :=
  lowerAsciiChars.contains c

def isDigitAsciiChar (c : Char) : Bool :=
  digitAsciiChars.contains c

def matchAnchoredClass (cls : Char -> Bool) : List Char -> Bool
  | [] => false
  | c :: rest => cls c && rest.all cls

def regexAlphaPlus (s : String) : Bool :=
  matchAnchoredClass isLowerAsciiChar s.toList

def regexDigitPlus (s : String) : Bool :=
  matchAnchoredClass isDigitAsciiChar s.toList

theorem regex_charclass_matcher_sound :
    regexAlphaPlus "abc" = true /\
    regexAlphaPlus "" = false /\
    regexAlphaPlus "abZ" = false /\
    regexAlphaPlus "abc1" = false /\
    regexDigitPlus "12345" = true /\
    regexDigitPlus "" = false /\
    regexDigitPlus "12a" = false /\
    regexDigitPlus "1 2" = false := by
  decide

-- (e) Asymmetric match_when_negated / does_not_match? behavior.

structure AsymmetricMatcher where
  posMatches : Int -> Bool
  negMatches : Int -> Bool

def matchesWith (m : AsymmetricMatcher) (actual : Int) : Bool :=
  m.posMatches actual

def negatedMatchesWith (m : AsymmetricMatcher) (actual : Int) : Bool :=
  m.negMatches actual

def boundaryAsymmetricMatcher : AsymmetricMatcher :=
  { posMatches := fun x => decide (x > 10),
    negMatches := fun x => decide (x < 0) }

theorem asymmetric_negated_matcher_diverges_from_not :
    matchesWith boundaryAsymmetricMatcher 5 = false /\
    negatedMatchesWith boundaryAsymmetricMatcher 5 = false /\
    ((negatedMatchesWith boundaryAsymmetricMatcher 5) !=
      !(matchesWith boundaryAsymmetricMatcher 5)) = true := by
  decide

-- (f) Fail-closed open-world boundary for unmodeled I/O, RNG, time,
-- monkey patching, and arbitrary closures.

structure WorldFlags where
  io : Bool
  rng : Bool
  time : Bool
  monkeyPatch : Bool
  arbitraryClosure : Bool

inductive MatcherOp where
  | pureSatisfy (p : Int -> Bool)
  | statefulCount (limit : Nat) (state : Nat)
  | duckRespond (required : List String) (methods : List String)
  | regexAlphaPlus (s : String)
  | regexDigitPlus (s : String)
  | asymmetric (pos : Int -> Bool) (neg : Int -> Bool)
  | unmodeledIO
  | unmodeledRNG
  | unmodeledTime
  | monkeyPatch
  | arbitraryClosure

def flagsOpen (flags : WorldFlags) : Bool :=
  flags.io || flags.rng || flags.time || flags.monkeyPatch || flags.arbitraryClosure

def evalOpenWorld (flags : WorldFlags) (actual : Int) : MatcherOp -> Option Bool
  | .unmodeledIO => none
  | .unmodeledRNG => none
  | .unmodeledTime => none
  | .monkeyPatch => none
  | .arbitraryClosure => none
  | .pureSatisfy p =>
      if flagsOpen flags then none else some (evalSatisfy p actual)
  | .statefulCount limit state =>
      if flagsOpen flags then none else some (statefulCountStep limit state actual).1
  | .duckRespond required methods =>
      if flagsOpen flags then none
      else some (required.all (fun name => hasMethod name methods))
  | .regexAlphaPlus s =>
      if flagsOpen flags then none else some (regexAlphaPlus s)
  | .regexDigitPlus s =>
      if flagsOpen flags then none else some (regexDigitPlus s)
  | .asymmetric _ neg =>
      if flagsOpen flags then none else some (neg actual)

theorem arbitrary_closure_or_monkeypatch_fails_closed :
    evalOpenWorld { io := true, rng := false, time := false,
                    monkeyPatch := false, arbitraryClosure := false }
      5 (.pureSatisfy pureSatisfyPositiveEven) = none /\
    evalOpenWorld { io := false, rng := true, time := false,
                    monkeyPatch := false, arbitraryClosure := false }
      5 (.pureSatisfy pureSatisfyPositiveEven) = none /\
    evalOpenWorld { io := false, rng := false, time := true,
                    monkeyPatch := false, arbitraryClosure := false }
      5 (.pureSatisfy pureSatisfyPositiveEven) = none /\
    evalOpenWorld { io := false, rng := false, time := false,
                    monkeyPatch := true, arbitraryClosure := false }
      5 (.pureSatisfy pureSatisfyPositiveEven) = none /\
    evalOpenWorld { io := false, rng := false, time := false,
                    monkeyPatch := false, arbitraryClosure := true }
      5 (.pureSatisfy pureSatisfyPositiveEven) = none /\
    evalOpenWorld { io := false, rng := false, time := false,
                    monkeyPatch := false, arbitraryClosure := false }
      5 .unmodeledIO = none /\
    evalOpenWorld { io := false, rng := false, time := false,
                    monkeyPatch := false, arbitraryClosure := false }
      5 .unmodeledRNG = none /\
    evalOpenWorld { io := false, rng := false, time := false,
                    monkeyPatch := false, arbitraryClosure := false }
      5 .unmodeledTime = none /\
    evalOpenWorld { io := false, rng := false, time := false,
                    monkeyPatch := false, arbitraryClosure := false }
      5 .monkeyPatch = none /\
    evalOpenWorld { io := false, rng := false, time := false,
                    monkeyPatch := false, arbitraryClosure := false }
      5 .arbitraryClosure = none := by
  decide

end OpenNonStructMatcher
