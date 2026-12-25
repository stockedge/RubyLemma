namespace Rails.ExtractionFaithfulness

def eqFaithful (expected observed : Int) : Bool :=
  expected == observed

theorem eq_faithful_iff (expected observed : Int) :
    eqFaithful expected observed = true ↔ expected = observed := by
  simp [eqFaithful]

theorem inverted_expected_unfaithful (expected observed : Int)
    (same : expected = observed) :
    eqFaithful (expected + 1) observed = false := by
  simp [eqFaithful, same]
  omega

def arrayEqFaithful (expected observed : List (Option String)) : Bool :=
  expected == observed

theorem array_eq_faithful_iff (expected observed : List (Option String)) :
    arrayEqFaithful expected observed = true ↔ expected = observed := by
  simp [arrayEqFaithful]

theorem mutated_array_unfaithful
    (expected observed : List (Option String))
    (same : expected = observed) (extra : Option String) :
    arrayEqFaithful (expected ++ [extra]) observed = false := by
  simp [arrayEqFaithful, same]

def eqMatcherFaithful (positive : Bool) (expected observed : Int) (passed : Bool) : Bool :=
  let agrees := expected == observed
  passed == (if positive then agrees else !agrees)

theorem positive_eq_faithful_iff (expected observed : Int) (passed : Bool) :
    eqMatcherFaithful true expected observed passed = true ↔
      (passed = true ↔ expected = observed) := by
  cases passed <;> simp [eqMatcherFaithful]

theorem negative_eq_faithful_iff (expected observed : Int) (passed : Bool) :
    eqMatcherFaithful false expected observed passed = true ↔
      (passed = true ↔ expected ≠ observed) := by
  cases passed <;> simp [eqMatcherFaithful]

theorem inverted_expected_fails_positive (expected observed : Int)
    (same : expected = observed) :
    eqMatcherFaithful true (expected + 1) observed true = false := by
  simp [eqMatcherFaithful, same]
  omega

theorem overwritten_expected_hides_counterexample (expected observed : Int)
    (differ : expected ≠ observed) :
    eqMatcherFaithful true observed observed true = true ∧
      eqMatcherFaithful true expected observed true = false := by
  simp [eqMatcherFaithful, differ]

/-- `unless` succeeds when the predicate is neither `nil` nor `false`. -/
def unlessTruthyPassed (observedNil observedFalse passed : Bool) : Bool :=
  passed == (!observedNil && !observedFalse)

theorem unless_truthy_faithful_iff (observedNil observedFalse passed : Bool) :
    unlessTruthyPassed observedNil observedFalse passed = true ↔
      passed = (!observedNil && !observedFalse) := by
  cases passed <;> cases observedNil <;> cases observedFalse <;> simp [unlessTruthyPassed]

theorem falsy_unless_unfaithful (passed : Bool) :
    unlessTruthyPassed false true passed = true ↔ passed = false := by
  cases passed <;> simp [unlessTruthyPassed]

theorem nil_unless_unfaithful (passed : Bool) :
    unlessTruthyPassed true false passed = true ↔ passed = false := by
  cases passed <;> simp [unlessTruthyPassed]

/-- Restricted source expectation: one integer argument and a Boolean `eq` literal. -/
structure LiteralEq where
  arg : Int
  expected : Bool
  positive : Bool
  deriving Repr, BEq, DecidableEq

structure ExtractedEq where
  arg : Int
  expected : Bool
  positive : Bool
  deriving Repr, BEq, DecidableEq

def extractLiteralEq (src : LiteralEq) : ExtractedEq :=
  { arg := src.arg, expected := src.expected, positive := src.positive }

theorem extract_preserves_expected (src : LiteralEq) :
    (extractLiteralEq src).expected = src.expected :=
  rfl

theorem extract_preserves_polarity (src : LiteralEq) :
    (extractLiteralEq src).positive = src.positive :=
  rfl

theorem extract_preserves_arg (src : LiteralEq) :
    (extractLiteralEq src).arg = src.arg :=
  rfl

def extractedPass (extracted : ExtractedEq) (observed : Bool) : Bool :=
  if extracted.positive then extracted.expected == observed
  else extracted.expected != observed

theorem extracted_pass_iff_source (src : LiteralEq) (observed : Bool) :
    extractedPass (extractLiteralEq src) observed = true ↔
      (if src.positive then src.expected = observed else src.expected ≠ observed) := by
  cases src with
  | mk arg expected positive =>
    cases positive <;> cases expected <;> cases observed <;> simp [extractedPass, extractLiteralEq]

def includeFaithful (elem : Int) (xs : List Int) (positive passed : Bool) : Bool :=
  let contains := xs.contains elem
  passed == (if positive then contains else !contains)

theorem include_faithful_iff (elem : Int) (xs : List Int) (positive passed : Bool) :
    includeFaithful elem xs positive passed = true ↔
      (passed = true ↔ if positive then elem ∈ xs else elem ∉ xs) := by
  cases passed <;> cases positive <;> simp [includeFaithful]

theorem missing_include_unfaithful (elem : Int) (xs : List Int)
    (missing : elem ∉ xs) :
    includeFaithful elem xs true true = false := by
  simp [includeFaithful, missing]

/-- Restricted contract: positive `include` requires every listed member; negative `include` requires none. -/
def allMembers (members xs : List Int) : Bool :=
  members.all fun m => xs.contains m

def anyMember (members xs : List Int) : Bool :=
  members.any fun m => xs.contains m

def multiIncludeFaithful (members xs : List Int) (positive passed : Bool) : Bool :=
  passed == (if positive then allMembers members xs else !anyMember members xs)

theorem multi_include_faithful_iff (members xs : List Int) (positive passed : Bool) :
    multiIncludeFaithful members xs positive passed = true ↔
      (passed = true ↔ if positive then allMembers members xs = true
        else anyMember members xs = false) := by
  cases passed <;> cases positive <;> simp [multiIncludeFaithful]

theorem missing_second_include_unfaithful :
    multiIncludeFaithful [2, 9] [1, 2, 4] true true = false := by
  decide

theorem partial_negative_include_unfaithful :
    multiIncludeFaithful [2, 9] [1, 2, 4] false true = false := by
  decide

/-- Restricted contract: Hash `include` checks keys, and symbol keys differ from string keys. -/
inductive HashKey where
  | symbol (name : String)
  | string (name : String)
  deriving DecidableEq, BEq, Repr

def hashHasKey (keys : List HashKey) (key : HashKey) : Bool :=
  keys.contains key

def hashIncludeFaithful (keys members : List HashKey) (positive passed : Bool) : Bool :=
  let holds := if positive then members.all (hashHasKey keys) else !(members.any (hashHasKey keys))
  passed == holds

theorem hash_include_faithful_iff (keys members : List HashKey) (positive passed : Bool) :
    hashIncludeFaithful keys members positive passed = true ↔
      (passed = true ↔ if positive then members.all (hashHasKey keys) = true
        else members.any (hashHasKey keys) = false) := by
  cases passed <;> cases positive <;> simp [hashIncludeFaithful]

theorem string_key_not_symbol_key :
    hashIncludeFaithful [HashKey.symbol "a"] [HashKey.string "a"] true true = false := by
  decide

theorem missing_hash_key_unfaithful :
    hashIncludeFaithful [HashKey.symbol "a", HashKey.symbol "b"]
      [HashKey.symbol "a", HashKey.symbol "c"] true true = false := by
  decide

/-- Restricted contract: Hash `include` of a key-value pair requires the key and the value. -/
structure HashEntry where
  key : HashKey
  value : Int
  deriving DecidableEq, BEq, Repr

def hashHasPair (entries : List HashEntry) (pair : HashEntry) : Bool :=
  entries.contains pair

def hashPairIncludeFaithful (entries pairs : List HashEntry) (positive passed : Bool) : Bool :=
  let holds := if positive then pairs.all (hashHasPair entries) else !(pairs.any (hashHasPair entries))
  passed == holds

theorem hash_pair_include_faithful_iff (entries pairs : List HashEntry) (positive passed : Bool) :
    hashPairIncludeFaithful entries pairs positive passed = true ↔
      (passed = true ↔ if positive then pairs.all (hashHasPair entries) = true
        else pairs.any (hashHasPair entries) = false) := by
  cases passed <;> cases positive <;> simp [hashPairIncludeFaithful]

theorem wrong_hash_pair_value_unfaithful :
    hashPairIncludeFaithful
      [{ key := HashKey.symbol "a", value := 1 }]
      [{ key := HashKey.symbol "a", value := 2 }]
      true true = false := by
  decide

/-- Restricted contract: `have_attributes` requires every named field and value. Extra fields stay allowed. -/
def haveAttributesFaithful (observed expected : List HashEntry) (positive passed : Bool) : Bool :=
  let holds := expected.all (hashHasPair observed)
  passed == (if positive then holds else !holds)

theorem have_attributes_faithful_iff (observed expected : List HashEntry) (positive passed : Bool) :
    haveAttributesFaithful observed expected positive passed = true ↔
      (passed = true ↔ if positive then expected.all (hashHasPair observed) = true
        else expected.all (hashHasPair observed) = false) := by
  cases passed <;> cases positive <;> simp [haveAttributesFaithful]

theorem wrong_attribute_unfaithful :
    haveAttributesFaithful
      [{ key := HashKey.symbol "n", value := 1 }, { key := HashKey.symbol "label", value := 0 }]
      [{ key := HashKey.symbol "n", value := 2 }]
      true true = false := by
  decide

theorem extra_attribute_keeps_match :
    haveAttributesFaithful
      [{ key := HashKey.symbol "n", value := 1 }, { key := HashKey.symbol "label", value := 0 }]
      [{ key := HashKey.symbol "n", value := 1 }]
      true true = true := by
  decide

/-- Restricted contract: Array `include` keeps symbol members distinct from string members. -/
def arrayIncludeFaithful (members observed : List HashKey) (positive passed : Bool) : Bool :=
  hashIncludeFaithful observed members positive passed

theorem array_include_faithful_iff (members observed : List HashKey) (positive passed : Bool) :
    arrayIncludeFaithful members observed positive passed = true ↔
      hashIncludeFaithful observed members positive passed = true :=
  Iff.rfl

theorem string_member_not_symbol_member :
    arrayIncludeFaithful [HashKey.string "ok"] [HashKey.symbol "ok"] true true = false := by
  decide

/-- Restricted contract: `eq` keeps symbol literals distinct from string literals. -/
def symbolEqFaithful (expected observed : HashKey) (positive passed : Bool) : Bool :=
  let agrees := decide (expected = observed)
  passed == (if positive then agrees else !agrees)

theorem symbol_eq_faithful_iff (expected observed : HashKey) (positive passed : Bool) :
    symbolEqFaithful expected observed positive passed = true ↔
      (passed = true ↔ if positive then expected = observed else expected ≠ observed) := by
  cases passed <;> cases positive <;> simp [symbolEqFaithful]

theorem string_eq_not_symbol_eq :
    symbolEqFaithful (HashKey.string "ok") (HashKey.symbol "ok") true true = false := by
  decide

/-- Restricted contract: `throw_symbol` keeps the thrown symbol distinct from a different symbol. -/
theorem thrown_symbol_faithful_iff (expected observed : HashKey) (positive passed : Bool) :
    symbolEqFaithful expected observed positive passed = true ↔
      (passed = true ↔ if positive then expected = observed else expected ≠ observed) :=
  symbol_eq_faithful_iff expected observed positive passed

theorem wrong_thrown_symbol_unfaithful :
    symbolEqFaithful (HashKey.symbol "done") (HashKey.symbol "other") true true = false := by
  decide

/-- Restricted contract: a table-driven sample keeps a symbol value distinct from a string. -/
def symbolSampleFaithful (expected observed : HashKey) : Bool :=
  decide (expected = observed)

theorem symbol_sample_faithful_iff (expected observed : HashKey) :
    symbolSampleFaithful expected observed = true ↔ expected = observed := by
  simp [symbolSampleFaithful]

theorem string_sample_not_symbol_sample :
    symbolSampleFaithful (HashKey.string "ok") (HashKey.symbol "ok") = false := by
  decide

/-- Restricted contract: an `unless` equality keeps a symbol observation distinct from a string. -/
def unlessSymbolFaithful (expected observed : HashKey) (passed : Bool) : Bool :=
  passed == decide (expected = observed)

theorem unless_symbol_faithful_iff (expected observed : HashKey) (passed : Bool) :
    unlessSymbolFaithful expected observed passed = true ↔
      (passed = true ↔ expected = observed) := by
  cases passed <;> simp [unlessSymbolFaithful]

theorem string_unless_not_symbol_unless :
    unlessSymbolFaithful (HashKey.string "ok") (HashKey.symbol "ok") true = false := by
  decide

def classFaithful (expectedClass observedClass : String) (positive passed : Bool) : Bool :=
  let agrees := expectedClass == observedClass
  passed == (if positive then agrees else !agrees)

theorem class_faithful_iff (expectedClass observedClass : String) (positive passed : Bool) :
    classFaithful expectedClass observedClass positive passed = true ↔
      (passed = true ↔ if positive then expectedClass = observedClass else expectedClass ≠ observedClass) := by
  cases passed <;> cases positive <;> simp [classFaithful]

theorem wrong_class_unfaithful (expectedClass observedClass : String)
    (differ : expectedClass ≠ observedClass) :
    classFaithful expectedClass observedClass true true = false := by
  simp [classFaithful, differ]

def startsWith (observed pref : List Int) : Bool :=
  observed.take pref.length == pref

def prefixFaithful (observed pref : List Int) (positive passed : Bool) : Bool :=
  let holds := startsWith observed pref
  passed == (if positive then holds else !holds)

theorem prefix_faithful_iff (observed pref : List Int) (positive passed : Bool) :
    prefixFaithful observed pref positive passed = true ↔
      (passed = true ↔ if positive then startsWith observed pref = true else startsWith observed pref = false) := by
  cases passed <;> cases positive <;> simp [prefixFaithful]

theorem missing_prefix_unfaithful (observed pref : List Int)
    (missing : startsWith observed pref = false) :
    prefixFaithful observed pref true true = false := by
  simp [prefixFaithful, missing]

def emptyFaithful (xs : List Int) (positive passed : Bool) : Bool :=
  let holds := xs.isEmpty
  passed == (if positive then holds else !holds)

theorem empty_faithful_iff (xs : List Int) (positive passed : Bool) :
    emptyFaithful xs positive passed = true ↔
      (passed = true ↔ if positive then xs = [] else xs ≠ []) := by
  cases passed <;> cases positive <;> cases xs <;> simp [emptyFaithful]

theorem nonempty_unfaithful (xs : List Int) (nonempty : xs ≠ []) :
    emptyFaithful xs true true = false := by
  cases xs with
  | nil => contradiction
  | cons _ _ => simp [emptyFaithful]

/-- Restricted contract: a literal pattern with no regex metacharacters is a substring check. -/
def substringMatch (observed pattern : List Int) : Bool :=
  startsWith observed pattern ||
    match observed with
    | [] => false
    | _ :: rest => substringMatch rest pattern

def matchFaithful (observed pattern : List Int) (positive passed : Bool) : Bool :=
  let holds := substringMatch observed pattern
  passed == (if positive then holds else !holds)

theorem match_faithful_iff (observed pattern : List Int) (positive passed : Bool) :
    matchFaithful observed pattern positive passed = true ↔
      (passed = true ↔ if positive then substringMatch observed pattern = true
        else substringMatch observed pattern = false) := by
  cases passed <;> cases positive <;> simp [matchFaithful]

theorem missing_match_unfaithful (observed pattern : List Int)
    (missing : substringMatch observed pattern = false) :
    matchFaithful observed pattern true true = false := by
  simp [matchFaithful, missing]

/-- Restricted contract: literal members match when both collections have the same counts. -/
def sameCounts (expected observed : List Int) : Bool :=
  expected.length == observed.length &&
    expected.all (fun x => expected.count x == observed.count x) &&
    observed.all (fun y => expected.count y == observed.count y)

def containExactlyFaithful (expected observed : List Int) (positive passed : Bool) : Bool :=
  let holds := sameCounts expected observed
  passed == (if positive then holds else !holds)

theorem contain_exactly_faithful_iff (expected observed : List Int) (positive passed : Bool) :
    containExactlyFaithful expected observed positive passed = true ↔
      (passed = true ↔ if positive then sameCounts expected observed = true
        else sameCounts expected observed = false) := by
  cases passed <;> cases positive <;> simp [containExactlyFaithful]

theorem extra_member_unfaithful (expected : List Int) (extra : Int) :
    containExactlyFaithful expected (expected ++ [extra]) true true = false := by
  simp [containExactlyFaithful, sameCounts]

/-- Restricted integer contract: `be_within(delta).of(center)` holds when the absolute difference is at most delta. -/
def withinFaithful (observed center delta : Int) (positive passed : Bool) : Bool :=
  let holds := decide ((observed - center).natAbs ≤ delta.natAbs)
  passed == (if positive then holds else !holds)

theorem be_within_faithful_iff (observed center delta : Int) (positive passed : Bool) :
    withinFaithful observed center delta positive passed = true ↔
      (passed = true ↔ if positive then (observed - center).natAbs ≤ delta.natAbs
        else ¬ (observed - center).natAbs ≤ delta.natAbs) := by
  cases passed <;> cases positive <;> simp [withinFaithful]

theorem outside_delta_unfaithful :
    withinFaithful 12 10 1 true true = false := by
  decide

theorem inside_delta_keeps_match :
    withinFaithful 11 10 1 true true = true := by
  decide

/-- Restricted integer contract: `be_within(percent).percent_of(center)` holds when the absolute difference scaled by 100 is at most `|center * percent|`. -/
def percentWithinHolds (observed center percent : Int) : Bool :=
  decide ((observed - center).natAbs * 100 ≤ center.natAbs * percent.natAbs)

theorem percent_within_faithful_iff (observed center percent : Int) :
    percentWithinHolds observed center percent = true ↔
      (observed - center).natAbs * 100 ≤ center.natAbs * percent.natAbs := by
  simp [percentWithinHolds]

theorem outside_percent_unfaithful :
    percentWithinHolds 20 10 10 = false := by
  decide

theorem inside_percent_keeps_match :
    percentWithinHolds 11 10 10 = true := by
  decide

/-- Restricted contract: `be_truthy` follows Ruby truthiness, so `1` passes and `false`/`nil` fail. -/
def beTruthyFaithful (truthy positive passed : Bool) : Bool :=
  passed == (if positive then truthy else !truthy)

theorem be_truthy_faithful_iff (truthy positive passed : Bool) :
    beTruthyFaithful truthy positive passed = true ↔
      (passed = true ↔ if positive then truthy = true else truthy = false) := by
  cases passed <;> cases positive <;> simp [beTruthyFaithful]

theorem false_not_truthy_unfaithful :
    beTruthyFaithful false true true = false := by
  decide

/-- Restricted contract: `be_nil` holds only for `nil`, not for `false`. -/
def beNilFaithful (isNil positive passed : Bool) : Bool :=
  passed == (if positive then isNil else !isNil)

theorem be_nil_faithful_iff (isNil positive passed : Bool) :
    beNilFaithful isNil positive passed = true ↔
      (passed = true ↔ if positive then isNil = true else isNil = false) := by
  cases passed <;> cases positive <;> simp [beNilFaithful]

theorem false_not_nil_unfaithful :
    beNilFaithful false true true = false := by
  decide

/-- Restricted integer contract: `change { n }.by(delta)` holds when after = before + delta. -/
def changeByFaithful (before after delta : Int) (positive passed : Bool) : Bool :=
  let holds := decide (after = before + delta)
  passed == (if positive then holds else !holds)

theorem change_by_faithful_iff (before after delta : Int) (positive passed : Bool) :
    changeByFaithful before after delta positive passed = true ↔
      (passed = true ↔ if positive then after = before + delta else after ≠ before + delta) := by
  cases passed <;> cases positive <;> simp [changeByFaithful]

theorem unchanged_by_unfaithful :
    changeByFaithful 0 0 1 true true = false := by
  decide

/-- Restricted integer contract: `change { n }.from(a).to(b)` holds when before = a and after = b. -/
def changeFromToHolds (before after fromVal toVal : Int) : Bool :=
  decide (before = fromVal) && decide (after = toVal)

def changeFromToFaithful (before after fromVal toVal : Int) (positive passed : Bool) : Bool :=
  let holds := changeFromToHolds before after fromVal toVal
  passed == (if positive then holds else !holds)

theorem change_from_to_faithful_iff (before after fromVal toVal : Int) (positive passed : Bool) :
    changeFromToFaithful before after fromVal toVal positive passed = true ↔
      passed = (if positive then changeFromToHolds before after fromVal toVal
        else !changeFromToHolds before after fromVal toVal) := by
  cases passed <;> cases positive <;> simp [changeFromToFaithful]

theorem wrong_to_unfaithful :
    changeFromToFaithful 0 2 0 1 true true = false := by
  decide

/-- Restricted contract: `.and` holds only when both integer `eq` sides hold. -/
def andEqHolds (observed left right : Int) : Bool :=
  decide (observed = left) && decide (observed = right)

def andEqFaithful (observed left right : Int) (positive passed : Bool) : Bool :=
  let holds := andEqHolds observed left right
  passed == (if positive then holds else !holds)

theorem and_eq_faithful_iff (observed left right : Int) (positive passed : Bool) :
    andEqFaithful observed left right positive passed = true ↔
      passed = (if positive then andEqHolds observed left right
        else !andEqHolds observed left right) := by
  cases passed <;> cases positive <;> simp [andEqFaithful]

theorem failing_and_side_unfaithful :
    andEqFaithful 1 1 2 true true = false := by
  decide

/-- Restricted contract: `.or` holds when either integer `eq` side holds. -/
def orEqHolds (observed left right : Int) : Bool :=
  decide (observed = left) || decide (observed = right)

def orEqFaithful (observed left right : Int) (positive passed : Bool) : Bool :=
  let holds := orEqHolds observed left right
  passed == (if positive then holds else !holds)

theorem or_eq_faithful_iff (observed left right : Int) (positive passed : Bool) :
    orEqFaithful observed left right positive passed = true ↔
      passed = (if positive then orEqHolds observed left right
        else !orEqHolds observed left right) := by
  cases passed <;> cases positive <;> simp [orEqFaithful]

theorem both_or_sides_unfaithful :
    orEqFaithful 1 2 3 true true = false := by
  decide

/-- Restricted contract: integer `be_odd` follows `n % 2 ≠ 0`. -/
def beOddHolds (n : Int) : Bool :=
  n % 2 != 0

/-- Candidate-generator contract: Ruby-style integer parity candidates use remainder 1 for odd values. -/
def generatedOddCandidateHolds (n : Int) : Bool :=
  decide (n % 2 = 1)

/-- Candidate-generator contract: even values have remainder 0. -/
def generatedEvenCandidateHolds (n : Int) : Bool :=
  decide (n % 2 = 0)

theorem generated_odd_candidate_matches_be_odd (n : Int) :
    generatedOddCandidateHolds n = beOddHolds n := by
  unfold generatedOddCandidateHolds beOddHolds
  have hnonneg : 0 ≤ n % 2 := Int.emod_nonneg n (by omega)
  have hlt : n % 2 < 2 := Int.emod_lt_of_pos n (by omega)
  have hrem : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hrem with hrem | hrem <;> simp [hrem]

theorem generated_even_candidate_matches_complement_of_be_odd (n : Int) :
    generatedEvenCandidateHolds n = !(beOddHolds n) := by
  unfold generatedEvenCandidateHolds beOddHolds
  have hnonneg : 0 ≤ n % 2 := Int.emod_nonneg n (by omega)
  have hlt : n % 2 < 2 := Int.emod_lt_of_pos n (by omega)
  have hrem : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hrem with hrem | hrem <;> simp [hrem]

def beOddFaithful (n : Int) (positive passed : Bool) : Bool :=
  let holds := beOddHolds n
  passed == (if positive then holds else !holds)

theorem be_odd_faithful_iff (n : Int) (positive passed : Bool) :
    beOddFaithful n positive passed = true ↔
      passed = (if positive then beOddHolds n else !beOddHolds n) := by
  cases passed <;> cases positive <;> simp [beOddFaithful]

theorem even_as_odd_unfaithful :
    beOddFaithful 2 true true = false := by
  decide

/-- Restricted contract: `all(be_odd)` holds only when every integer member is odd. -/
def allOddHolds : List Int → Bool
  | [] => true
  | n :: rest => beOddHolds n && allOddHolds rest

def allOddFaithful (xs : List Int) (positive passed : Bool) : Bool :=
  let holds := allOddHolds xs
  passed == (if positive then holds else !holds)

theorem all_odd_faithful_iff (xs : List Int) (positive passed : Bool) :
    allOddFaithful xs positive passed = true ↔
      passed = (if positive then allOddHolds xs else !allOddHolds xs) := by
  cases passed <;> cases positive <;> simp [allOddFaithful]

theorem even_member_all_unfaithful :
    allOddFaithful [1, 2] true true = false := by
  decide

/-- Restricted contract: inclusive integer `be_between(min, max)`. -/
def betweenHolds (n min max : Int) : Bool :=
  decide (min ≤ n) && decide (n ≤ max)

def betweenFaithful (n min max : Int) (positive passed : Bool) : Bool :=
  let holds := betweenHolds n min max
  passed == (if positive then holds else !holds)

theorem be_between_faithful_iff (n min max : Int) (positive passed : Bool) :
    betweenFaithful n min max positive passed = true ↔
      passed = (if positive then betweenHolds n min max else !betweenHolds n min max) := by
  cases passed <;> cases positive <;> simp [betweenFaithful]

theorem outside_between_unfaithful :
    betweenFaithful 4 1 3 true true = false := by
  decide

/-- Restricted contract: integer range `cover`. Exclusive end rejects the last value. -/
def coverHolds (lo hi x : Int) (exclusive : Bool) : Bool :=
  decide (lo ≤ x) && (if exclusive then decide (x < hi) else decide (x ≤ hi))

def coverFaithful (lo hi x : Int) (exclusive positive passed : Bool) : Bool :=
  let holds := coverHolds lo hi x exclusive
  passed == (if positive then holds else !holds)

theorem cover_faithful_iff (lo hi x : Int) (exclusive positive passed : Bool) :
    coverFaithful lo hi x exclusive positive passed = true ↔
      passed = (if positive then coverHolds lo hi x exclusive
        else !coverHolds lo hi x exclusive) := by
  cases passed <;> cases positive <;> simp [coverFaithful]

theorem uncovered_integer_unfaithful :
    coverFaithful 1 3 4 false true true = false := by
  decide

theorem exclusive_end_unfaithful :
    coverFaithful 1 3 3 true true true = false := by
  decide

/-- Restricted contract: integer `>` comparison. -/
def greaterHolds (observed expected : Int) : Bool :=
  decide (observed > expected)

def greaterFaithful (observed expected : Int) (positive passed : Bool) : Bool :=
  let holds := greaterHolds observed expected
  passed == (if positive then holds else !holds)

theorem greater_than_faithful_iff (observed expected : Int) (positive passed : Bool) :
    greaterFaithful observed expected positive passed = true ↔
      passed = (if positive then greaterHolds observed expected
        else !greaterHolds observed expected) := by
  cases passed <;> cases positive <;> simp [greaterFaithful]

theorem smaller_greater_unfaithful :
    greaterFaithful 1 3 true true = false := by
  decide

/-- Restricted contract: Hash `have_key` keeps symbol keys distinct from string keys. -/
def symbolKeyHolds (keys : List String) (name : String) : Bool :=
  keys.contains name

theorem missing_symbol_key_unfaithful :
    symbolKeyHolds ["a"] "b" = false := by
  decide

theorem present_symbol_key_holds :
    symbolKeyHolds ["a"] "a" = true := by
  decide

/-- Restricted contract: Hash `have_value` holds only when the expected value is present. -/
def hashValueHolds (values : List Int) (expected : Int) : Bool :=
  values.contains expected

theorem missing_hash_value_unfaithful :
    hashValueHolds [1] 2 = false := by
  decide

theorem present_hash_value_holds :
    hashValueHolds [1] 1 = true := by
  decide

/-- Restricted contract: array `have_attributes(size: n)` follows list length. -/
def arraySizeHolds (xs : List Int) (expected : Nat) : Bool :=
  xs.length == expected

theorem wrong_array_size_unfaithful :
    arraySizeHolds [1, 2] 3 = false := by
  decide

theorem matching_array_size_holds :
    arraySizeHolds [1, 2] 2 = true := by
  decide

/-- Restricted contract: integer `be ==` follows equality. -/
def beEqHolds (observed expected : Int) : Bool :=
  observed == expected

theorem be_eq_faithful_iff (observed expected : Int) :
    beEqHolds observed expected = true ↔ observed = expected := by
  simp [beEqHolds]

theorem wrong_be_eq_unfaithful :
    beEqHolds 1 2 = false := by
  decide

/-- Restricted contract: exact instance class follows name equality. -/
def exactClassHolds (observedClass expectedClass : String) : Bool :=
  observedClass == expectedClass

theorem exact_instance_faithful_iff (observedClass expectedClass : String) :
    exactClassHolds observedClass expectedClass = true ↔ observedClass = expectedClass := by
  simp [exactClassHolds]

theorem wrong_exact_instance_unfaithful :
    exactClassHolds "String" "Integer" = false := by
  decide

/-- Restricted contract: kind checks follow class-name membership, not exact instance. -/
def kindClassHolds (observedIsA : Bool) : Bool :=
  observedIsA

theorem kind_class_faithful_iff (observedIsA : Bool) :
    kindClassHolds observedIsA = true ↔ observedIsA = true := by
  cases observedIsA <;> simp [kindClassHolds]

theorem missing_kind_unfaithful :
    kindClassHolds false = false := by
  decide

/-- Restricted contract: `yield_control` holds only when the observed yield count is positive. -/
def yieldControlHolds (count : Nat) : Bool :=
  count > 0

theorem yield_control_faithful_iff (count : Nat) :
    yieldControlHolds count = true ↔ count > 0 := by
  simp [yieldControlHolds]

theorem missing_yield_unfaithful :
    yieldControlHolds 0 = false := by
  decide

/-- Restricted contract: `yield_with_args` holds only when the observed args equal the expected args. -/
def yieldArgsHolds (expected observed : List Int) : Bool :=
  expected == observed

theorem yield_args_faithful_iff (expected observed : List Int) :
    yieldArgsHolds expected observed = true ↔ expected = observed := by
  simp [yieldArgsHolds]

theorem wrong_yield_args_unfaithful :
    yieldArgsHolds [1] [2] = false := by
  decide

/-- Restricted contract: `output(...).to_stdout` holds only when the captured text equals the expected text. -/
def stdoutHolds (expected observed : String) : Bool :=
  expected == observed

theorem stdout_faithful_iff (expected observed : String) :
    stdoutHolds expected observed = true ↔ expected = observed := by
  simp [stdoutHolds]

theorem wrong_stdout_unfaithful :
    stdoutHolds "hi" "no" = false := by
  decide

/-- Restricted contract: `output(...).to_stderr` holds only when the captured text equals the expected text. -/
theorem stderr_faithful_iff (expected observed : String) :
    stdoutHolds expected observed = true ↔ expected = observed :=
  stdout_faithful_iff expected observed

theorem wrong_stderr_unfaithful :
    stdoutHolds "hi" "no" = false := by
  decide

/-- Restricted contract: `yield_control.once` holds only when the observed yield count is 1. -/
def yieldOnceHolds (count : Nat) : Bool :=
  count == 1

theorem yield_once_faithful_iff (count : Nat) :
    yieldOnceHolds count = true ↔ count = 1 := by
  simp [yieldOnceHolds]

theorem two_yields_unfaithful :
    yieldOnceHolds 2 = false := by
  decide

/-- Restricted contract: `raise_error(Class, message)` holds only when both the class name and message match. -/
def raiseMessageHolds (expectedClass observedClass expectedMsg observedMsg : String) : Bool :=
  (expectedClass == observedClass) && (expectedMsg == observedMsg)

theorem raise_message_faithful_iff
    (expectedClass observedClass expectedMsg observedMsg : String) :
    raiseMessageHolds expectedClass observedClass expectedMsg observedMsg = true ↔
      expectedClass = observedClass ∧ expectedMsg = observedMsg := by
  simp [raiseMessageHolds, Bool.and_eq_true, beq_iff_eq]

theorem wrong_raise_message_unfaithful :
    raiseMessageHolds "ArgumentError" "ArgumentError" "bad" "no" = false := by
  decide

/--
Restricted Minitest/custom-helper contract: named expected exception classes
are exact runtime class names, and a literal regex fragment is matched as a
substring. Ruby subclass matching and arbitrary regex syntax are outside this
model and must remain unsupported unless separately verified.
-/
def charListStartsWith : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | expected :: expectedTail, observed :: observedTail =>
      expected == observed && charListStartsWith expectedTail observedTail

def charListContains (needle : List Char) : List Char → Bool
  | [] => needle.isEmpty
  | observed@(_ :: tail) => charListStartsWith needle observed || charListContains needle tail

def messageFragmentMatches (message fragment : String) : Bool :=
  charListContains fragment.toList message.toList

def assertRaisesHolds (expectedClasses : List String) (messageFragment observedClass observedMessage : String)
    (passed : Bool) : Bool :=
  passed == (expectedClasses.contains observedClass && messageFragmentMatches observedMessage messageFragment)

theorem assert_raises_message_faithful_iff
    (expectedClasses : List String) (messageFragment observedClass observedMessage : String) (passed : Bool) :
    assertRaisesHolds expectedClasses messageFragment observedClass observedMessage passed = true ↔
      passed = (expectedClasses.contains observedClass && messageFragmentMatches observedMessage messageFragment) := by
  simp [assertRaisesHolds]

theorem unlisted_assert_raises_class_unfaithful :
    assertRaisesHolds ["ArgumentError"] "expected failure" "RuntimeError"
      "expected failure from runtime" true = false := by
  decide

theorem wrong_assert_raises_message_unfaithful :
    assertRaisesHolds ["RuntimeError"] "expected failure" "RuntimeError"
      "different failure from runtime" true = false := by
  decide

/-- Restricted integer contract: `change { n }.by_at_least(delta)` holds when after - before ≥ delta. -/
def changeAtLeastHolds (before after delta : Int) : Bool :=
  decide (after - before ≥ delta)

theorem change_at_least_faithful_iff (before after delta : Int) :
    changeAtLeastHolds before after delta = true ↔ after - before ≥ delta := by
  simp [changeAtLeastHolds]

theorem unchanged_at_least_unfaithful :
    changeAtLeastHolds 0 0 1 = false := by
  decide

/-- Restricted contract: `yield_control.twice` holds only when the observed yield count is 2. -/
def yieldTwiceHolds (count : Nat) : Bool :=
  count == 2

theorem yield_twice_faithful_iff (count : Nat) :
    yieldTwiceHolds count = true ↔ count = 2 := by
  simp [yieldTwiceHolds]

theorem one_yield_unfaithful_for_twice :
    yieldTwiceHolds 1 = false := by
  decide

/-- Restricted contract: `yield_control.at_least(n)` holds when the observed count is at least n. -/
def yieldAtLeastHolds (count expected : Nat) : Bool :=
  decide (count ≥ expected)

theorem yield_at_least_faithful_iff (count expected : Nat) :
    yieldAtLeastHolds count expected = true ↔ count ≥ expected := by
  simp [yieldAtLeastHolds]

theorem missing_at_least_unfaithful :
    yieldAtLeastHolds 0 1 = false := by
  decide

/-- Restricted contract: `yield_control.at_most(n)` holds when the observed count is at most n. -/
def yieldAtMostHolds (count expected : Nat) : Bool :=
  decide (count ≤ expected)

theorem yield_at_most_faithful_iff (count expected : Nat) :
    yieldAtMostHolds count expected = true ↔ count ≤ expected := by
  simp [yieldAtMostHolds]

theorem extra_at_most_unfaithful :
    yieldAtMostHolds 2 1 = false := by
  decide

/-- Restricted integer contract: `change { n }.by_at_most(delta)` holds when after - before ≤ delta. -/
def changeAtMostHolds (before after delta : Int) : Bool :=
  decide (after - before ≤ delta)

theorem change_at_most_faithful_iff (before after delta : Int) :
    changeAtMostHolds before after delta = true ↔ after - before ≤ delta := by
  simp [changeAtMostHolds]

theorem excess_at_most_unfaithful :
    changeAtMostHolds 0 2 1 = false := by
  decide

theorem signed_decrease_at_most_holds :
    changeAtMostHolds 0 (-2) 1 = true := by
  decide

/-- Restricted integer contract: `change { n }.to(v)` holds when after = v and the value changed. -/
def changeToHolds (before after expected : Int) : Bool :=
  decide (after = expected) && decide (before ≠ after)

theorem change_to_faithful_iff (before after expected : Int) :
    changeToHolds before after expected = true ↔ after = expected ∧ before ≠ after := by
  simp [changeToHolds, Bool.and_eq_true, decide_eq_true_eq]

theorem unchanged_to_unfaithful :
    changeToHolds 1 1 1 = false := by
  decide

/-- Restricted integer contract: `change { n }.from(v)` holds when before = v and the value changed. -/
def changeFromHolds (before after expected : Int) : Bool :=
  decide (before = expected) && decide (before ≠ after)

theorem change_from_faithful_iff (before after expected : Int) :
    changeFromHolds before after expected = true ↔ before = expected ∧ before ≠ after := by
  simp [changeFromHolds, Bool.and_eq_true, decide_eq_true_eq]

theorem wrong_from_unfaithful :
    changeFromHolds 1 2 0 = false := by
  decide

/-- Restricted integer contract: exclusive `be_between(min, max)` holds only for min < value < max. -/
def exclusiveBetweenHolds (observed min max : Int) : Bool :=
  decide (min < observed) && decide (observed < max)

theorem exclusive_between_faithful_iff (observed min max : Int) :
    exclusiveBetweenHolds observed min max = true ↔ min < observed ∧ observed < max := by
  simp [exclusiveBetweenHolds, Bool.and_eq_true, decide_eq_true_eq]

theorem exclusive_endpoint_unfaithful :
    exclusiveBetweenHolds 1 1 3 = false := by
  decide

/-- Restricted contract: string `match` holds when the observed text contains the expected substring. -/
def charsContain : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, y :: ys =>
      ((y :: ys).isPrefixOf (x :: xs)) || charsContain xs (y :: ys)

def stringMatchHolds (observed expected : String) : Bool :=
  charsContain observed.toList expected.toList

theorem string_match_faithful_iff (observed expected : String) :
    stringMatchHolds observed expected = true ↔ charsContain observed.toList expected.toList = true := by
  simp [stringMatchHolds]

theorem missing_substring_unfaithful :
    stringMatchHolds "abc" "z" = false := by
  decide

theorem present_substring_holds :
    stringMatchHolds "abc" "b" = true := by
  decide

/-- Restricted contract: `yield_control.exactly(n)` holds only when the observed yield count equals n. -/
def yieldExactlyHolds (count expected : Nat) : Bool :=
  count == expected

theorem yield_exactly_faithful_iff (count expected : Nat) :
    yieldExactlyHolds count expected = true ↔ count = expected := by
  simp [yieldExactlyHolds]

theorem two_yields_unfaithful_for_exactly :
    yieldExactlyHolds 2 1 = false := by
  decide

/-- Restricted integer contract: `include(be_odd)` holds when some collection member is odd. -/
def includeOddHolds : List Int → Bool
  | [] => false
  | x :: xs => beOddHolds x || includeOddHolds xs

theorem include_odd_nil : includeOddHolds [] = false :=
  rfl

theorem include_odd_cons (x : Int) (xs : List Int) :
    includeOddHolds (x :: xs) = true ↔ beOddHolds x = true ∨ includeOddHolds xs = true := by
  simp [includeOddHolds, Bool.or_eq_true]

theorem no_odd_member_unfaithful :
    includeOddHolds [2, 4] = false := by
  decide

theorem odd_member_holds :
    includeOddHolds [1, 2] = true := by
  decide

/-- Restricted integer contract: `have_attributes(size: eq(n))` holds only when the observed size equals n. -/
def attrEqHolds (observed expected : Int) : Bool :=
  observed == expected

theorem attr_eq_faithful_iff (observed expected : Int) :
    attrEqHolds observed expected = true ↔ observed = expected := by
  simp [attrEqHolds]

theorem wrong_attr_eq_unfaithful :
    attrEqHolds 2 3 = false := by
  decide

/-- Restricted integer contract: `be_positive` holds only for integers greater than 0. -/
def bePositiveHolds (n : Int) : Bool :=
  decide (n > 0)

theorem be_positive_faithful_iff (n : Int) :
    bePositiveHolds n = true ↔ n > 0 := by
  simp [bePositiveHolds]

theorem zero_not_positive_unfaithful :
    bePositiveHolds 0 = false := by
  decide

/-- Restricted integer contract: `be_zero` holds only for 0. -/
def beZeroHolds (n : Int) : Bool :=
  n == 0

theorem be_zero_faithful_iff (n : Int) :
    beZeroHolds n = true ↔ n = 0 := by
  simp [beZeroHolds]

theorem one_not_zero_unfaithful :
    beZeroHolds 1 = false := by
  decide

/-- Restricted contract: a literal integer `eq` keeps the expected literal. -/
theorem literal_eq_keeps_expected (expected observed : Int) :
    eqFaithful expected observed = true ↔ expected = observed :=
  eq_faithful_iff expected observed

theorem rewritten_literal_eq_unfaithful :
    eqFaithful 2 1 = false := by
  decide

/-- Restricted contract: `a_kind_of(Integer)` holds when the observed value is an integer. -/
def integerKindHolds (isInteger : Bool) : Bool :=
  isInteger

theorem integer_kind_faithful_iff (isInteger : Bool) :
    integerKindHolds isInteger = true ↔ isInteger = true := by
  cases isInteger <;> simp [integerKindHolds]

theorem string_not_integer_kind_unfaithful :
    integerKindHolds false = false := by
  decide

/-- Restricted contract: `contain_exactly(be_odd, be_even)` holds when one member is odd and one is even. -/
def containOddEvenHolds (xs : List Int) : Bool :=
  xs.length == 2 && includeOddHolds xs && xs.any (fun x => beOddHolds x == false)

theorem contain_odd_even_pair_holds :
    containOddEvenHolds [1, 2] = true := by
  decide

theorem two_odds_unfaithful_for_odd_even :
    containOddEvenHolds [1, 3] = false := by
  decide

/-- Restricted contract: `contain_exactly(be_odd, be_positive)` holds only when the two members can be assigned to the two matchers. One member cannot satisfy both matchers. -/
def containOddPositiveHolds (xs : List Int) : Bool :=
  match xs with
  | [a, b] => (decide (a % 2 ≠ 0) && decide (b > 0)) || (decide (b % 2 ≠ 0) && decide (a > 0))
  | _ => false

theorem contain_odd_positive_pair_holds :
    containOddPositiveHolds [1, 2] = true := by
  decide

theorem contain_odd_positive_reversed_holds :
    containOddPositiveHolds [2, 1] = true := by
  decide

theorem contain_odd_positive_same_holds :
    containOddPositiveHolds [1, 1] = true := by
  decide

theorem contain_odd_positive_negative_odd_holds :
    containOddPositiveHolds [-1, 2] = true := by
  decide

theorem unassigned_odd_positive_unfaithful :
    containOddPositiveHolds [1, -2] = false := by
  decide

theorem two_evens_unfaithful_for_odd_positive :
    containOddPositiveHolds [2, 2] = false := by
  decide

theorem extra_member_unfaithful_for_odd_positive :
    containOddPositiveHolds [1, 2, 3] = false := by
  decide

/-- Restricted contract: `contain_exactly(lit, be_even)` holds when one member is `lit` and the other is even. -/
def containLiteralEvenHolds (lit : Int) (xs : List Int) : Bool :=
  match xs with
  | [a, b] => (a == lit && decide (b % 2 = 0)) || (b == lit && decide (a % 2 = 0))
  | _ => false

theorem contain_literal_even_pair_holds :
    containLiteralEvenHolds 1 [1, 2] = true := by
  decide

theorem contain_literal_even_reversed_holds :
    containLiteralEvenHolds 1 [2, 1] = true := by
  decide

theorem odd_other_unfaithful_for_literal_even :
    containLiteralEvenHolds 1 [1, 3] = false := by
  decide

theorem missing_literal_unfaithful_for_literal_even :
    containLiteralEvenHolds 1 [2, 2] = false := by
  decide

theorem overlapping_even_literal_holds :
    containLiteralEvenHolds 2 [2, 2] = true := by
  decide

/-- Restricted contract: `contain_exactly(lit, be_zero)` holds when one integer member is `lit` and the other is 0. -/
def containLiteralZeroHolds (lit : Int) (xs : List Int) : Bool :=
  match xs with
  | [a, b] => (a == lit && decide (b = 0)) || (b == lit && decide (a = 0))
  | _ => false

theorem contain_literal_zero_pair_holds :
    containLiteralZeroHolds 1 [1, 0] = true := by
  decide

theorem contain_literal_zero_reversed_holds :
    containLiteralZeroHolds 1 [0, 1] = true := by
  decide

theorem nonzero_other_unfaithful_for_literal_zero :
    containLiteralZeroHolds 1 [1, 1] = false := by
  decide

theorem missing_literal_unfaithful_for_literal_zero :
    containLiteralZeroHolds 1 [2, 0] = false := by
  decide

theorem overlapping_zero_literal_holds :
    containLiteralZeroHolds 0 [0, 0] = true := by
  decide

theorem extra_member_unfaithful_for_literal_zero :
    containLiteralZeroHolds 1 [1, 0, 1] = false := by
  decide

/-- Restricted contract: `contain_exactly(lit, be_odd)` holds when one integer member is `lit` and the other is odd. -/
def containLiteralOddHolds (lit : Int) (xs : List Int) : Bool :=
  match xs with
  | [a, b] => (a == lit && decide (b % 2 ≠ 0)) || (b == lit && decide (a % 2 ≠ 0))
  | _ => false

theorem contain_literal_odd_pair_holds :
    containLiteralOddHolds 1 [1, 3] = true := by
  decide

theorem contain_literal_odd_reversed_holds :
    containLiteralOddHolds 1 [3, 1] = true := by
  decide

theorem overlapping_odd_literal_holds :
    containLiteralOddHolds 1 [1, 1] = true := by
  decide

theorem even_other_unfaithful_for_literal_odd :
    containLiteralOddHolds 1 [1, 2] = false := by
  decide

theorem missing_literal_unfaithful_for_literal_odd :
    containLiteralOddHolds 1 [2, 3] = false := by
  decide

theorem extra_member_unfaithful_for_literal_odd :
    containLiteralOddHolds 1 [1, 3, 5] = false := by
  decide

theorem even_literal_odd_pair_holds :
    containLiteralOddHolds 2 [2, 1] = true := by
  decide

theorem even_literal_duplicate_unfaithful_for_literal_odd :
    containLiteralOddHolds 2 [2, 2] = false := by
  decide

theorem negative_odd_literal_holds :
    containLiteralOddHolds (-1) [-1, -1] = true := by
  decide

/-- Restricted contract: `contain_exactly(lit, be_positive)` holds when one integer member is `lit` and the other is positive. -/
def containLiteralPositiveHolds (lit : Int) (xs : List Int) : Bool :=
  match xs with
  | [a, b] => (a == lit && decide (b > 0)) || (b == lit && decide (a > 0))
  | _ => false

theorem contain_literal_positive_pair_holds :
    containLiteralPositiveHolds 1 [1, 2] = true := by
  decide

theorem contain_literal_positive_reversed_holds :
    containLiteralPositiveHolds 1 [2, 1] = true := by
  decide

theorem overlapping_positive_literal_holds :
    containLiteralPositiveHolds 1 [1, 1] = true := by
  decide

theorem zero_other_unfaithful_for_literal_positive :
    containLiteralPositiveHolds 1 [1, 0] = false := by
  decide

theorem missing_literal_unfaithful_for_literal_positive :
    containLiteralPositiveHolds 1 [2, 3] = false := by
  decide

theorem extra_member_unfaithful_for_literal_positive :
    containLiteralPositiveHolds 1 [1, 2, 3] = false := by
  decide

theorem zero_literal_positive_pair_holds :
    containLiteralPositiveHolds 0 [0, 1] = true := by
  decide

theorem zero_literal_duplicate_unfaithful_for_literal_positive :
    containLiteralPositiveHolds 0 [0, 0] = false := by
  decide

theorem negative_literal_positive_pair_holds :
    containLiteralPositiveHolds (-1) [-1, 2] = true := by
  decide

/-- Restricted contract: `contain_exactly(lit, be_negative)` holds when one integer member is `lit` and the other is negative. -/
def containLiteralNegativeHolds (lit : Int) (xs : List Int) : Bool :=
  match xs with
  | [a, b] => (a == lit && decide (b < 0)) || (b == lit && decide (a < 0))
  | _ => false

theorem contain_literal_negative_pair_holds :
    containLiteralNegativeHolds (-1) [-1, -2] = true := by
  decide

theorem contain_literal_negative_reversed_holds :
    containLiteralNegativeHolds (-1) [-2, -1] = true := by
  decide

theorem overlapping_negative_literal_holds :
    containLiteralNegativeHolds (-1) [-1, -1] = true := by
  decide

theorem zero_other_unfaithful_for_literal_negative :
    containLiteralNegativeHolds (-1) [-1, 0] = false := by
  decide

theorem missing_literal_unfaithful_for_literal_negative :
    containLiteralNegativeHolds (-1) [1, -2] = false := by
  decide

theorem extra_member_unfaithful_for_literal_negative :
    containLiteralNegativeHolds (-1) [-1, -2, -3] = false := by
  decide

theorem zero_literal_negative_pair_holds :
    containLiteralNegativeHolds 0 [0, -1] = true := by
  decide

theorem zero_literal_duplicate_unfaithful_for_literal_negative :
    containLiteralNegativeHolds 0 [0, 0] = false := by
  decide

theorem positive_literal_negative_pair_holds :
    containLiteralNegativeHolds 1 [1, -2] = true := by
  decide

/-- Restricted contract: `contain_exactly(lit, be_nil)` holds when one integer member is `lit` and the other is `none`. -/
def containLiteralNilHolds (lit : Int) (xs : List (Option Int)) : Bool :=
  match xs with
  | [a, b] => (a == some lit && b.isNone) || (b == some lit && a.isNone)
  | _ => false

theorem contain_literal_nil_pair_holds :
    containLiteralNilHolds 1 [some 1, none] = true := by
  decide

theorem contain_literal_nil_reversed_holds :
    containLiteralNilHolds 1 [none, some 1] = true := by
  decide

theorem false_other_unfaithful_for_literal_nil :
    containLiteralNilHolds 1 [some 1, some 0] = false := by
  decide

theorem duplicate_literal_unfaithful_for_literal_nil :
    containLiteralNilHolds 1 [some 1, some 1] = false := by
  decide

theorem missing_literal_unfaithful_for_literal_nil :
    containLiteralNilHolds 1 [some 2, none] = false := by
  decide

theorem extra_member_unfaithful_for_literal_nil :
    containLiteralNilHolds 1 [some 1, none, none] = false := by
  decide

theorem zero_literal_nil_pair_holds :
    containLiteralNilHolds 0 [some 0, none] = true := by
  decide

theorem both_nil_unfaithful_for_literal_nil :
    containLiteralNilHolds 1 [none, none] = false := by
  decide

theorem negative_literal_nil_pair_holds :
    containLiteralNilHolds (-1) [some (-1), none] = true := by
  decide

def anyLiteralMember (lit : Int) : List (Option Int) → Bool
  | [] => false
  | x :: xs => (x == some lit) || anyLiteralMember lit xs

def anyNoneMember : List (Option Int) → Bool
  | [] => false
  | x :: xs => x.isNone || anyNoneMember xs

/-- Restricted contract: `include(lit, be_nil)` holds when the array has the integer literal and a `nil` member; extras are allowed. -/
def includeLiteralNilHolds (lit : Int) (xs : List (Option Int)) : Bool :=
  anyLiteralMember lit xs && anyNoneMember xs

theorem include_literal_nil_pair_holds :
    includeLiteralNilHolds 1 [some 1, none] = true := by
  decide

theorem include_literal_nil_reversed_holds :
    includeLiteralNilHolds 1 [none, some 1] = true := by
  decide

theorem include_literal_nil_with_extra_holds :
    includeLiteralNilHolds 1 [some 1, none, some 0] = true := by
  decide

theorem literal_only_unfaithful_for_include_literal_nil :
    includeLiteralNilHolds 1 [some 1] = false := by
  decide

theorem nil_only_unfaithful_for_include_literal_nil :
    includeLiteralNilHolds 1 [none] = false := by
  decide

theorem missing_literal_unfaithful_for_include_literal_nil :
    includeLiteralNilHolds 1 [some 2, none] = false := by
  decide

theorem include_literal_nil_characterization (lit : Int) (xs : List (Option Int)) :
    includeLiteralNilHolds lit xs = true ↔ anyLiteralMember lit xs = true ∧ anyNoneMember xs = true := by
  simp [includeLiteralNilHolds]

/-- Restricted contract: literal `include(lit, nil)` holds when the array has the integer literal and a `nil` member; extras are allowed. The runtime hold matches `include(lit, be_nil)`; the families stay distinct at extraction. -/
def includeLiteralNilLiteralsHolds (lit : Int) (xs : List (Option Int)) : Bool :=
  includeLiteralNilHolds lit xs

theorem include_literal_nil_literals_pair_holds :
    includeLiteralNilLiteralsHolds 1 [some 1, none] = true := by
  decide

theorem include_literal_nil_literals_reversed_holds :
    includeLiteralNilLiteralsHolds 1 [none, some 1] = true := by
  decide

theorem include_literal_nil_literals_with_extra_holds :
    includeLiteralNilLiteralsHolds 1 [some 1, none, some 0] = true := by
  decide

theorem literal_only_unfaithful_for_include_literal_nil_literals :
    includeLiteralNilLiteralsHolds 1 [some 1] = false := by
  decide

theorem nil_only_unfaithful_for_include_literal_nil_literals :
    includeLiteralNilLiteralsHolds 1 [none] = false := by
  decide

theorem include_literal_nil_literals_characterization (lit : Int) (xs : List (Option Int)) :
    includeLiteralNilLiteralsHolds lit xs = includeLiteralNilHolds lit xs := by
  rfl

/-- Restricted contract: `contain_exactly(nil, be_nil)` holds only for a size-2 pair of `none`. -/
def containNilBeNilHolds (xs : List (Option Int)) : Bool :=
  match xs with
  | [a, b] => a.isNone && b.isNone
  | _ => false

theorem contain_nil_be_nil_pair_holds :
    containNilBeNilHolds [none, none] = true := by
  decide

theorem short_unfaithful_for_nil_be_nil :
    containNilBeNilHolds [none] = false := by
  decide

theorem extra_member_unfaithful_for_nil_be_nil :
    containNilBeNilHolds [none, none, none] = false := by
  decide

theorem mixed_int_unfaithful_for_nil_be_nil :
    containNilBeNilHolds [none, some 0] = false := by
  decide

theorem int_member_unfaithful_for_nil_be_nil :
    containNilBeNilHolds [some 1, none] = false := by
  decide

theorem contain_nil_be_nil_characterization (xs : List (Option Int)) :
    containNilBeNilHolds xs = true ↔ xs = [none, none] := by
  cases xs with
  | nil => simp [containNilBeNilHolds]
  | cons a tail =>
    cases tail with
    | nil => simp [containNilBeNilHolds]
    | cons b rest =>
      cases rest with
      | nil => simp [containNilBeNilHolds]
      | cons c rest => simp [containNilBeNilHolds]

/-- Restricted contract: `contain_exactly(be_nil, be_nil)` holds only for a size-2 pair of `none`. The encoding is two matchers, not a nil literal plus `be_nil`. -/
def containBeNilBeNilHolds (xs : List (Option Int)) : Bool :=
  match xs with
  | [a, b] => a.isNone && b.isNone
  | _ => false

theorem contain_be_nil_be_nil_pair_holds :
    containBeNilBeNilHolds [none, none] = true := by
  decide

theorem short_unfaithful_for_be_nil_be_nil :
    containBeNilBeNilHolds [none] = false := by
  decide

theorem extra_member_unfaithful_for_be_nil_be_nil :
    containBeNilBeNilHolds [none, none, none] = false := by
  decide

theorem mixed_int_unfaithful_for_be_nil_be_nil :
    containBeNilBeNilHolds [none, some 0] = false := by
  decide

theorem int_member_unfaithful_for_be_nil_be_nil :
    containBeNilBeNilHolds [some 1, none] = false := by
  decide

theorem contain_be_nil_be_nil_characterization (xs : List (Option Int)) :
    containBeNilBeNilHolds xs = true ↔ xs = [none, none] := by
  cases xs with
  | nil => simp [containBeNilBeNilHolds]
  | cons a tail =>
    cases tail with
    | nil => simp [containBeNilBeNilHolds]
    | cons b rest =>
      cases rest with
      | nil => simp [containBeNilBeNilHolds]
      | cons c rest => simp [containBeNilBeNilHolds]

/-- Restricted encoding: integer literal, `false`, or `nil` for `contain_exactly(lit, be_falsey)`. -/
inductive LiteralOrFalsey where
  | int : Int → LiteralOrFalsey
  | falseyFalse : LiteralOrFalsey
  | falseyNil : LiteralOrFalsey
  deriving DecidableEq, Repr

def isLiteralFalsey : LiteralOrFalsey → Bool
  | .int _ => false
  | .falseyFalse => true
  | .falseyNil => true

def isLiteralMember (lit : Int) : LiteralOrFalsey → Bool
  | .int n => n == lit
  | .falseyFalse => false
  | .falseyNil => false

/-- Restricted contract: `contain_exactly(lit, be_falsey)` holds when one integer member is `lit` and the other is `false` or `nil`. -/
def containLiteralFalseyHolds (lit : Int) (xs : List LiteralOrFalsey) : Bool :=
  match xs with
  | [a, b] => (isLiteralMember lit a && isLiteralFalsey b) || (isLiteralMember lit b && isLiteralFalsey a)
  | _ => false

theorem contain_literal_falsey_false_pair_holds :
    containLiteralFalseyHolds 1 [.int 1, .falseyFalse] = true := by
  decide

theorem contain_literal_falsey_nil_pair_holds :
    containLiteralFalseyHolds 1 [.int 1, .falseyNil] = true := by
  decide

theorem contain_literal_falsey_reversed_holds :
    containLiteralFalseyHolds 1 [.falseyFalse, .int 1] = true := by
  decide

theorem zero_other_unfaithful_for_literal_falsey :
    containLiteralFalseyHolds 1 [.int 1, .int 0] = false := by
  decide

theorem missing_literal_unfaithful_for_literal_falsey :
    containLiteralFalseyHolds 1 [.int 2, .falseyFalse] = false := by
  decide

theorem extra_member_unfaithful_for_literal_falsey :
    containLiteralFalseyHolds 1 [.int 1, .falseyFalse, .falseyNil] = false := by
  decide

theorem zero_literal_falsey_pair_holds :
    containLiteralFalseyHolds 0 [.int 0, .falseyFalse] = true := by
  decide

theorem both_falsey_unfaithful_for_literal_falsey :
    containLiteralFalseyHolds 1 [.falseyFalse, .falseyNil] = false := by
  decide

theorem negative_literal_falsey_pair_holds :
    containLiteralFalseyHolds (-1) [.int (-1), .falseyFalse] = true := by
  decide

def anyLiteralFalseyMember (lit : Int) : List LiteralOrFalsey → Bool
  | [] => false
  | x :: xs => isLiteralMember lit x || anyLiteralFalseyMember lit xs

def anyFalseyMember : List LiteralOrFalsey → Bool
  | [] => false
  | x :: xs => isLiteralFalsey x || anyFalseyMember xs

/-- Restricted contract: `include(lit, be_falsey)` holds when the array has the integer literal and a `false` or `nil` member; extras are allowed. -/
def includeLiteralFalseyHolds (lit : Int) (xs : List LiteralOrFalsey) : Bool :=
  anyLiteralFalseyMember lit xs && anyFalseyMember xs

theorem include_literal_falsey_false_pair_holds :
    includeLiteralFalseyHolds 1 [.int 1, .falseyFalse] = true := by
  decide

theorem include_literal_falsey_nil_pair_holds :
    includeLiteralFalseyHolds 1 [.int 1, .falseyNil] = true := by
  decide

theorem include_literal_falsey_reversed_holds :
    includeLiteralFalseyHolds 1 [.falseyFalse, .int 1] = true := by
  decide

theorem include_literal_falsey_with_extra_holds :
    includeLiteralFalseyHolds 1 [.int 1, .falseyFalse, .int 0] = true := by
  decide

theorem literal_only_unfaithful_for_include_literal_falsey :
    includeLiteralFalseyHolds 1 [.int 1] = false := by
  decide

theorem falsey_only_unfaithful_for_include_literal_falsey :
    includeLiteralFalseyHolds 1 [.falseyFalse] = false := by
  decide

theorem zero_other_unfaithful_for_include_literal_falsey :
    includeLiteralFalseyHolds 1 [.int 1, .int 0] = false := by
  decide

theorem missing_literal_unfaithful_for_include_literal_falsey :
    includeLiteralFalseyHolds 1 [.int 2, .falseyFalse] = false := by
  decide

theorem include_literal_falsey_characterization (lit : Int) (xs : List LiteralOrFalsey) :
    includeLiteralFalseyHolds lit xs = true ↔ anyLiteralFalseyMember lit xs = true ∧ anyFalseyMember xs = true := by
  simp [includeLiteralFalseyHolds]

def isFalseMember : LiteralOrFalsey → Bool
  | .falseyFalse => true
  | .int _ => false
  | .falseyNil => false

def anyFalseMember : List LiteralOrFalsey → Bool
  | [] => false
  | x :: xs => isFalseMember x || anyFalseMember xs

/-- Restricted contract: literal `include(lit, false)` holds when the array has the integer literal and a `false` member; extras are allowed. -/
def includeLiteralFalseLiteralsHolds (lit : Int) (xs : List LiteralOrFalsey) : Bool :=
  anyLiteralFalseyMember lit xs && anyFalseMember xs

theorem include_literal_false_literals_pair_holds :
    includeLiteralFalseLiteralsHolds 1 [.int 1, .falseyFalse] = true := by
  decide

theorem include_literal_false_literals_reversed_holds :
    includeLiteralFalseLiteralsHolds 1 [.falseyFalse, .int 1] = true := by
  decide

theorem include_literal_false_literals_with_extra_holds :
    includeLiteralFalseLiteralsHolds 1 [.int 1, .falseyFalse, .int 0] = true := by
  decide

theorem literal_only_unfaithful_for_include_literal_false_literals :
    includeLiteralFalseLiteralsHolds 1 [.int 1] = false := by
  decide

theorem false_only_unfaithful_for_include_literal_false_literals :
    includeLiteralFalseLiteralsHolds 1 [.falseyFalse] = false := by
  decide

theorem nil_other_unfaithful_for_include_literal_false_literals :
    includeLiteralFalseLiteralsHolds 1 [.int 1, .falseyNil] = false := by
  decide

theorem missing_literal_unfaithful_for_include_literal_false_literals :
    includeLiteralFalseLiteralsHolds 1 [.int 2, .falseyFalse] = false := by
  decide

theorem include_literal_false_literals_characterization (lit : Int) (xs : List LiteralOrFalsey) :
    includeLiteralFalseLiteralsHolds lit xs = true ↔ anyLiteralFalseyMember lit xs = true ∧ anyFalseMember xs = true := by
  simp [includeLiteralFalseLiteralsHolds]

/-- Restricted contract: `contain_exactly(false, be_falsey)` holds on a size-2 `false`/`nil` array with at least one `false`. -/
def containFalseFalseyHolds (xs : List LiteralOrFalsey) : Bool :=
  match xs with
  | [a, b] => (isFalseMember a && isLiteralFalsey b) || (isFalseMember b && isLiteralFalsey a)
  | _ => false

theorem contain_false_falsey_pair_holds :
    containFalseFalseyHolds [.falseyFalse, .falseyFalse] = true := by
  decide

theorem contain_false_falsey_nil_holds :
    containFalseFalseyHolds [.falseyFalse, .falseyNil] = true := by
  decide

theorem contain_false_falsey_reversed_holds :
    containFalseFalseyHolds [.falseyNil, .falseyFalse] = true := by
  decide

theorem both_nil_unfaithful_for_false_falsey :
    containFalseFalseyHolds [.falseyNil, .falseyNil] = false := by
  decide

theorem zero_other_unfaithful_for_false_falsey :
    containFalseFalseyHolds [.falseyFalse, .int 0] = false := by
  decide

theorem extra_member_unfaithful_for_false_falsey :
    containFalseFalseyHolds [.falseyFalse, .falseyNil, .falseyFalse] = false := by
  decide

theorem contain_false_falsey_characterization (xs : List LiteralOrFalsey) :
    containFalseFalseyHolds xs = true ↔
      xs = [.falseyFalse, .falseyFalse] ∨ xs = [.falseyFalse, .falseyNil] ∨ xs = [.falseyNil, .falseyFalse] := by
  cases xs with
  | nil => simp [containFalseFalseyHolds]
  | cons a tail =>
    cases tail with
    | nil => simp [containFalseFalseyHolds]
    | cons b rest =>
      cases rest with
      | cons c rest => simp [containFalseFalseyHolds]
      | nil =>
        cases a <;> cases b <;> simp [containFalseFalseyHolds, isFalseMember, isLiteralFalsey]

def isNilMember : LiteralOrFalsey → Bool
  | .falseyNil => true
  | .int _ => false
  | .falseyFalse => false

/-- Restricted contract: `contain_exactly(nil, be_falsey)` holds on a size-2 `false`/`nil` array with at least one `nil`. -/
def containNilFalseyHolds (xs : List LiteralOrFalsey) : Bool :=
  match xs with
  | [a, b] => (isNilMember a && isLiteralFalsey b) || (isNilMember b && isLiteralFalsey a)
  | _ => false

theorem contain_nil_falsey_pair_holds :
    containNilFalseyHolds [.falseyNil, .falseyNil] = true := by
  decide

theorem contain_nil_falsey_false_holds :
    containNilFalseyHolds [.falseyFalse, .falseyNil] = true := by
  decide

theorem contain_nil_falsey_reversed_holds :
    containNilFalseyHolds [.falseyNil, .falseyFalse] = true := by
  decide

theorem both_false_unfaithful_for_nil_falsey :
    containNilFalseyHolds [.falseyFalse, .falseyFalse] = false := by
  decide

theorem zero_other_unfaithful_for_nil_falsey :
    containNilFalseyHolds [.falseyNil, .int 0] = false := by
  decide

theorem extra_member_unfaithful_for_nil_falsey :
    containNilFalseyHolds [.falseyNil, .falseyFalse, .falseyNil] = false := by
  decide

theorem contain_nil_falsey_characterization (xs : List LiteralOrFalsey) :
    containNilFalseyHolds xs = true ↔
      xs = [.falseyNil, .falseyNil] ∨ xs = [.falseyFalse, .falseyNil] ∨ xs = [.falseyNil, .falseyFalse] := by
  cases xs with
  | nil => simp [containNilFalseyHolds]
  | cons a tail =>
    cases tail with
    | nil => simp [containNilFalseyHolds]
    | cons b rest =>
      cases rest with
      | cons c rest => simp [containNilFalseyHolds]
      | nil =>
        cases a <;> cases b <;> simp [containNilFalseyHolds, isNilMember, isLiteralFalsey]

/-- Restricted contract: `contain_exactly(be_nil, be_falsey)` holds on a size-2 `false`/`nil` array with at least one `nil`. The encoding is two matchers, not a nil literal plus `be_falsey`. -/
def containBeNilFalseyHolds (xs : List LiteralOrFalsey) : Bool :=
  containNilFalseyHolds xs

theorem contain_be_nil_falsey_pair_holds :
    containBeNilFalseyHolds [.falseyNil, .falseyNil] = true := by
  decide

theorem contain_be_nil_falsey_false_holds :
    containBeNilFalseyHolds [.falseyFalse, .falseyNil] = true := by
  decide

theorem both_false_unfaithful_for_be_nil_falsey :
    containBeNilFalseyHolds [.falseyFalse, .falseyFalse] = false := by
  decide

theorem zero_other_unfaithful_for_be_nil_falsey :
    containBeNilFalseyHolds [.falseyNil, .int 0] = false := by
  decide

theorem contain_be_nil_falsey_characterization (xs : List LiteralOrFalsey) :
    containBeNilFalseyHolds xs = true ↔
      xs = [.falseyNil, .falseyNil] ∨ xs = [.falseyFalse, .falseyNil] ∨ xs = [.falseyNil, .falseyFalse] :=
  contain_nil_falsey_characterization xs

/-- Restricted contract: `contain_exactly(false, be_nil)` holds exactly on the size-2 arrays `[false, nil]` and `[nil, false]`. -/
def containFalseNilHolds (xs : List LiteralOrFalsey) : Bool :=
  match xs with
  | [a, b] => (isFalseMember a && isNilMember b) || (isNilMember a && isFalseMember b)
  | _ => false

theorem contain_false_nil_pair_holds :
    containFalseNilHolds [.falseyFalse, .falseyNil] = true := by
  decide

theorem contain_false_nil_reversed_holds :
    containFalseNilHolds [.falseyNil, .falseyFalse] = true := by
  decide

theorem both_false_unfaithful_for_false_nil :
    containFalseNilHolds [.falseyFalse, .falseyFalse] = false := by
  decide

theorem both_nil_unfaithful_for_false_nil :
    containFalseNilHolds [.falseyNil, .falseyNil] = false := by
  decide

theorem zero_other_unfaithful_for_false_nil :
    containFalseNilHolds [.falseyFalse, .int 0] = false := by
  decide

theorem contain_false_nil_characterization (xs : List LiteralOrFalsey) :
    containFalseNilHolds xs = true ↔
      xs = [.falseyFalse, .falseyNil] ∨ xs = [.falseyNil, .falseyFalse] := by
  cases xs with
  | nil => simp [containFalseNilHolds]
  | cons a tail =>
    cases tail with
    | nil => simp [containFalseNilHolds]
    | cons b rest =>
      cases rest with
      | cons c rest => simp [containFalseNilHolds]
      | nil =>
        cases a <;> cases b <;> simp [containFalseNilHolds, isFalseMember, isNilMember]

/-- Restricted encoding: integer, `true`, `false`, or `nil` for `contain_exactly(true, be_nil)`. -/
inductive LiteralOrTrueNil where
  | int : Int → LiteralOrTrueNil
  | tru : LiteralOrTrueNil
  | fls : LiteralOrTrueNil
  | nilv : LiteralOrTrueNil
  deriving DecidableEq, Repr

def isTrueMember : LiteralOrTrueNil → Bool
  | .tru => true
  | .int _ => false
  | .fls => false
  | .nilv => false

def isNilTrueMember : LiteralOrTrueNil → Bool
  | .nilv => true
  | .int _ => false
  | .tru => false
  | .fls => false

/-- Restricted contract: `contain_exactly(true, be_nil)` holds exactly on the size-2 arrays `[true, nil]` and `[nil, true]`. -/
def containTrueNilHolds (xs : List LiteralOrTrueNil) : Bool :=
  match xs with
  | [a, b] => (isTrueMember a && isNilTrueMember b) || (isNilTrueMember a && isTrueMember b)
  | _ => false

theorem contain_true_nil_pair_holds :
    containTrueNilHolds [.tru, .nilv] = true := by
  decide

theorem contain_true_nil_reversed_holds :
    containTrueNilHolds [.nilv, .tru] = true := by
  decide

theorem both_true_unfaithful_for_true_nil :
    containTrueNilHolds [.tru, .tru] = false := by
  decide

theorem both_nil_unfaithful_for_true_nil :
    containTrueNilHolds [.nilv, .nilv] = false := by
  decide

theorem false_other_unfaithful_for_true_nil :
    containTrueNilHolds [.tru, .fls] = false := by
  decide

theorem extra_member_unfaithful_for_true_nil :
    containTrueNilHolds [.tru, .nilv, .int 1] = false := by
  decide

theorem contain_true_nil_characterization (xs : List LiteralOrTrueNil) :
    containTrueNilHolds xs = true ↔
      xs = [.tru, .nilv] ∨ xs = [.nilv, .tru] := by
  cases xs with
  | nil => simp [containTrueNilHolds]
  | cons a tail =>
    cases tail with
    | nil => simp [containTrueNilHolds]
    | cons b rest =>
      cases rest with
      | cons c rest => simp [containTrueNilHolds]
      | nil =>
        cases a <;> cases b <;> simp [containTrueNilHolds, isTrueMember, isNilTrueMember]

def isFalseyTrueMember : LiteralOrTrueNil → Bool
  | .fls => true
  | .nilv => true
  | .tru => false
  | .int _ => false

/-- Restricted contract: `contain_exactly(true, be_falsey)` holds exactly on the size-2 arrays with one `true` and one `false` or `nil`. -/
def containTrueFalseyHolds (xs : List LiteralOrTrueNil) : Bool :=
  match xs with
  | [a, b] => (isTrueMember a && isFalseyTrueMember b) || (isTrueMember b && isFalseyTrueMember a)
  | _ => false

theorem contain_true_falsey_false_pair_holds :
    containTrueFalseyHolds [.tru, .fls] = true := by
  decide

theorem contain_true_falsey_nil_pair_holds :
    containTrueFalseyHolds [.tru, .nilv] = true := by
  decide

theorem contain_true_falsey_reversed_holds :
    containTrueFalseyHolds [.fls, .tru] = true := by
  decide

theorem both_true_unfaithful_for_true_falsey :
    containTrueFalseyHolds [.tru, .tru] = false := by
  decide

theorem both_false_unfaithful_for_true_falsey :
    containTrueFalseyHolds [.fls, .fls] = false := by
  decide

theorem extra_member_unfaithful_for_true_falsey :
    containTrueFalseyHolds [.tru, .fls, .int 1] = false := by
  decide

theorem contain_true_falsey_characterization (xs : List LiteralOrTrueNil) :
    containTrueFalseyHolds xs = true ↔
      xs = [.tru, .fls] ∨ xs = [.fls, .tru] ∨ xs = [.tru, .nilv] ∨ xs = [.nilv, .tru] := by
  cases xs with
  | nil => simp [containTrueFalseyHolds]
  | cons a tail =>
    cases tail with
    | nil => simp [containTrueFalseyHolds]
    | cons b rest =>
      cases rest with
      | cons c rest => simp [containTrueFalseyHolds]
      | nil =>
        cases a <;> cases b <;> simp [containTrueFalseyHolds, isTrueMember, isFalseyTrueMember]

/-- Restricted contract: `include(true, be_nil)` holds when the array has at least one `true` member and one `nil` member; extras are allowed. -/
def anyTrueMember : List LiteralOrTrueNil → Bool
  | [] => false
  | x :: xs => isTrueMember x || anyTrueMember xs

def anyNilTrueMember : List LiteralOrTrueNil → Bool
  | [] => false
  | x :: xs => isNilTrueMember x || anyNilTrueMember xs

def includeTrueNilHolds (xs : List LiteralOrTrueNil) : Bool :=
  anyTrueMember xs && anyNilTrueMember xs

theorem include_true_nil_pair_holds :
    includeTrueNilHolds [.tru, .nilv] = true := by
  decide

theorem include_true_nil_reversed_holds :
    includeTrueNilHolds [.nilv, .tru] = true := by
  decide

theorem include_true_nil_with_extra_holds :
    includeTrueNilHolds [.tru, .nilv, .int 1] = true := by
  decide

theorem true_only_unfaithful_for_include_true_nil :
    includeTrueNilHolds [.tru] = false := by
  decide

theorem nil_only_unfaithful_for_include_true_nil :
    includeTrueNilHolds [.nilv] = false := by
  decide

theorem both_true_unfaithful_for_include_true_nil :
    includeTrueNilHolds [.tru, .tru] = false := by
  decide

theorem include_true_nil_characterization (xs : List LiteralOrTrueNil) :
    includeTrueNilHolds xs = true ↔ anyTrueMember xs = true ∧ anyNilTrueMember xs = true := by
  simp [includeTrueNilHolds]

/-- Restricted contract: `include(true, nil)` holds on the same arrays as `include(true, be_nil)`; the matcher encoding stays distinct. -/
def includeTrueNilLiteralsHolds (xs : List LiteralOrTrueNil) : Bool :=
  includeTrueNilHolds xs

theorem include_true_nil_literals_pair_holds :
    includeTrueNilLiteralsHolds [.tru, .nilv] = true := by
  decide

theorem include_true_nil_literals_with_extra_holds :
    includeTrueNilLiteralsHolds [.tru, .nilv, .int 1] = true := by
  decide

theorem true_only_unfaithful_for_include_true_nil_literals :
    includeTrueNilLiteralsHolds [.tru] = false := by
  decide

theorem include_true_nil_literals_characterization (xs : List LiteralOrTrueNil) :
    includeTrueNilLiteralsHolds xs = true ↔ includeTrueNilHolds xs = true := by
  simp [includeTrueNilLiteralsHolds]

/-- Restricted contract: `include(true, false)` holds when the array has at least one `true` member and one `false` member; extras are allowed. -/
def isFalseTrueMember : LiteralOrTrueNil → Bool
  | .fls => true
  | .int _ => false
  | .tru => false
  | .nilv => false

def anyFalseTrueMember : List LiteralOrTrueNil → Bool
  | [] => false
  | x :: xs => isFalseTrueMember x || anyFalseTrueMember xs

def includeTrueFalseHolds (xs : List LiteralOrTrueNil) : Bool :=
  anyTrueMember xs && anyFalseTrueMember xs

theorem include_true_false_pair_holds :
    includeTrueFalseHolds [.tru, .fls] = true := by
  decide

theorem include_true_false_reversed_holds :
    includeTrueFalseHolds [.fls, .tru] = true := by
  decide

theorem include_true_false_with_extra_holds :
    includeTrueFalseHolds [.tru, .fls, .int 1] = true := by
  decide

theorem true_only_unfaithful_for_include_true_false :
    includeTrueFalseHolds [.tru] = false := by
  decide

theorem false_only_unfaithful_for_include_true_false :
    includeTrueFalseHolds [.fls] = false := by
  decide

theorem true_nil_unfaithful_for_include_true_false :
    includeTrueFalseHolds [.tru, .nilv] = false := by
  decide

theorem include_true_false_characterization (xs : List LiteralOrTrueNil) :
    includeTrueFalseHolds xs = true ↔ anyTrueMember xs = true ∧ anyFalseTrueMember xs = true := by
  simp [includeTrueFalseHolds]

/-- Restricted contract: literal `include(lit, true)` holds when the array has the integer literal and a `true` member; extras are allowed. -/
def isLiteralTrueMember (lit : Int) : LiteralOrTrueNil → Bool
  | .int n => n == lit
  | .tru => false
  | .fls => false
  | .nilv => false

def anyLiteralTrueMember (lit : Int) : List LiteralOrTrueNil → Bool
  | [] => false
  | x :: xs => isLiteralTrueMember lit x || anyLiteralTrueMember lit xs

def includeLiteralTrueLiteralsHolds (lit : Int) (xs : List LiteralOrTrueNil) : Bool :=
  anyLiteralTrueMember lit xs && anyTrueMember xs

theorem include_literal_true_literals_pair_holds :
    includeLiteralTrueLiteralsHolds 1 [.int 1, .tru] = true := by
  decide

theorem include_literal_true_literals_reversed_holds :
    includeLiteralTrueLiteralsHolds 1 [.tru, .int 1] = true := by
  decide

theorem include_literal_true_literals_with_extra_holds :
    includeLiteralTrueLiteralsHolds 1 [.int 1, .tru, .int 0] = true := by
  decide

theorem literal_only_unfaithful_for_include_literal_true_literals :
    includeLiteralTrueLiteralsHolds 1 [.int 1] = false := by
  decide

theorem true_only_unfaithful_for_include_literal_true_literals :
    includeLiteralTrueLiteralsHolds 1 [.tru] = false := by
  decide

theorem false_other_unfaithful_for_include_literal_true_literals :
    includeLiteralTrueLiteralsHolds 1 [.int 1, .fls] = false := by
  decide

theorem missing_literal_unfaithful_for_include_literal_true_literals :
    includeLiteralTrueLiteralsHolds 1 [.int 2, .tru] = false := by
  decide

theorem include_literal_true_literals_characterization (lit : Int) (xs : List LiteralOrTrueNil) :
    includeLiteralTrueLiteralsHolds lit xs = true ↔ anyLiteralTrueMember lit xs = true ∧ anyTrueMember xs = true := by
  simp [includeLiteralTrueLiteralsHolds]

/-- Restricted contract: extras-allowed array `include` of one string literal holds when the encoded member list contains the needle; extras are allowed. String values themselves stay outside the verified subset. -/
inductive NeedleMember where
  | hit : NeedleMember
  | miss : NeedleMember
  deriving DecidableEq, Repr

def anyNeedleHit : List NeedleMember → Bool
  | [] => false
  | .hit :: _ => true
  | .miss :: xs => anyNeedleHit xs

theorem include_literal_string_singleton_holds :
    anyNeedleHit [.hit] = true := by
  decide

theorem include_literal_string_with_extra_holds :
    anyNeedleHit [.hit, .miss] = true := by
  decide

theorem include_literal_string_reversed_holds :
    anyNeedleHit [.miss, .hit] = true := by
  decide

theorem missing_needle_unfaithful_for_include_literal_string :
    anyNeedleHit [.miss] = false := by
  decide

theorem empty_unfaithful_for_include_literal_string :
    anyNeedleHit [] = false := by
  decide

theorem include_literal_string_characterization (xs : List NeedleMember) :
    anyNeedleHit xs = true ↔ NeedleMember.hit ∈ xs := by
  induction xs with
  | nil => simp [anyNeedleHit]
  | cons x xs ih =>
    cases x <;> simp [anyNeedleHit, ih]

/-- Restricted contract: extras-allowed array `include` of two string literals holds when the encoded member list contains both needles; extras are allowed. String values themselves stay outside the verified subset. -/
inductive TwoNeedleMember where
  | miss : TwoNeedleMember
  | first : TwoNeedleMember
  | second : TwoNeedleMember
  deriving DecidableEq, Repr

def anyFirstNeedle : List TwoNeedleMember → Bool
  | [] => false
  | .first :: _ => true
  | _ :: xs => anyFirstNeedle xs

def anySecondNeedle : List TwoNeedleMember → Bool
  | [] => false
  | .second :: _ => true
  | _ :: xs => anySecondNeedle xs

def bothNeedlesHit (xs : List TwoNeedleMember) : Bool :=
  anyFirstNeedle xs && anySecondNeedle xs

theorem include_literal_strings_pair_holds :
    bothNeedlesHit [.first, .second] = true := by
  decide

theorem include_literal_strings_with_extra_holds :
    bothNeedlesHit [.first, .second, .miss] = true := by
  decide

theorem include_literal_strings_reversed_holds :
    bothNeedlesHit [.second, .first] = true := by
  decide

theorem first_only_unfaithful_for_include_literal_strings :
    bothNeedlesHit [.first] = false := by
  decide

theorem empty_unfaithful_for_include_literal_strings :
    bothNeedlesHit [] = false := by
  decide

theorem anyFirstNeedle_characterization (xs : List TwoNeedleMember) :
    anyFirstNeedle xs = true ↔ TwoNeedleMember.first ∈ xs := by
  induction xs with
  | nil => simp [anyFirstNeedle]
  | cons x xs ih =>
    cases x <;> simp [anyFirstNeedle, ih]

theorem anySecondNeedle_characterization (xs : List TwoNeedleMember) :
    anySecondNeedle xs = true ↔ TwoNeedleMember.second ∈ xs := by
  induction xs with
  | nil => simp [anySecondNeedle]
  | cons x xs ih =>
    cases x <;> simp [anySecondNeedle, ih]

theorem include_literal_strings_characterization (xs : List TwoNeedleMember) :
    bothNeedlesHit xs = true ↔ TwoNeedleMember.first ∈ xs ∧ TwoNeedleMember.second ∈ xs := by
  simp [bothNeedlesHit, anyFirstNeedle_characterization, anySecondNeedle_characterization]

/-- Restricted contract: extras-allowed array `include` of one integer literal and one string literal holds when the encoded member list contains both; extras are allowed. The string value itself stays outside the verified subset. -/
inductive IntOrStrMember where
  | intLit : IntOrStrMember
  | strLit : IntOrStrMember
  | other : IntOrStrMember
  deriving DecidableEq, Repr

def anyIntLitMember : List IntOrStrMember → Bool
  | [] => false
  | .intLit :: _ => true
  | _ :: xs => anyIntLitMember xs

def anyStrLitMember : List IntOrStrMember → Bool
  | [] => false
  | .strLit :: _ => true
  | _ :: xs => anyStrLitMember xs

def intAndStrHit (xs : List IntOrStrMember) : Bool :=
  anyIntLitMember xs && anyStrLitMember xs

theorem include_literal_int_string_pair_holds :
    intAndStrHit [.intLit, .strLit] = true := by
  decide

theorem include_literal_int_string_with_extra_holds :
    intAndStrHit [.intLit, .strLit, .other] = true := by
  decide

theorem include_literal_int_string_reversed_holds :
    intAndStrHit [.strLit, .intLit] = true := by
  decide

theorem integer_only_unfaithful_for_include_literal_int_string :
    intAndStrHit [.intLit] = false := by
  decide

theorem string_only_unfaithful_for_include_literal_int_string :
    intAndStrHit [.strLit] = false := by
  decide

theorem anyIntLitMember_characterization (xs : List IntOrStrMember) :
    anyIntLitMember xs = true ↔ IntOrStrMember.intLit ∈ xs := by
  induction xs with
  | nil => simp [anyIntLitMember]
  | cons x xs ih =>
    cases x <;> simp [anyIntLitMember, ih]

theorem anyStrLitMember_characterization (xs : List IntOrStrMember) :
    anyStrLitMember xs = true ↔ IntOrStrMember.strLit ∈ xs := by
  induction xs with
  | nil => simp [anyStrLitMember]
  | cons x xs ih =>
    cases x <;> simp [anyStrLitMember, ih]

theorem include_literal_int_string_characterization (xs : List IntOrStrMember) :
    intAndStrHit xs = true ↔ IntOrStrMember.intLit ∈ xs ∧ IntOrStrMember.strLit ∈ xs := by
  simp [intAndStrHit, anyIntLitMember_characterization, anyStrLitMember_characterization]

/-- Restricted contract: extras-allowed array `include` of one symbol literal holds when the encoded member list contains the needle; extras are allowed. The symbol name itself stays outside the verified subset. -/
inductive SymbolMember where
  | hit : SymbolMember
  | miss : SymbolMember
  deriving DecidableEq, Repr

def anySymbolHit : List SymbolMember → Bool
  | [] => false
  | .hit :: _ => true
  | .miss :: xs => anySymbolHit xs

theorem include_literal_symbol_singleton_holds :
    anySymbolHit [.hit] = true := by
  decide

theorem include_literal_symbol_with_extra_holds :
    anySymbolHit [.hit, .miss] = true := by
  decide

theorem include_literal_symbol_reversed_holds :
    anySymbolHit [.miss, .hit] = true := by
  decide

theorem missing_needle_unfaithful_for_include_literal_symbol :
    anySymbolHit [.miss] = false := by
  decide

theorem empty_unfaithful_for_include_literal_symbol :
    anySymbolHit [] = false := by
  decide

theorem include_literal_symbol_characterization (xs : List SymbolMember) :
    anySymbolHit xs = true ↔ SymbolMember.hit ∈ xs := by
  induction xs with
  | nil => simp [anySymbolHit]
  | cons x xs ih =>
    cases x <;> simp [anySymbolHit, ih]

/-- Restricted contract: extras-allowed array `include` of two symbol literals holds when the encoded member list contains both needles; extras are allowed. The symbol names themselves stay outside the verified subset. -/
inductive TwoSymbolNeedleMember where
  | miss : TwoSymbolNeedleMember
  | first : TwoSymbolNeedleMember
  | second : TwoSymbolNeedleMember
  deriving DecidableEq, Repr

def anyFirstSymbolNeedle : List TwoSymbolNeedleMember → Bool
  | [] => false
  | .first :: _ => true
  | _ :: xs => anyFirstSymbolNeedle xs

def anySecondSymbolNeedle : List TwoSymbolNeedleMember → Bool
  | [] => false
  | .second :: _ => true
  | _ :: xs => anySecondSymbolNeedle xs

def bothSymbolNeedlesHit (xs : List TwoSymbolNeedleMember) : Bool :=
  anyFirstSymbolNeedle xs && anySecondSymbolNeedle xs

theorem include_literal_symbols_pair_holds :
    bothSymbolNeedlesHit [.first, .second] = true := by
  decide

theorem include_literal_symbols_with_extra_holds :
    bothSymbolNeedlesHit [.first, .second, .miss] = true := by
  decide

theorem include_literal_symbols_reversed_holds :
    bothSymbolNeedlesHit [.second, .first] = true := by
  decide

theorem first_only_unfaithful_for_include_literal_symbols :
    bothSymbolNeedlesHit [.first] = false := by
  decide

theorem empty_unfaithful_for_include_literal_symbols :
    bothSymbolNeedlesHit [] = false := by
  decide

theorem anyFirstSymbolNeedle_characterization (xs : List TwoSymbolNeedleMember) :
    anyFirstSymbolNeedle xs = true ↔ TwoSymbolNeedleMember.first ∈ xs := by
  induction xs with
  | nil => simp [anyFirstSymbolNeedle]
  | cons x xs ih =>
    cases x <;> simp [anyFirstSymbolNeedle, ih]

theorem anySecondSymbolNeedle_characterization (xs : List TwoSymbolNeedleMember) :
    anySecondSymbolNeedle xs = true ↔ TwoSymbolNeedleMember.second ∈ xs := by
  induction xs with
  | nil => simp [anySecondSymbolNeedle]
  | cons x xs ih =>
    cases x <;> simp [anySecondSymbolNeedle, ih]

theorem include_literal_symbols_characterization (xs : List TwoSymbolNeedleMember) :
    bothSymbolNeedlesHit xs = true ↔ TwoSymbolNeedleMember.first ∈ xs ∧ TwoSymbolNeedleMember.second ∈ xs := by
  simp [bothSymbolNeedlesHit, anyFirstSymbolNeedle_characterization, anySecondSymbolNeedle_characterization]

/-- Restricted contract: extras-allowed array `include` of one integer literal and one symbol literal holds when the encoded member list contains both; extras are allowed. The symbol name itself stays outside the verified subset. -/
inductive IntOrSymMember where
  | intLit : IntOrSymMember
  | symLit : IntOrSymMember
  | other : IntOrSymMember
  deriving DecidableEq, Repr

def anyIntSymLitMember : List IntOrSymMember → Bool
  | [] => false
  | .intLit :: _ => true
  | _ :: xs => anyIntSymLitMember xs

def anySymLitMember : List IntOrSymMember → Bool
  | [] => false
  | .symLit :: _ => true
  | _ :: xs => anySymLitMember xs

def intAndSymHit (xs : List IntOrSymMember) : Bool :=
  anyIntSymLitMember xs && anySymLitMember xs

theorem include_literal_int_symbol_pair_holds :
    intAndSymHit [.intLit, .symLit] = true := by
  decide

theorem include_literal_int_symbol_with_extra_holds :
    intAndSymHit [.intLit, .symLit, .other] = true := by
  decide

theorem include_literal_int_symbol_reversed_holds :
    intAndSymHit [.symLit, .intLit] = true := by
  decide

theorem integer_only_unfaithful_for_include_literal_int_symbol :
    intAndSymHit [.intLit] = false := by
  decide

theorem symbol_only_unfaithful_for_include_literal_int_symbol :
    intAndSymHit [.symLit] = false := by
  decide

theorem anyIntSymLitMember_characterization (xs : List IntOrSymMember) :
    anyIntSymLitMember xs = true ↔ IntOrSymMember.intLit ∈ xs := by
  induction xs with
  | nil => simp [anyIntSymLitMember]
  | cons x xs ih =>
    cases x <;> simp [anyIntSymLitMember, ih]

theorem anySymLitMember_characterization (xs : List IntOrSymMember) :
    anySymLitMember xs = true ↔ IntOrSymMember.symLit ∈ xs := by
  induction xs with
  | nil => simp [anySymLitMember]
  | cons x xs ih =>
    cases x <;> simp [anySymLitMember, ih]

theorem include_literal_int_symbol_characterization (xs : List IntOrSymMember) :
    intAndSymHit xs = true ↔ IntOrSymMember.intLit ∈ xs ∧ IntOrSymMember.symLit ∈ xs := by
  simp [intAndSymHit, anyIntSymLitMember_characterization, anySymLitMember_characterization]

/-- Restricted contract: extras-allowed array `include` of one string literal and one symbol literal holds when the encoded member list contains both; extras are allowed. The string and symbol name stay outside the verified subset. -/
inductive StrOrSymMember where
  | strLit : StrOrSymMember
  | symLit : StrOrSymMember
  | other : StrOrSymMember
  deriving DecidableEq, Repr

def anyStrSymStrLitMember : List StrOrSymMember → Bool
  | [] => false
  | .strLit :: _ => true
  | _ :: xs => anyStrSymStrLitMember xs

def anyStrSymLitMember : List StrOrSymMember → Bool
  | [] => false
  | .symLit :: _ => true
  | _ :: xs => anyStrSymLitMember xs

def strAndSymHit (xs : List StrOrSymMember) : Bool :=
  anyStrSymStrLitMember xs && anyStrSymLitMember xs

theorem include_literal_str_symbol_pair_holds :
    strAndSymHit [.strLit, .symLit] = true := by
  decide

theorem include_literal_str_symbol_with_extra_holds :
    strAndSymHit [.strLit, .symLit, .other] = true := by
  decide

theorem include_literal_str_symbol_reversed_holds :
    strAndSymHit [.symLit, .strLit] = true := by
  decide

theorem string_only_unfaithful_for_include_literal_str_symbol :
    strAndSymHit [.strLit] = false := by
  decide

theorem symbol_only_unfaithful_for_include_literal_str_symbol :
    strAndSymHit [.symLit] = false := by
  decide

theorem anyStrSymStrLitMember_characterization (xs : List StrOrSymMember) :
    anyStrSymStrLitMember xs = true ↔ StrOrSymMember.strLit ∈ xs := by
  induction xs with
  | nil => simp [anyStrSymStrLitMember]
  | cons x xs ih =>
    cases x <;> simp [anyStrSymStrLitMember, ih]

theorem anyStrSymLitMember_characterization (xs : List StrOrSymMember) :
    anyStrSymLitMember xs = true ↔ StrOrSymMember.symLit ∈ xs := by
  induction xs with
  | nil => simp [anyStrSymLitMember]
  | cons x xs ih =>
    cases x <;> simp [anyStrSymLitMember, ih]

theorem include_literal_str_symbol_characterization (xs : List StrOrSymMember) :
    strAndSymHit xs = true ↔ StrOrSymMember.strLit ∈ xs ∧ StrOrSymMember.symLit ∈ xs := by
  simp [strAndSymHit, anyStrSymStrLitMember_characterization, anyStrSymLitMember_characterization]

/-- Restricted contract: extras-allowed array `include` of the `true` literal and one string literal holds when the encoded member list contains both; extras are allowed. The string value itself stays outside the verified subset. -/
inductive TrueOrStrMember where
  | trueLit : TrueOrStrMember
  | strLit : TrueOrStrMember
  | other : TrueOrStrMember
  deriving DecidableEq, Repr

def anyTrueLitMember : List TrueOrStrMember → Bool
  | [] => false
  | .trueLit :: _ => true
  | _ :: xs => anyTrueLitMember xs

def anyTrueStrLitMember : List TrueOrStrMember → Bool
  | [] => false
  | .strLit :: _ => true
  | _ :: xs => anyTrueStrLitMember xs

def trueAndStrHit (xs : List TrueOrStrMember) : Bool :=
  anyTrueLitMember xs && anyTrueStrLitMember xs

theorem include_literal_true_string_pair_holds :
    trueAndStrHit [.trueLit, .strLit] = true := by
  decide

theorem include_literal_true_string_with_extra_holds :
    trueAndStrHit [.trueLit, .strLit, .other] = true := by
  decide

theorem include_literal_true_string_reversed_holds :
    trueAndStrHit [.strLit, .trueLit] = true := by
  decide

theorem true_only_unfaithful_for_include_literal_true_string :
    trueAndStrHit [.trueLit] = false := by
  decide

theorem string_only_unfaithful_for_include_literal_true_string :
    trueAndStrHit [.strLit] = false := by
  decide

theorem anyTrueLitMember_characterization (xs : List TrueOrStrMember) :
    anyTrueLitMember xs = true ↔ TrueOrStrMember.trueLit ∈ xs := by
  induction xs with
  | nil => simp [anyTrueLitMember]
  | cons x xs ih =>
    cases x <;> simp [anyTrueLitMember, ih]

theorem anyTrueStrLitMember_characterization (xs : List TrueOrStrMember) :
    anyTrueStrLitMember xs = true ↔ TrueOrStrMember.strLit ∈ xs := by
  induction xs with
  | nil => simp [anyTrueStrLitMember]
  | cons x xs ih =>
    cases x <;> simp [anyTrueStrLitMember, ih]

theorem include_literal_true_string_characterization (xs : List TrueOrStrMember) :
    trueAndStrHit xs = true ↔ TrueOrStrMember.trueLit ∈ xs ∧ TrueOrStrMember.strLit ∈ xs := by
  simp [trueAndStrHit, anyTrueLitMember_characterization, anyTrueStrLitMember_characterization]

/-- Restricted contract: extras-allowed array `include` of the `false` literal and one string literal holds when the encoded member list contains both; extras are allowed. The string value itself stays outside the verified subset. -/
inductive FalseOrStrMember where
  | falseLit : FalseOrStrMember
  | strLit : FalseOrStrMember
  | other : FalseOrStrMember
  deriving DecidableEq, Repr

def anyFalseLitMember : List FalseOrStrMember → Bool
  | [] => false
  | .falseLit :: _ => true
  | _ :: xs => anyFalseLitMember xs

def anyFalseStrLitMember : List FalseOrStrMember → Bool
  | [] => false
  | .strLit :: _ => true
  | _ :: xs => anyFalseStrLitMember xs

def falseAndStrHit (xs : List FalseOrStrMember) : Bool :=
  anyFalseLitMember xs && anyFalseStrLitMember xs

theorem include_literal_false_string_pair_holds :
    falseAndStrHit [.falseLit, .strLit] = true := by
  decide

theorem include_literal_false_string_with_extra_holds :
    falseAndStrHit [.falseLit, .strLit, .other] = true := by
  decide

theorem include_literal_false_string_reversed_holds :
    falseAndStrHit [.strLit, .falseLit] = true := by
  decide

theorem false_only_unfaithful_for_include_literal_false_string :
    falseAndStrHit [.falseLit] = false := by
  decide

theorem string_only_unfaithful_for_include_literal_false_string :
    falseAndStrHit [.strLit] = false := by
  decide

theorem anyFalseLitMember_characterization (xs : List FalseOrStrMember) :
    anyFalseLitMember xs = true ↔ FalseOrStrMember.falseLit ∈ xs := by
  induction xs with
  | nil => simp [anyFalseLitMember]
  | cons x xs ih =>
    cases x <;> simp [anyFalseLitMember, ih]

theorem anyFalseStrLitMember_characterization (xs : List FalseOrStrMember) :
    anyFalseStrLitMember xs = true ↔ FalseOrStrMember.strLit ∈ xs := by
  induction xs with
  | nil => simp [anyFalseStrLitMember]
  | cons x xs ih =>
    cases x <;> simp [anyFalseStrLitMember, ih]

theorem include_literal_false_string_characterization (xs : List FalseOrStrMember) :
    falseAndStrHit xs = true ↔ FalseOrStrMember.falseLit ∈ xs ∧ FalseOrStrMember.strLit ∈ xs := by
  simp [falseAndStrHit, anyFalseLitMember_characterization, anyFalseStrLitMember_characterization]

/-- Restricted contract: extras-allowed array `include` of the `nil` literal and one string literal holds when the encoded member list contains both; extras are allowed. The string value itself stays outside the verified subset. -/
inductive NilOrStrMember where
  | nilLit : NilOrStrMember
  | strLit : NilOrStrMember
  | other : NilOrStrMember
  deriving DecidableEq, Repr

def anyNilLitMember : List NilOrStrMember → Bool
  | [] => false
  | .nilLit :: _ => true
  | _ :: xs => anyNilLitMember xs

def anyNilStrLitMember : List NilOrStrMember → Bool
  | [] => false
  | .strLit :: _ => true
  | _ :: xs => anyNilStrLitMember xs

def nilAndStrHit (xs : List NilOrStrMember) : Bool :=
  anyNilLitMember xs && anyNilStrLitMember xs

theorem include_literal_nil_string_pair_holds :
    nilAndStrHit [.nilLit, .strLit] = true := by
  decide

theorem include_literal_nil_string_with_extra_holds :
    nilAndStrHit [.nilLit, .strLit, .other] = true := by
  decide

theorem include_literal_nil_string_reversed_holds :
    nilAndStrHit [.strLit, .nilLit] = true := by
  decide

theorem nil_only_unfaithful_for_include_literal_nil_string :
    nilAndStrHit [.nilLit] = false := by
  decide

theorem string_only_unfaithful_for_include_literal_nil_string :
    nilAndStrHit [.strLit] = false := by
  decide

theorem anyNilLitMember_characterization (xs : List NilOrStrMember) :
    anyNilLitMember xs = true ↔ NilOrStrMember.nilLit ∈ xs := by
  induction xs with
  | nil => simp [anyNilLitMember]
  | cons x xs ih =>
    cases x <;> simp [anyNilLitMember, ih]

theorem anyNilStrLitMember_characterization (xs : List NilOrStrMember) :
    anyNilStrLitMember xs = true ↔ NilOrStrMember.strLit ∈ xs := by
  induction xs with
  | nil => simp [anyNilStrLitMember]
  | cons x xs ih =>
    cases x <;> simp [anyNilStrLitMember, ih]

theorem include_literal_nil_string_characterization (xs : List NilOrStrMember) :
    nilAndStrHit xs = true ↔ NilOrStrMember.nilLit ∈ xs ∧ NilOrStrMember.strLit ∈ xs := by
  simp [nilAndStrHit, anyNilLitMember_characterization, anyNilStrLitMember_characterization]

/-- Restricted contract: extras-allowed array `include` of the `true` literal and one symbol literal holds when the encoded member list contains both; extras are allowed. The symbol name itself stays outside the verified subset. -/
inductive TrueOrSymMember where
  | trueLit : TrueOrSymMember
  | symLit : TrueOrSymMember
  | other : TrueOrSymMember
  deriving DecidableEq, Repr

def anyTrueSymTrueLitMember : List TrueOrSymMember → Bool
  | [] => false
  | .trueLit :: _ => true
  | _ :: xs => anyTrueSymTrueLitMember xs

def anyTrueSymLitMember : List TrueOrSymMember → Bool
  | [] => false
  | .symLit :: _ => true
  | _ :: xs => anyTrueSymLitMember xs

def trueAndSymHit (xs : List TrueOrSymMember) : Bool :=
  anyTrueSymTrueLitMember xs && anyTrueSymLitMember xs

theorem include_literal_true_symbol_pair_holds :
    trueAndSymHit [.trueLit, .symLit] = true := by
  decide

theorem include_literal_true_symbol_with_extra_holds :
    trueAndSymHit [.trueLit, .symLit, .other] = true := by
  decide

theorem include_literal_true_symbol_reversed_holds :
    trueAndSymHit [.symLit, .trueLit] = true := by
  decide

theorem true_only_unfaithful_for_include_literal_true_symbol :
    trueAndSymHit [.trueLit] = false := by
  decide

theorem symbol_only_unfaithful_for_include_literal_true_symbol :
    trueAndSymHit [.symLit] = false := by
  decide

theorem anyTrueSymTrueLitMember_characterization (xs : List TrueOrSymMember) :
    anyTrueSymTrueLitMember xs = true ↔ TrueOrSymMember.trueLit ∈ xs := by
  induction xs with
  | nil => simp [anyTrueSymTrueLitMember]
  | cons x xs ih =>
    cases x <;> simp [anyTrueSymTrueLitMember, ih]

theorem anyTrueSymLitMember_characterization (xs : List TrueOrSymMember) :
    anyTrueSymLitMember xs = true ↔ TrueOrSymMember.symLit ∈ xs := by
  induction xs with
  | nil => simp [anyTrueSymLitMember]
  | cons x xs ih =>
    cases x <;> simp [anyTrueSymLitMember, ih]

theorem include_literal_true_symbol_characterization (xs : List TrueOrSymMember) :
    trueAndSymHit xs = true ↔ TrueOrSymMember.trueLit ∈ xs ∧ TrueOrSymMember.symLit ∈ xs := by
  simp [trueAndSymHit, anyTrueSymTrueLitMember_characterization, anyTrueSymLitMember_characterization]

/-- Restricted contract: extras-allowed array `include` of the `false` literal and one symbol literal holds when the encoded member list contains both; extras are allowed. The symbol name itself stays outside the verified subset. -/
inductive FalseOrSymMember where
  | falseLit : FalseOrSymMember
  | symLit : FalseOrSymMember
  | other : FalseOrSymMember
  deriving DecidableEq, Repr

def anyFalseSymFalseLitMember : List FalseOrSymMember → Bool
  | [] => false
  | .falseLit :: _ => true
  | _ :: xs => anyFalseSymFalseLitMember xs

def anyFalseSymLitMember : List FalseOrSymMember → Bool
  | [] => false
  | .symLit :: _ => true
  | _ :: xs => anyFalseSymLitMember xs

def falseAndSymHit (xs : List FalseOrSymMember) : Bool :=
  anyFalseSymFalseLitMember xs && anyFalseSymLitMember xs

theorem include_literal_false_symbol_pair_holds :
    falseAndSymHit [.falseLit, .symLit] = true := by
  decide

theorem include_literal_false_symbol_with_extra_holds :
    falseAndSymHit [.falseLit, .symLit, .other] = true := by
  decide

theorem include_literal_false_symbol_reversed_holds :
    falseAndSymHit [.symLit, .falseLit] = true := by
  decide

theorem false_only_unfaithful_for_include_literal_false_symbol :
    falseAndSymHit [.falseLit] = false := by
  decide

theorem symbol_only_unfaithful_for_include_literal_false_symbol :
    falseAndSymHit [.symLit] = false := by
  decide

theorem anyFalseSymFalseLitMember_characterization (xs : List FalseOrSymMember) :
    anyFalseSymFalseLitMember xs = true ↔ FalseOrSymMember.falseLit ∈ xs := by
  induction xs with
  | nil => simp [anyFalseSymFalseLitMember]
  | cons x xs ih =>
    cases x <;> simp [anyFalseSymFalseLitMember, ih]

theorem anyFalseSymLitMember_characterization (xs : List FalseOrSymMember) :
    anyFalseSymLitMember xs = true ↔ FalseOrSymMember.symLit ∈ xs := by
  induction xs with
  | nil => simp [anyFalseSymLitMember]
  | cons x xs ih =>
    cases x <;> simp [anyFalseSymLitMember, ih]

theorem include_literal_false_symbol_characterization (xs : List FalseOrSymMember) :
    falseAndSymHit xs = true ↔ FalseOrSymMember.falseLit ∈ xs ∧ FalseOrSymMember.symLit ∈ xs := by
  simp [falseAndSymHit, anyFalseSymFalseLitMember_characterization, anyFalseSymLitMember_characterization]

/-- Restricted contract: extras-allowed array `include` of the `nil` literal and one symbol literal holds when the encoded member list contains both; extras are allowed. The symbol name itself stays outside the verified subset. -/
inductive NilOrSymMember where
  | nilLit : NilOrSymMember
  | symLit : NilOrSymMember
  | other : NilOrSymMember
  deriving DecidableEq, Repr

def anyNilSymNilLitMember : List NilOrSymMember → Bool
  | [] => false
  | .nilLit :: _ => true
  | _ :: xs => anyNilSymNilLitMember xs

def anyNilSymLitMember : List NilOrSymMember → Bool
  | [] => false
  | .symLit :: _ => true
  | _ :: xs => anyNilSymLitMember xs

def nilAndSymHit (xs : List NilOrSymMember) : Bool :=
  anyNilSymNilLitMember xs && anyNilSymLitMember xs

theorem include_literal_nil_symbol_pair_holds :
    nilAndSymHit [.nilLit, .symLit] = true := by
  decide

theorem include_literal_nil_symbol_with_extra_holds :
    nilAndSymHit [.nilLit, .symLit, .other] = true := by
  decide

theorem include_literal_nil_symbol_reversed_holds :
    nilAndSymHit [.symLit, .nilLit] = true := by
  decide

theorem nil_only_unfaithful_for_include_literal_nil_symbol :
    nilAndSymHit [.nilLit] = false := by
  decide

theorem symbol_only_unfaithful_for_include_literal_nil_symbol :
    nilAndSymHit [.symLit] = false := by
  decide

theorem anyNilSymNilLitMember_characterization (xs : List NilOrSymMember) :
    anyNilSymNilLitMember xs = true ↔ NilOrSymMember.nilLit ∈ xs := by
  induction xs with
  | nil => simp [anyNilSymNilLitMember]
  | cons x xs ih =>
    cases x <;> simp [anyNilSymNilLitMember, ih]

theorem anyNilSymLitMember_characterization (xs : List NilOrSymMember) :
    anyNilSymLitMember xs = true ↔ NilOrSymMember.symLit ∈ xs := by
  induction xs with
  | nil => simp [anyNilSymLitMember]
  | cons x xs ih =>
    cases x <;> simp [anyNilSymLitMember, ih]

theorem include_literal_nil_symbol_characterization (xs : List NilOrSymMember) :
    nilAndSymHit xs = true ↔ NilOrSymMember.nilLit ∈ xs ∧ NilOrSymMember.symLit ∈ xs := by
  simp [nilAndSymHit, anyNilSymNilLitMember_characterization, anyNilSymLitMember_characterization]

/-- Restricted contract: extras-allowed array `include` of the `true` literal holds when the encoded member list contains the needle; extras are allowed. -/
inductive TrueMember where
  | hit : TrueMember
  | miss : TrueMember
  deriving DecidableEq, Repr

def anyTrueNeedleHit : List TrueMember → Bool
  | [] => false
  | .hit :: _ => true
  | .miss :: xs => anyTrueNeedleHit xs

theorem include_literal_true_singleton_holds :
    anyTrueNeedleHit [.hit] = true := by
  decide

theorem include_literal_true_with_extra_holds :
    anyTrueNeedleHit [.hit, .miss] = true := by
  decide

theorem include_literal_true_reversed_holds :
    anyTrueNeedleHit [.miss, .hit] = true := by
  decide

theorem missing_needle_unfaithful_for_include_literal_true :
    anyTrueNeedleHit [.miss] = false := by
  decide

theorem empty_unfaithful_for_include_literal_true :
    anyTrueNeedleHit [] = false := by
  decide

theorem include_literal_true_characterization (xs : List TrueMember) :
    anyTrueNeedleHit xs = true ↔ TrueMember.hit ∈ xs := by
  induction xs with
  | nil => simp [anyTrueNeedleHit]
  | cons x xs ih =>
    cases x <;> simp [anyTrueNeedleHit, ih]

/-- Restricted contract: extras-allowed array `include` of the `false` literal holds when the encoded member list contains the needle; extras are allowed. `nil` does not satisfy this contract. -/
inductive FalseMember where
  | hit : FalseMember
  | miss : FalseMember
  deriving DecidableEq, Repr

def anyFalseNeedleHit : List FalseMember → Bool
  | [] => false
  | .hit :: _ => true
  | .miss :: xs => anyFalseNeedleHit xs

theorem include_literal_false_singleton_holds :
    anyFalseNeedleHit [.hit] = true := by
  decide

theorem include_literal_false_with_extra_holds :
    anyFalseNeedleHit [.hit, .miss] = true := by
  decide

theorem include_literal_false_reversed_holds :
    anyFalseNeedleHit [.miss, .hit] = true := by
  decide

theorem missing_needle_unfaithful_for_include_literal_false :
    anyFalseNeedleHit [.miss] = false := by
  decide

theorem empty_unfaithful_for_include_literal_false :
    anyFalseNeedleHit [] = false := by
  decide

theorem include_literal_false_characterization (xs : List FalseMember) :
    anyFalseNeedleHit xs = true ↔ FalseMember.hit ∈ xs := by
  induction xs with
  | nil => simp [anyFalseNeedleHit]
  | cons x xs ih =>
    cases x <;> simp [anyFalseNeedleHit, ih]

/-- Restricted contract: extras-allowed array `include` of the `nil` literal holds when the encoded member list contains the needle; extras are allowed. `false` does not satisfy this contract. -/
inductive NilLiteralMember where
  | hit : NilLiteralMember
  | miss : NilLiteralMember
  deriving DecidableEq, Repr

def anyNilLiteralNeedleHit : List NilLiteralMember → Bool
  | [] => false
  | .hit :: _ => true
  | .miss :: xs => anyNilLiteralNeedleHit xs

theorem include_nil_literal_singleton_holds :
    anyNilLiteralNeedleHit [.hit] = true := by
  decide

theorem include_nil_literal_with_extra_holds :
    anyNilLiteralNeedleHit [.hit, .miss] = true := by
  decide

theorem include_nil_literal_reversed_holds :
    anyNilLiteralNeedleHit [.miss, .hit] = true := by
  decide

theorem missing_needle_unfaithful_for_include_nil_literal :
    anyNilLiteralNeedleHit [.miss] = false := by
  decide

theorem empty_unfaithful_for_include_nil_literal :
    anyNilLiteralNeedleHit [] = false := by
  decide

theorem include_nil_literal_characterization (xs : List NilLiteralMember) :
    anyNilLiteralNeedleHit xs = true ↔ NilLiteralMember.hit ∈ xs := by
  induction xs with
  | nil => simp [anyNilLiteralNeedleHit]
  | cons x xs ih =>
    cases x <;> simp [anyNilLiteralNeedleHit, ih]

/-- Restricted contract: `include(true, be_falsey)` holds when the array has at least one `true` member and one `false` or `nil` member; extras are allowed. -/
def anyFalseyTrueMember : List LiteralOrTrueNil → Bool
  | [] => false
  | x :: xs => isFalseyTrueMember x || anyFalseyTrueMember xs

def includeTrueFalseyHolds (xs : List LiteralOrTrueNil) : Bool :=
  anyTrueMember xs && anyFalseyTrueMember xs

theorem include_true_falsey_false_pair_holds :
    includeTrueFalseyHolds [.tru, .fls] = true := by
  decide

theorem include_true_falsey_nil_pair_holds :
    includeTrueFalseyHolds [.tru, .nilv] = true := by
  decide

theorem include_true_falsey_reversed_holds :
    includeTrueFalseyHolds [.fls, .tru] = true := by
  decide

theorem include_true_falsey_with_extra_holds :
    includeTrueFalseyHolds [.tru, .fls, .int 1] = true := by
  decide

theorem true_only_unfaithful_for_include_true_falsey :
    includeTrueFalseyHolds [.tru] = false := by
  decide

theorem false_nil_unfaithful_for_include_true_falsey :
    includeTrueFalseyHolds [.fls, .nilv] = false := by
  decide

theorem include_true_falsey_characterization (xs : List LiteralOrTrueNil) :
    includeTrueFalseyHolds xs = true ↔ anyTrueMember xs = true ∧ anyFalseyTrueMember xs = true := by
  simp [includeTrueFalseyHolds]

inductive TrueOrTruthy where
  | int : Int → TrueOrTruthy
  | tru : TrueOrTruthy
  | str : TrueOrTruthy
  | fls : TrueOrTruthy
  | nilv : TrueOrTruthy
  deriving DecidableEq, Repr

def isTrueTruthyMember : TrueOrTruthy → Bool
  | .tru => true
  | .int _ => false
  | .str => false
  | .fls => false
  | .nilv => false

def isTruthyTrueMember : TrueOrTruthy → Bool
  | .int _ => true
  | .tru => true
  | .str => true
  | .fls => false
  | .nilv => false

/-- Restricted contract: `contain_exactly(true, be_truthy)` holds when one member is `true` and the other is truthy. `true` itself is truthy. -/
def containTrueTruthyHolds (xs : List TrueOrTruthy) : Bool :=
  match xs with
  | [a, b] => (isTrueTruthyMember a && isTruthyTrueMember b) || (isTrueTruthyMember b && isTruthyTrueMember a)
  | _ => false

theorem contain_true_truthy_int_pair_holds :
    containTrueTruthyHolds [.tru, .int 1] = true := by
  decide

theorem contain_true_truthy_both_true_holds :
    containTrueTruthyHolds [.tru, .tru] = true := by
  decide

theorem contain_true_truthy_zero_other_holds :
    containTrueTruthyHolds [.tru, .int 0] = true := by
  decide

theorem contain_true_truthy_string_other_holds :
    containTrueTruthyHolds [.tru, .str] = true := by
  decide

theorem contain_true_truthy_reversed_holds :
    containTrueTruthyHolds [.int 1, .tru] = true := by
  decide

theorem true_only_unfaithful_for_true_truthy :
    containTrueTruthyHolds [.tru] = false := by
  decide

theorem false_other_unfaithful_for_true_truthy :
    containTrueTruthyHolds [.tru, .fls] = false := by
  decide

theorem nil_other_unfaithful_for_true_truthy :
    containTrueTruthyHolds [.tru, .nilv] = false := by
  decide

theorem missing_true_unfaithful_for_true_truthy :
    containTrueTruthyHolds [.int 1, .str] = false := by
  decide

theorem extra_member_unfaithful_for_true_truthy :
    containTrueTruthyHolds [.tru, .int 1, .int 0] = false := by
  decide

theorem contain_true_truthy_characterization (xs : List TrueOrTruthy) :
    containTrueTruthyHolds xs = true ↔
      ∃ a b, xs = [a, b] ∧
        ((isTrueTruthyMember a && isTruthyTrueMember b) = true ∨
          (isTrueTruthyMember b && isTruthyTrueMember a) = true) := by
  cases xs with
  | nil => simp [containTrueTruthyHolds]
  | cons a tail =>
    cases tail with
    | nil => simp [containTrueTruthyHolds]
    | cons b rest =>
      cases rest with
      | cons c rest => simp [containTrueTruthyHolds]
      | nil =>
        constructor
        · intro h
          exact ⟨a, b, rfl, by simpa [containTrueTruthyHolds] using h⟩
        · rintro ⟨a', b', heq, h⟩
          injection heq with ha hb
          cases hb
          simpa [containTrueTruthyHolds, ha] using h

/-- Restricted contract: `include(false, be_nil)` holds when the array has at least one `false` member and one `nil` member; extras are allowed. -/
def anyNilMember : List LiteralOrFalsey → Bool
  | [] => false
  | x :: xs => isNilMember x || anyNilMember xs

def includeFalseNilHolds (xs : List LiteralOrFalsey) : Bool :=
  anyFalseMember xs && anyNilMember xs

theorem include_false_nil_pair_holds :
    includeFalseNilHolds [.falseyFalse, .falseyNil] = true := by
  decide

theorem include_false_nil_reversed_holds :
    includeFalseNilHolds [.falseyNil, .falseyFalse] = true := by
  decide

theorem include_false_nil_with_extra_holds :
    includeFalseNilHolds [.falseyFalse, .falseyNil, .int 1] = true := by
  decide

theorem false_only_unfaithful_for_include_false_nil :
    includeFalseNilHolds [.falseyFalse] = false := by
  decide

theorem nil_only_unfaithful_for_include_false_nil :
    includeFalseNilHolds [.falseyNil] = false := by
  decide

theorem both_false_unfaithful_for_include_false_nil :
    includeFalseNilHolds [.falseyFalse, .falseyFalse] = false := by
  decide

theorem include_false_nil_characterization (xs : List LiteralOrFalsey) :
    includeFalseNilHolds xs = true ↔ anyFalseMember xs = true ∧ anyNilMember xs = true := by
  simp [includeFalseNilHolds]

/-- Restricted contract: `include(false, nil)` holds on the same arrays as `include(false, be_nil)`; the matcher encoding stays distinct. -/
def includeFalseNilLiteralsHolds (xs : List LiteralOrFalsey) : Bool :=
  includeFalseNilHolds xs

theorem include_false_nil_literals_pair_holds :
    includeFalseNilLiteralsHolds [.falseyFalse, .falseyNil] = true := by
  decide

theorem include_false_nil_literals_with_extra_holds :
    includeFalseNilLiteralsHolds [.falseyFalse, .falseyNil, .int 1] = true := by
  decide

theorem false_only_unfaithful_for_include_false_nil_literals :
    includeFalseNilLiteralsHolds [.falseyFalse] = false := by
  decide

theorem include_false_nil_literals_characterization (xs : List LiteralOrFalsey) :
    includeFalseNilLiteralsHolds xs = true ↔ includeFalseNilHolds xs = true := by
  simp [includeFalseNilLiteralsHolds]

/-- Restricted contract: `contain_exactly(be_falsey, be_falsey)` holds on every size-2 array whose members are `false` or `nil`. -/
def containFalseyFalseyHolds (xs : List LiteralOrFalsey) : Bool :=
  match xs with
  | [a, b] => isLiteralFalsey a && isLiteralFalsey b
  | _ => false

theorem contain_falsey_falsey_pair_holds :
    containFalseyFalseyHolds [.falseyFalse, .falseyFalse] = true := by
  decide

theorem contain_falsey_falsey_nil_holds :
    containFalseyFalseyHolds [.falseyNil, .falseyNil] = true := by
  decide

theorem contain_falsey_falsey_mixed_holds :
    containFalseyFalseyHolds [.falseyFalse, .falseyNil] = true := by
  decide

theorem zero_other_unfaithful_for_falsey_falsey :
    containFalseyFalseyHolds [.falseyNil, .int 0] = false := by
  decide

theorem extra_member_unfaithful_for_falsey_falsey :
    containFalseyFalseyHolds [.falseyFalse, .falseyNil, .falseyFalse] = false := by
  decide

theorem contain_falsey_falsey_characterization (xs : List LiteralOrFalsey) :
    containFalseyFalseyHolds xs = true ↔
      xs = [.falseyFalse, .falseyFalse] ∨ xs = [.falseyFalse, .falseyNil] ∨
        xs = [.falseyNil, .falseyFalse] ∨ xs = [.falseyNil, .falseyNil] := by
  cases xs with
  | nil => simp [containFalseyFalseyHolds]
  | cons a tail =>
    cases tail with
    | nil => simp [containFalseyFalseyHolds]
    | cons b rest =>
      cases rest with
      | cons c rest => simp [containFalseyFalseyHolds]
      | nil =>
        cases a <;> cases b <;> simp [containFalseyFalseyHolds, isLiteralFalsey]

/-- Restricted encoding: integer literal or another truthy, `false`, or `nil` member for `contain_exactly(lit, be_truthy)`. -/
inductive LiteralOrTruthy where
  | lit : Int → LiteralOrTruthy
  | tru : LiteralOrTruthy
  | fls : LiteralOrTruthy
  | nilv : LiteralOrTruthy
  deriving DecidableEq, Repr

def isTruthyMember : LiteralOrTruthy → Bool
  | .lit _ => true
  | .tru => true
  | .fls => false
  | .nilv => false

def isNilTruthyMember : LiteralOrTruthy → Bool
  | .nilv => true
  | .lit _ => false
  | .tru => false
  | .fls => false

/-- Restricted contract: `contain_exactly(nil, be_truthy)` holds when one member is `nil` and the other is truthy. `nil` itself is not truthy. -/
def containNilTruthyHolds (xs : List LiteralOrTruthy) : Bool :=
  match xs with
  | [a, b] => (isNilTruthyMember a && isTruthyMember b) || (isNilTruthyMember b && isTruthyMember a)
  | _ => false

theorem contain_nil_truthy_int_pair_holds :
    containNilTruthyHolds [.nilv, .lit 1] = true := by
  decide

theorem contain_nil_truthy_true_other_holds :
    containNilTruthyHolds [.nilv, .tru] = true := by
  decide

theorem contain_nil_truthy_reversed_holds :
    containNilTruthyHolds [.lit 1, .nilv] = true := by
  decide

theorem both_nil_unfaithful_for_nil_truthy :
    containNilTruthyHolds [.nilv, .nilv] = false := by
  decide

theorem false_other_unfaithful_for_nil_truthy :
    containNilTruthyHolds [.nilv, .fls] = false := by
  decide

theorem missing_nil_unfaithful_for_nil_truthy :
    containNilTruthyHolds [.lit 1, .tru] = false := by
  decide

theorem extra_member_unfaithful_for_nil_truthy :
    containNilTruthyHolds [.nilv, .lit 1, .lit 0] = false := by
  decide

theorem contain_nil_truthy_characterization (xs : List LiteralOrTruthy) :
    containNilTruthyHolds xs = true ↔
      ∃ a b, xs = [a, b] ∧
        ((isNilTruthyMember a && isTruthyMember b) = true ∨
          (isNilTruthyMember b && isTruthyMember a) = true) := by
  cases xs with
  | nil => simp [containNilTruthyHolds]
  | cons a tail =>
    cases tail with
    | nil => simp [containNilTruthyHolds]
    | cons b rest =>
      cases rest with
      | cons c rest => simp [containNilTruthyHolds]
      | nil =>
        constructor
        · intro h
          exact ⟨a, b, rfl, by simpa [containNilTruthyHolds] using h⟩
        · rintro ⟨a', b', heq, h⟩
          injection heq with ha hb
          cases hb
          simpa [containNilTruthyHolds, ha] using h

def anyNilTruthyMember : List LiteralOrTruthy → Bool
  | [] => false
  | x :: xs => isNilTruthyMember x || anyNilTruthyMember xs

def anyTruthyNilMember : List LiteralOrTruthy → Bool
  | [] => false
  | x :: xs => isTruthyMember x || anyTruthyNilMember xs

/-- Restricted contract: `include(nil, be_truthy)` holds when the array has at least one `nil` member and one truthy member; extras are allowed. `nil` itself is not truthy. -/
def includeNilTruthyHolds (xs : List LiteralOrTruthy) : Bool :=
  anyNilTruthyMember xs && anyTruthyNilMember xs

theorem include_nil_truthy_int_pair_holds :
    includeNilTruthyHolds [.nilv, .lit 1] = true := by
  decide

theorem include_nil_truthy_reversed_holds :
    includeNilTruthyHolds [.lit 1, .nilv] = true := by
  decide

theorem include_nil_truthy_with_extra_holds :
    includeNilTruthyHolds [.nilv, .lit 1, .lit 0] = true := by
  decide

theorem nil_only_unfaithful_for_include_nil_truthy :
    includeNilTruthyHolds [.nilv] = false := by
  decide

theorem both_nil_unfaithful_for_include_nil_truthy :
    includeNilTruthyHolds [.nilv, .nilv] = false := by
  decide

theorem false_other_unfaithful_for_include_nil_truthy :
    includeNilTruthyHolds [.nilv, .fls] = false := by
  decide

theorem include_nil_truthy_characterization (xs : List LiteralOrTruthy) :
    includeNilTruthyHolds xs = true ↔ anyNilTruthyMember xs = true ∧ anyTruthyNilMember xs = true := by
  simp [includeNilTruthyHolds]

def isFalseTruthyMember : LiteralOrTruthy → Bool
  | .fls => true
  | .lit _ => false
  | .tru => false
  | .nilv => false

/-- Restricted contract: `contain_exactly(false, be_truthy)` holds when one member is `false` and the other is truthy. `false` itself is not truthy. -/
def containFalseTruthyHolds (xs : List LiteralOrTruthy) : Bool :=
  match xs with
  | [a, b] => (isFalseTruthyMember a && isTruthyMember b) || (isFalseTruthyMember b && isTruthyMember a)
  | _ => false

theorem contain_false_truthy_int_pair_holds :
    containFalseTruthyHolds [.fls, .lit 1] = true := by
  decide

theorem contain_false_truthy_true_other_holds :
    containFalseTruthyHolds [.fls, .tru] = true := by
  decide

theorem contain_false_truthy_reversed_holds :
    containFalseTruthyHolds [.lit 1, .fls] = true := by
  decide

theorem both_false_unfaithful_for_false_truthy :
    containFalseTruthyHolds [.fls, .fls] = false := by
  decide

theorem nil_other_unfaithful_for_false_truthy :
    containFalseTruthyHolds [.fls, .nilv] = false := by
  decide

theorem missing_false_unfaithful_for_false_truthy :
    containFalseTruthyHolds [.lit 1, .tru] = false := by
  decide

theorem extra_member_unfaithful_for_false_truthy :
    containFalseTruthyHolds [.fls, .lit 1, .lit 0] = false := by
  decide

theorem contain_false_truthy_characterization (xs : List LiteralOrTruthy) :
    containFalseTruthyHolds xs = true ↔
      ∃ a b, xs = [a, b] ∧
        ((isFalseTruthyMember a && isTruthyMember b) = true ∨
          (isFalseTruthyMember b && isTruthyMember a) = true) := by
  cases xs with
  | nil => simp [containFalseTruthyHolds]
  | cons a tail =>
    cases tail with
    | nil => simp [containFalseTruthyHolds]
    | cons b rest =>
      cases rest with
      | cons c rest => simp [containFalseTruthyHolds]
      | nil =>
        constructor
        · intro h
          exact ⟨a, b, rfl, by simpa [containFalseTruthyHolds] using h⟩
        · rintro ⟨a', b', heq, h⟩
          injection heq with ha hb
          cases hb
          simpa [containFalseTruthyHolds, ha] using h

def anyFalseTruthyMember : List LiteralOrTruthy → Bool
  | [] => false
  | x :: xs => isFalseTruthyMember x || anyFalseTruthyMember xs

def anyTruthyFalseMember : List LiteralOrTruthy → Bool
  | [] => false
  | x :: xs => isTruthyMember x || anyTruthyFalseMember xs

/-- Restricted contract: `include(false, be_truthy)` holds when the array has at least one `false` member and one truthy member; extras are allowed. `false` itself is not truthy. -/
def includeFalseTruthyHolds (xs : List LiteralOrTruthy) : Bool :=
  anyFalseTruthyMember xs && anyTruthyFalseMember xs

theorem include_false_truthy_int_pair_holds :
    includeFalseTruthyHolds [.fls, .lit 1] = true := by
  decide

theorem include_false_truthy_reversed_holds :
    includeFalseTruthyHolds [.lit 1, .fls] = true := by
  decide

theorem include_false_truthy_with_extra_holds :
    includeFalseTruthyHolds [.fls, .lit 1, .lit 0] = true := by
  decide

theorem false_only_unfaithful_for_include_false_truthy :
    includeFalseTruthyHolds [.fls] = false := by
  decide

theorem both_false_unfaithful_for_include_false_truthy :
    includeFalseTruthyHolds [.fls, .fls] = false := by
  decide

theorem nil_other_unfaithful_for_include_false_truthy :
    includeFalseTruthyHolds [.fls, .nilv] = false := by
  decide

theorem include_false_truthy_characterization (xs : List LiteralOrTruthy) :
    includeFalseTruthyHolds xs = true ↔ anyFalseTruthyMember xs = true ∧ anyTruthyFalseMember xs = true := by
  simp [includeFalseTruthyHolds]

def isFalseyTruthyMember : LiteralOrTruthy → Bool
  | .fls => true
  | .nilv => true
  | .lit _ => false
  | .tru => false

/-- Restricted contract: `contain_exactly(be_truthy, be_falsey)` holds when one member is truthy and the other is falsey. `0` is truthy and is not falsey. -/
def containTruthyFalseyHolds (xs : List LiteralOrTruthy) : Bool :=
  match xs with
  | [a, b] => (isTruthyMember a && isFalseyTruthyMember b) || (isTruthyMember b && isFalseyTruthyMember a)
  | _ => false

theorem contain_truthy_falsey_int_pair_holds :
    containTruthyFalseyHolds [.lit 1, .fls] = true := by
  decide

theorem contain_truthy_falsey_nil_other_holds :
    containTruthyFalseyHolds [.lit 1, .nilv] = true := by
  decide

theorem contain_truthy_falsey_reversed_holds :
    containTruthyFalseyHolds [.fls, .lit 1] = true := by
  decide

theorem both_truthy_unfaithful_for_truthy_falsey :
    containTruthyFalseyHolds [.lit 1, .lit 0] = false := by
  decide

theorem both_falsey_unfaithful_for_truthy_falsey :
    containTruthyFalseyHolds [.fls, .nilv] = false := by
  decide

theorem missing_falsey_unfaithful_for_truthy_falsey :
    containTruthyFalseyHolds [.lit 1, .tru] = false := by
  decide

theorem extra_member_unfaithful_for_truthy_falsey :
    containTruthyFalseyHolds [.lit 1, .fls, .lit 0] = false := by
  decide

theorem contain_truthy_falsey_characterization (xs : List LiteralOrTruthy) :
    containTruthyFalseyHolds xs = true ↔
      ∃ a b, xs = [a, b] ∧
        ((isTruthyMember a && isFalseyTruthyMember b) = true ∨
          (isTruthyMember b && isFalseyTruthyMember a) = true) := by
  cases xs with
  | nil => simp [containTruthyFalseyHolds]
  | cons a tail =>
    cases tail with
    | nil => simp [containTruthyFalseyHolds]
    | cons b rest =>
      cases rest with
      | cons c rest => simp [containTruthyFalseyHolds]
      | nil =>
        constructor
        · intro h
          exact ⟨a, b, rfl, by simpa [containTruthyFalseyHolds] using h⟩
        · rintro ⟨a', b', heq, h⟩
          injection heq with ha hb
          cases hb
          simpa [containTruthyFalseyHolds, ha] using h

def anyTruthyFalseyMember : List LiteralOrTruthy → Bool
  | [] => false
  | x :: xs => isTruthyMember x || anyTruthyFalseyMember xs

def anyFalseyTruthyMember : List LiteralOrTruthy → Bool
  | [] => false
  | x :: xs => isFalseyTruthyMember x || anyFalseyTruthyMember xs

/-- Restricted contract: `include(be_truthy, be_falsey)` holds when the array has at least one truthy member and one falsey member; extras are allowed. `0` is truthy and is not falsey. -/
def includeTruthyFalseyHolds (xs : List LiteralOrTruthy) : Bool :=
  anyTruthyFalseyMember xs && anyFalseyTruthyMember xs

theorem include_truthy_falsey_int_pair_holds :
    includeTruthyFalseyHolds [.lit 1, .fls] = true := by
  decide

theorem include_truthy_falsey_reversed_holds :
    includeTruthyFalseyHolds [.fls, .lit 1] = true := by
  decide

theorem include_truthy_falsey_with_extra_holds :
    includeTruthyFalseyHolds [.lit 1, .fls, .lit 0] = true := by
  decide

theorem truthy_only_unfaithful_for_include_truthy_falsey :
    includeTruthyFalseyHolds [.lit 1] = false := by
  decide

theorem both_truthy_unfaithful_for_include_truthy_falsey :
    includeTruthyFalseyHolds [.lit 1, .lit 0] = false := by
  decide

theorem both_falsey_unfaithful_for_include_truthy_falsey :
    includeTruthyFalseyHolds [.fls, .nilv] = false := by
  decide

theorem include_truthy_falsey_characterization (xs : List LiteralOrTruthy) :
    includeTruthyFalseyHolds xs = true ↔ anyTruthyFalseyMember xs = true ∧ anyFalseyTruthyMember xs = true := by
  simp [includeTruthyFalseyHolds]

/-- Restricted contract: `contain_exactly(be_truthy, be_truthy)` holds when the array has exactly two truthy members. `0` is truthy. One member cannot satisfy both matchers. -/
def containTruthyTruthyHolds (xs : List LiteralOrTruthy) : Bool :=
  match xs with
  | [a, b] => isTruthyMember a && isTruthyMember b
  | _ => false

theorem contain_truthy_truthy_int_pair_holds :
    containTruthyTruthyHolds [.lit 1, .lit 0] = true := by
  decide

theorem contain_truthy_truthy_reversed_holds :
    containTruthyTruthyHolds [.lit 0, .lit 1] = true := by
  decide

theorem contain_truthy_truthy_both_true_holds :
    containTruthyTruthyHolds [.tru, .tru] = true := by
  decide

theorem missing_second_unfaithful_for_truthy_truthy :
    containTruthyTruthyHolds [.lit 1] = false := by
  decide

theorem false_other_unfaithful_for_truthy_truthy :
    containTruthyTruthyHolds [.lit 1, .fls] = false := by
  decide

theorem nil_other_unfaithful_for_truthy_truthy :
    containTruthyTruthyHolds [.lit 1, .nilv] = false := by
  decide

theorem extra_member_unfaithful_for_truthy_truthy :
    containTruthyTruthyHolds [.lit 1, .lit 0, .tru] = false := by
  decide

theorem contain_truthy_truthy_characterization (xs : List LiteralOrTruthy) :
    containTruthyTruthyHolds xs = true ↔
      ∃ a b, xs = [a, b] ∧ isTruthyMember a = true ∧ isTruthyMember b = true := by
  cases xs with
  | nil => simp [containTruthyTruthyHolds]
  | cons a tail =>
    cases tail with
    | nil => simp [containTruthyTruthyHolds]
    | cons b rest =>
      cases rest with
      | cons c rest => simp [containTruthyTruthyHolds]
      | nil =>
        constructor
        · intro h
          have h' : isTruthyMember a = true ∧ isTruthyMember b = true := by
            simpa [containTruthyTruthyHolds] using h
          exact ⟨a, b, rfl, h'.1, h'.2⟩
        · rintro ⟨a', b', heq, ha, hb⟩
          injection heq with haeq hbeq
          cases hbeq
          simpa [containTruthyTruthyHolds, haeq] using And.intro ha hb

/-- Restricted contract: `contain_exactly(be_truthy, be_nil)` holds when one member is `nil` and the other is truthy. Distinct matcher encoding from `contain_exactly(nil, be_truthy)`. -/
def containBeNilTruthyHolds (xs : List LiteralOrTruthy) : Bool :=
  match xs with
  | [a, b] => (isNilTruthyMember a && isTruthyMember b) || (isNilTruthyMember b && isTruthyMember a)
  | _ => false

theorem contain_be_nil_truthy_int_pair_holds :
    containBeNilTruthyHolds [.lit 1, .nilv] = true := by
  decide

theorem contain_be_nil_truthy_reversed_holds :
    containBeNilTruthyHolds [.nilv, .lit 1] = true := by
  decide

theorem contain_be_nil_truthy_true_other_holds :
    containBeNilTruthyHolds [.tru, .nilv] = true := by
  decide

theorem both_nil_unfaithful_for_be_nil_truthy :
    containBeNilTruthyHolds [.nilv, .nilv] = false := by
  decide

theorem false_other_unfaithful_for_be_nil_truthy :
    containBeNilTruthyHolds [.lit 1, .fls] = false := by
  decide

theorem missing_nil_unfaithful_for_be_nil_truthy :
    containBeNilTruthyHolds [.lit 1, .tru] = false := by
  decide

theorem extra_member_unfaithful_for_be_nil_truthy :
    containBeNilTruthyHolds [.lit 1, .nilv, .lit 0] = false := by
  decide

theorem contain_be_nil_truthy_characterization (xs : List LiteralOrTruthy) :
    containBeNilTruthyHolds xs = true ↔
      ∃ a b, xs = [a, b] ∧ ((isNilTruthyMember a = true ∧ isTruthyMember b = true) ∨
        (isNilTruthyMember b = true ∧ isTruthyMember a = true)) := by
  cases xs with
  | nil => simp [containBeNilTruthyHolds]
  | cons a tail =>
    cases tail with
    | nil => simp [containBeNilTruthyHolds]
    | cons b rest =>
      cases rest with
      | cons c rest => simp [containBeNilTruthyHolds]
      | nil =>
        constructor
        · intro h
          have h' : (isNilTruthyMember a = true ∧ isTruthyMember b = true) ∨
              (isNilTruthyMember b = true ∧ isTruthyMember a = true) := by
            simpa [containBeNilTruthyHolds] using h
          exact ⟨a, b, rfl, h'⟩
        · rintro ⟨a', b', heq, hpair⟩
          injection heq with haeq hbeq
          cases hbeq
          simpa [containBeNilTruthyHolds, haeq] using hpair

/-- Restricted contract: `include(be_truthy, be_nil)` holds when the array has at least one truthy member and one `nil` member; extras are allowed. Distinct matcher encoding from `include(nil, be_truthy)`. -/
def includeBeNilTruthyHolds (xs : List LiteralOrTruthy) : Bool :=
  anyNilTruthyMember xs && anyTruthyNilMember xs

theorem include_be_nil_truthy_int_pair_holds :
    includeBeNilTruthyHolds [.lit 1, .nilv] = true := by
  decide

theorem include_be_nil_truthy_reversed_holds :
    includeBeNilTruthyHolds [.nilv, .lit 1] = true := by
  decide

theorem include_be_nil_truthy_with_extra_holds :
    includeBeNilTruthyHolds [.lit 1, .nilv, .lit 0] = true := by
  decide

theorem nil_only_unfaithful_for_include_be_nil_truthy :
    includeBeNilTruthyHolds [.nilv] = false := by
  decide

theorem both_nil_unfaithful_for_include_be_nil_truthy :
    includeBeNilTruthyHolds [.nilv, .nilv] = false := by
  decide

theorem missing_nil_unfaithful_for_include_be_nil_truthy :
    includeBeNilTruthyHolds [.lit 1] = false := by
  decide

theorem include_be_nil_truthy_characterization (xs : List LiteralOrTruthy) :
    includeBeNilTruthyHolds xs = true ↔ anyNilTruthyMember xs = true ∧ anyTruthyNilMember xs = true := by
  simp [includeBeNilTruthyHolds]

def isLitMember (lit : Int) : LiteralOrTruthy → Bool
  | .lit n => n == lit
  | .tru => false
  | .fls => false
  | .nilv => false

/-- Restricted contract: `contain_exactly(lit, be_truthy)` holds when one integer member is `lit` and the other is truthy. `0` is truthy. -/
def containLiteralTruthyHolds (lit : Int) (xs : List LiteralOrTruthy) : Bool :=
  match xs with
  | [a, b] => (isLitMember lit a && isTruthyMember b) || (isLitMember lit b && isTruthyMember a)
  | _ => false

theorem contain_literal_truthy_int_pair_holds :
    containLiteralTruthyHolds 1 [.lit 1, .lit 2] = true := by
  decide

theorem contain_literal_truthy_zero_other_holds :
    containLiteralTruthyHolds 1 [.lit 1, .lit 0] = true := by
  decide

theorem contain_literal_truthy_string_other_holds :
    containLiteralTruthyHolds 1 [.lit 1, .tru] = true := by
  decide

theorem contain_literal_truthy_reversed_holds :
    containLiteralTruthyHolds 1 [.lit 2, .lit 1] = true := by
  decide

theorem contain_literal_truthy_dup_holds :
    containLiteralTruthyHolds 1 [.lit 1, .lit 1] = true := by
  decide

theorem false_other_unfaithful_for_literal_truthy :
    containLiteralTruthyHolds 1 [.lit 1, .fls] = false := by
  decide

theorem nil_other_unfaithful_for_literal_truthy :
    containLiteralTruthyHolds 1 [.lit 1, .nilv] = false := by
  decide

theorem missing_literal_unfaithful_for_literal_truthy :
    containLiteralTruthyHolds 1 [.lit 2, .lit 3] = false := by
  decide

theorem extra_member_unfaithful_for_literal_truthy :
    containLiteralTruthyHolds 1 [.lit 1, .lit 2, .lit 0] = false := by
  decide

theorem zero_literal_truthy_pair_holds :
    containLiteralTruthyHolds 0 [.lit 0, .lit 0] = true := by
  decide

theorem negative_literal_truthy_pair_holds :
    containLiteralTruthyHolds (-1) [.lit (-1), .tru] = true := by
  decide

/-- Restricted contract: `yield_with_no_args` holds only when the observed yielded arguments are empty. -/
def yieldNoArgsHolds (args : List Int) : Bool :=
  args.isEmpty

theorem yield_no_args_faithful_iff (args : List Int) :
    yieldNoArgsHolds args = true ↔ args = [] := by
  simp [yieldNoArgsHolds]

theorem yielded_arg_unfaithful_for_no_args :
    yieldNoArgsHolds [1] = false := by
  decide

theorem permutation_counts_agree (x y : Int) :
    sameCounts [x, y] [y, x] = true := by
  by_cases h : x = y
  · simp [sameCounts, h]
  · have hyx : y ≠ x := Ne.symm h
    simp [sameCounts, List.count, h, hyx]

theorem inverted_extracted_expected_unfaithful (src : LiteralEq) (observed : Bool)
    (same : src.expected = observed) (positive : src.positive = true) :
    extractedPass { extractLiteralEq src with expected := !src.expected } observed = false := by
  cases src with
  | mk arg expected pos =>
    simp [extractLiteralEq, extractedPass] at *
    cases expected <;> cases observed <;> simp_all

/-- Restricted Minitest contract: `assert_nil`/`refute_nil` faithfully reflect `nil?`
with positive/negative polarity. -/
def minitestNilFaithful (isNil positive passed : Bool) : Bool :=
  passed == (if positive then isNil else !isNil)

theorem minitest_nil_faithful_iff (isNil positive passed : Bool) :
    minitestNilFaithful isNil positive passed = true ↔
      passed = (if positive then isNil else !isNil) := by
  cases passed <;> cases positive <;> cases isNil <;> simp [minitestNilFaithful]

theorem false_unfaithful_for_assert_nil :
    minitestNilFaithful false true true = false := by
  decide

theorem nil_unfaithful_for_refute_nil :
    minitestNilFaithful true false true = false := by
  decide

/-- Restricted integer Minitest contract: `assert_in_delta`/`refute_in_delta`
hold when the absolute distance is within the tolerance for positive polarity,
and outside it for negative polarity. -/
def minitestInDeltaFaithful (observed expected delta : Int) (positive passed : Bool) : Bool :=
  let holds := decide ((observed - expected).natAbs ≤ delta.natAbs)
  passed == (if positive then holds else !holds)

theorem minitest_in_delta_faithful_iff (observed expected delta : Int) (positive passed : Bool) :
    minitestInDeltaFaithful observed expected delta positive passed = true ↔
      (passed = true ↔ if positive then (observed - expected).natAbs ≤ delta.natAbs
        else ¬ (observed - expected).natAbs ≤ delta.natAbs) := by
  cases passed <;> cases positive <;> simp [minitestInDeltaFaithful]

theorem outside_delta_unfaithful_for_assert_in_delta :
    minitestInDeltaFaithful 12 10 1 true true = false := by
  decide

/-- Minitest comparison operators used by `assert_operator`/`refute_operator`. -/
inductive MinitestCmpOp
  | lt | le | gt | ge | eq | ne
  deriving DecidableEq, Repr

def evalMinitestCmpOp : MinitestCmpOp → Int → Int → Bool
  | .lt, observed, expected => decide (observed < expected)
  | .le, observed, expected => decide (observed ≤ expected)
  | .gt, observed, expected => decide (observed > expected)
  | .ge, observed, expected => decide (observed ≥ expected)
  | .eq, observed, expected => observed == expected
  | .ne, observed, expected => observed != expected

def minitestOperatorFaithful (op : MinitestCmpOp) (observed expected : Int) (passed : Bool) : Bool :=
  passed == evalMinitestCmpOp op observed expected

theorem minitest_operator_faithful_iff (op : MinitestCmpOp) (observed expected : Int) (passed : Bool) :
    minitestOperatorFaithful op observed expected passed = true ↔
      passed = evalMinitestCmpOp op observed expected := by
  simp [minitestOperatorFaithful]

theorem inverted_operator_unfaithful (observed : Int) :
    minitestOperatorFaithful .lt observed observed true = false := by
  simp [minitestOperatorFaithful, evalMinitestCmpOp]

/-- Allowlisted side-effect-free Minitest predicate operators. -/
inductive SafeMinitestPredicate
  | empty | zero | positive | negative | even | odd | nil | frozen
  deriving DecidableEq, Repr

def minitestPredicateFaithful (_pred : SafeMinitestPredicate) (holds positive passed : Bool) : Bool :=
  passed == (if positive then holds else !holds)

theorem minitest_predicate_faithful_iff (pred : SafeMinitestPredicate)
    (holds positive passed : Bool) :
    minitestPredicateFaithful pred holds positive passed = true ↔
      passed = (if positive then holds else !holds) := by
  cases passed <;> cases positive <;> cases holds <;> simp [minitestPredicateFaithful]

theorem inverted_predicate_polarity_unfaithful (pred : SafeMinitestPredicate) :
    minitestPredicateFaithful pred false true true = false := by
  simp [minitestPredicateFaithful]

/-- Restricted Minitest contract: `assert_raises`/`refute_raises` match the observed
raised exception class name (if a matching exception was observed) against the expected
class name with positive/negative polarity. -/
def minitestRaisesFaithful (expected : String) (observed : Option String) (positive passed : Bool) : Bool :=
  let holds := decide (observed = some expected)
  passed == (if positive then holds else !holds)

theorem minitest_raises_faithful_iff (expected : String) (observed : Option String)
    (positive passed : Bool) :
    minitestRaisesFaithful expected observed positive passed = true ↔
      (passed = true ↔ if positive then observed = some expected else observed ≠ some expected) := by
  cases passed <;> cases positive <;> simp [minitestRaisesFaithful]

theorem wrong_exception_unfaithful_for_assert_raises (expected observed : String)
    (differ : observed ≠ expected) :
    minitestRaisesFaithful expected (some observed) true true = false := by
  simp [minitestRaisesFaithful, Option.some.injEq, differ]

/-- Restricted Minitest contract: `assert_same`/`refute_same` follow object identity,
modeled as natural-number identity with positive/negative polarity. -/
def minitestSameFaithful (expected observed : Nat) (positive passed : Bool) : Bool :=
  let holds := expected == observed
  passed == (if positive then holds else !holds)

theorem minitest_same_faithful_iff (expected observed : Nat) (positive passed : Bool) :
    minitestSameFaithful expected observed positive passed = true ↔
      (passed = true ↔ if positive then expected = observed else expected ≠ observed) := by
  cases passed <;> cases positive <;> simp [minitestSameFaithful]

theorem distinct_identity_unfaithful_for_assert_same (expected observed : Nat)
    (differ : expected ≠ observed) :
    minitestSameFaithful expected observed true true = false := by
  simp [minitestSameFaithful, differ]

/-- Restricted Minitest contract: `assert_includes`/`refute_includes` check integer
list membership with positive/negative polarity. -/
def minitestIncludesFaithful (elem : Int) (xs : List Int) (positive passed : Bool) : Bool :=
  let holds := xs.contains elem
  passed == (if positive then holds else !holds)

theorem minitest_includes_faithful_iff (elem : Int) (xs : List Int) (positive passed : Bool) :
    minitestIncludesFaithful elem xs positive passed = true ↔
      (passed = true ↔ if positive then elem ∈ xs else elem ∉ xs) := by
  cases passed <;> cases positive <;> simp [minitestIncludesFaithful]

theorem missing_elem_unfaithful_for_assert_includes (elem : Int) (xs : List Int)
    (missing : elem ∉ xs) :
    minitestIncludesFaithful elem xs true true = false := by
  simp [minitestIncludesFaithful, missing]

/-- A per-event trace-binding function from `m` expectations to `n` trace events
cannot be injective when `m > n`: finite pigeonhole principle on `Fin`. -/
theorem trace_binding_injective_length_le {m n : Nat} (f : Fin m → Fin n)
    (hf : Function.Injective f) : m ≤ n := by
  let mapped : List (Fin n) := (List.finRange m).map f
  have hnodup : mapped.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    have hpair : List.Pairwise (fun x1 x2 => x1 ≠ x2) (List.finRange m) :=
      (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange m))
    exact List.Pairwise.map f (fun a b hne heq => hne (hf heq)) hpair
  have hsub : mapped ⊆ List.finRange n := by
    intro x _hx
    exact List.mem_finRange x
  have hle : mapped.length ≤ (List.finRange n).length :=
    List.Nodup.length_le_of_subset hnodup hsub
  simpa [mapped] using hle

theorem duplicate_trace_claim_not_injective {m n : Nat} (f : Fin m → Fin n)
    {i j : Fin m} (hij : i ≠ j) (heq : f i = f j) : ¬ Function.Injective f := by
  intro hf
  exact hij (hf heq)

#print axioms minitest_raises_faithful_iff
#print axioms wrong_exception_unfaithful_for_assert_raises
#print axioms minitest_same_faithful_iff
#print axioms distinct_identity_unfaithful_for_assert_same
#print axioms minitest_includes_faithful_iff
#print axioms missing_elem_unfaithful_for_assert_includes
#print axioms trace_binding_injective_length_le
#print axioms duplicate_trace_claim_not_injective

/-- Restricted RSpec contract: `be_within(delta).of(expected)` compares the absolute
integer difference `(observed - expected).natAbs` against `delta` with polarity. -/
def rspecWithinDeltaFaithful (delta expected observed : Int) (positive passed : Bool) : Bool :=
  let holds := decide ((observed - expected).natAbs ≤ delta)
  passed == (if positive then holds else !holds)

theorem rspec_within_delta_faithful_iff (delta expected observed : Int)
    (positive passed : Bool) :
    rspecWithinDeltaFaithful delta expected observed positive passed = true ↔
      (passed = true ↔
        if positive then (observed - expected).natAbs ≤ delta
        else ¬ (observed - expected).natAbs ≤ delta) := by
  cases passed <;> cases positive <;> simp [rspecWithinDeltaFaithful]

theorem outside_delta_unfaithful_for_be_within (delta expected observed : Int)
    (outside : ¬ (observed - expected).natAbs ≤ delta) :
    rspecWithinDeltaFaithful delta expected observed true true = false := by
  simp [rspecWithinDeltaFaithful, outside]

/-- Restricted RSpec contract: `change.by(delta)` compares `after - before` with `delta`
with polarity. -/
def rspecChangeByFaithful (before after delta : Int) (positive passed : Bool) : Bool :=
  let holds := decide (after - before = delta)
  passed == (if positive then holds else !holds)

theorem rspec_change_by_faithful_iff (before after delta : Int)
    (positive passed : Bool) :
    rspecChangeByFaithful before after delta positive passed = true ↔
      (passed = true ↔
        if positive then after - before = delta
        else after - before ≠ delta) := by
  cases passed <;> cases positive <;> simp [rspecChangeByFaithful]

theorem wrong_delta_unfaithful_for_change_by (before after delta : Int)
    (wrong : after - before ≠ delta) :
    rspecChangeByFaithful before after delta true true = false := by
  simp [rspecChangeByFaithful, wrong]

/-- Restricted RSpec contract: `respond_to(method)` checks string-list membership with
polarity. -/
def rspecRespondToFaithful (method : String) (methods : List String)
    (positive passed : Bool) : Bool :=
  let holds := methods.contains method
  passed == (if positive then holds else !holds)

theorem rspec_respond_to_faithful_iff (method : String) (methods : List String)
    (positive passed : Bool) :
    rspecRespondToFaithful method methods positive passed = true ↔
      (passed = true ↔
        if positive then method ∈ methods
        else method ∉ methods) := by
  cases passed <;> cases positive <;> simp [rspecRespondToFaithful]

theorem missing_method_unfaithful_for_respond_to (method : String) (methods : List String)
    (missing : method ∉ methods) :
    rspecRespondToFaithful method methods true true = false := by
  simp [rspecRespondToFaithful, missing]

/-- Restricted RSpec contract: `have_attributes` checks every expected `(key, value)`
pair against a `String → Option Int` lookup with polarity. -/
def attributesMatch (lookup : String → Option Int) (attrs : List (String × Int)) : Bool :=
  attrs.all (fun kv => lookup kv.1 == some kv.2)

def rspecHaveAttributesFaithful (lookup : String → Option Int)
    (attrs : List (String × Int)) (positive passed : Bool) : Bool :=
  let holds := attributesMatch lookup attrs
  passed == (if positive then holds else !holds)

theorem rspec_have_attributes_faithful_iff (lookup : String → Option Int)
    (attrs : List (String × Int)) (positive passed : Bool) :
    rspecHaveAttributesFaithful lookup attrs positive passed = true ↔
      (passed = true ↔
        if positive then attributesMatch lookup attrs = true
        else attributesMatch lookup attrs = false) := by
  cases passed <;> cases positive <;> cases h : attributesMatch lookup attrs <;>
    simp [rspecHaveAttributesFaithful, h]

theorem mismatched_attr_unfaithful_for_have_attributes (lookup : String → Option Int)
    (key : String) (expected actual : Int)
    (observed : lookup key = some actual) (differ : actual ≠ expected) :
    rspecHaveAttributesFaithful lookup [(key, expected)] true true = false := by
  simp [rspecHaveAttributesFaithful, attributesMatch, observed, differ]

#print axioms rspec_within_delta_faithful_iff
#print axioms outside_delta_unfaithful_for_be_within
#print axioms rspec_change_by_faithful_iff
#print axioms wrong_delta_unfaithful_for_change_by
#print axioms rspec_respond_to_faithful_iff
#print axioms missing_method_unfaithful_for_respond_to
#print axioms rspec_have_attributes_faithful_iff
#print axioms mismatched_attr_unfaithful_for_have_attributes

/-- Restricted model of Prism AST extraction soundness for static literals.
This formalizes only the restricted static literal AST subset; it is NOT a model
of arbitrary Ruby/Prism execution. Dynamic expressions and unsupported matchers
are explicitly rejected rather than extracted. -/
inductive PrismMatcher where
  | rspecEqInt (expected : Int)
  | minitestNil
  | minitestPredicate (pred : SafeMinitestPredicate)
  | dynamicUnsupported
  | rspecBetween (lo hi : Int)
  | rspecIncludeInt (member : Int)
  | rspecTruthy
  | minitestEqualInt (expected : Int)
  | minitestIncludesInt (member : Int)
  deriving Repr, BEq, DecidableEq

structure PrismNode where
  receiver : String
  method : String
  positive : Bool
  matcher : PrismMatcher
  isStaticLiteral : Bool
  deriving Repr, BEq, DecidableEq

inductive ExtractResult where
  | extracted (receiver method : String) (positive : Bool) (matcher : PrismMatcher)
  | unsupported (reason : String)
  deriving Repr, BEq, DecidableEq

def extractSpecNode (node : PrismNode) : ExtractResult :=
  if !node.isStaticLiteral then
    .unsupported "dynamic_expression"
  else if node.matcher == .dynamicUnsupported then
    .unsupported "unsupported_matcher"
  else
    .extracted node.receiver node.method node.positive node.matcher

theorem extract_preserves_receiver_and_method (node : PrismNode)
    (receiver method : String) (positive : Bool) (matcher : PrismMatcher)
    (h : extractSpecNode node = .extracted receiver method positive matcher) :
    receiver = node.receiver ∧ method = node.method := by
  unfold extractSpecNode at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · injection h with hrecv hmethod hpos hmatcher
      exact ⟨hrecv.symm, hmethod.symm⟩

theorem extract_rejects_dynamic_node (node : PrismNode)
    (h : node.isStaticLiteral = false) :
    extractSpecNode node = .unsupported "dynamic_expression" := by
  simp [extractSpecNode, h]

theorem extract_rspec_eq_semantics_preserved (node : PrismNode)
    (receiver method : String) (positive : Bool) (expected : Int)
    (h : extractSpecNode node = .extracted receiver method positive (.rspecEqInt expected))
    (observed : Int) (passed : Bool) :
    eqMatcherFaithful positive expected observed passed =
      eqMatcherFaithful node.positive expected observed passed := by
  unfold extractSpecNode at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · injection h with hrecv hmethod hpos hmatcher
      subst hpos
      rfl

theorem extract_minitest_nil_semantics_preserved (node : PrismNode)
    (receiver method : String) (positive : Bool)
    (h : extractSpecNode node = .extracted receiver method positive .minitestNil)
    (isNil passed : Bool) :
    minitestNilFaithful isNil positive passed =
      minitestNilFaithful isNil node.positive passed := by
  unfold extractSpecNode at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · injection h with hrecv hmethod hpos hmatcher
      subst hpos
      rfl

theorem extract_minitest_predicate_semantics_preserved (node : PrismNode)
    (receiver method : String) (positive : Bool) (pred : SafeMinitestPredicate)
    (h : extractSpecNode node = .extracted receiver method positive (.minitestPredicate pred))
    (holds passed : Bool) :
    minitestPredicateFaithful pred holds positive passed =
      minitestPredicateFaithful pred holds node.positive passed := by
  unfold extractSpecNode at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · injection h with hrecv hmethod hpos hmatcher
      subst hpos
      rfl

theorem extract_roundtrip_deterministic (n : PrismNode) (r1 r2 : ExtractResult)
    (h1 : extractSpecNode n = r1) (h2 : extractSpecNode n = r2) : r1 = r2 :=
  h1.symm.trans h2

theorem unsupported_never_claimed_extracted (node : PrismNode)
    (h : ((!node.isStaticLiteral) = true) ∨ node.matcher = .dynamicUnsupported) :
    ∀ (receiver method : String) (positive : Bool) (matcher : PrismMatcher),
      extractSpecNode node ≠ .extracted receiver method positive matcher := by
  intro receiver method positive matcher hext
  rcases h with hdyn | hmatcher
  · have hnot : node.isStaticLiteral = false := by
      simpa using hdyn
    simp [extractSpecNode, hnot] at hext
  · by_cases hstatic : node.isStaticLiteral
    · have hbeq : (node.matcher == PrismMatcher.dynamicUnsupported) = true := by
        rw [hmatcher]
        rfl
      simp [extractSpecNode, hstatic, hbeq] at hext
    · simp [extractSpecNode, hstatic] at hext

theorem extract_rspec_between_semantics_preserved (node : PrismNode)
    (receiver method : String) (positive : Bool) (lo hi : Int)
    (h : extractSpecNode node = .extracted receiver method positive (.rspecBetween lo hi))
    (n : Int) (passed : Bool) :
    betweenFaithful n lo hi positive passed =
      betweenFaithful n lo hi node.positive passed := by
  unfold extractSpecNode at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · injection h with hrecv hmethod hpos hmatcher
      subst hpos
      rfl

theorem extract_rspec_include_int_semantics_preserved (node : PrismNode)
    (receiver method : String) (positive : Bool) (member : Int)
    (h : extractSpecNode node = .extracted receiver method positive (.rspecIncludeInt member))
    (members : List Int) (passed : Bool) :
    includeFaithful member members positive passed =
      includeFaithful member members node.positive passed := by
  unfold extractSpecNode at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · injection h with hrecv hmethod hpos hmatcher
      subst hpos
      rfl

theorem extract_rspec_truthy_semantics_preserved (node : PrismNode)
    (receiver method : String) (positive : Bool)
    (h : extractSpecNode node = .extracted receiver method positive .rspecTruthy)
    (isTruthy passed : Bool) :
    beTruthyFaithful isTruthy positive passed =
      beTruthyFaithful isTruthy node.positive passed := by
  unfold extractSpecNode at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · injection h with hrecv hmethod hpos hmatcher
      subst hpos
      rfl

theorem extract_minitest_equal_int_semantics_preserved (node : PrismNode)
    (receiver method : String) (positive : Bool) (expected : Int)
    (h : extractSpecNode node = .extracted receiver method positive (.minitestEqualInt expected))
    (observed : Int) (passed : Bool) :
    eqMatcherFaithful positive expected observed passed =
      eqMatcherFaithful node.positive expected observed passed := by
  unfold extractSpecNode at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · injection h with hrecv hmethod hpos hmatcher
      subst hpos
      rfl

theorem extract_minitest_includes_int_semantics_preserved (node : PrismNode)
    (receiver method : String) (positive : Bool) (member : Int)
    (h : extractSpecNode node = .extracted receiver method positive (.minitestIncludesInt member))
    (members : List Int) (passed : Bool) :
    minitestIncludesFaithful member members positive passed =
      minitestIncludesFaithful member members node.positive passed := by
  unfold extractSpecNode at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · injection h with hrecv hmethod hpos hmatcher
      subst hpos
      rfl

theorem dynamic_node_never_extracted_even_with_supported_matcher (node : PrismNode)
    (receiver method : String) (positive : Bool) (matcher : PrismMatcher)
    (h : node.isStaticLiteral = false) :
    extractSpecNode node ≠ .extracted receiver method positive matcher := by
  intro hext
  simp [extractSpecNode, h] at hext

#print axioms extract_preserves_receiver_and_method
#print axioms extract_rejects_dynamic_node
#print axioms extract_rspec_eq_semantics_preserved
#print axioms extract_minitest_nil_semantics_preserved
#print axioms extract_minitest_predicate_semantics_preserved
#print axioms extract_roundtrip_deterministic
#print axioms unsupported_never_claimed_extracted
#print axioms extract_rspec_between_semantics_preserved
#print axioms extract_rspec_include_int_semantics_preserved
#print axioms extract_rspec_truthy_semantics_preserved
#print axioms extract_minitest_equal_int_semantics_preserved
#print axioms extract_minitest_includes_int_semantics_preserved
#print axioms dynamic_node_never_extracted_even_with_supported_matcher

end Rails.ExtractionFaithfulness
