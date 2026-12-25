# OSEM `Event#abstract_word_count` live evaluation

This evaluation exercises one pure method from the pinned openSUSE OSEM
revision `88e51877fd10fe6c5c6818ecfaac07b315ec88de`. It compares the
method's output through RubyCore and CRuby with the actual Rails model loaded
by OSEM's test application.

## Bug found and fixed

Deterministic differential fuzzing initially produced mismatches for strings
with leading vertical tab or form feed. Delta debugging minimized the first
mismatch to `"\vb"`: Ruby's `String#split` treats vertical tab as a separator,
while RubyCore's leading-trim helper did not. The same defect affected form
feed. RubyCore now trims the six ASCII awk separators (space, tab, LF, CR, VT,
FF) for no-argument split and `split(" ")`.

The implementation is in
[`Regex.lean`](../../vendor/ruby-lean/ruby-lean/RubyCore/Builtins/Regex.lean),
and the minimized cases are in the RubyLean regression corpus at
[`string-split-leading-vertical-tab.rb`](../../vendor/ruby-lean/difftest/corpus/regressions/string-split-leading-vertical-tab.rb).

## Evidence and reproduction

`word_count_inputs.json` contains 511 inputs: nil, boundary examples for all
six awk separators, ordinary punctuation/Unicode examples, and 500 seeded
random strings. `word_count_observations.json` contains the output captured by
calling the method on the actual Rails `Event` model for each input. On the
pinned OSEM checkout, RubyCore matched both CRuby and all 511 Rails
observations after the fix.

The checked-in `.lean` file connects the exact RubyLean-emitted method AST to
the extracted projection with an equality proved by `rfl`; its axiom audit has
no axioms. This proves identity of that AST projection. It does not prove
RubyCore operational semantics equivalent to CRuby for arbitrary programs.

Run the complete live comparison with Ruby 3.4.13, the pinned OSEM checkout,
and its test database available:

```sh
mise exec ruby@3.4.13 -- env \
  OSEM_ROOT=/path/to/osem \
  RUBY_BIN="$(mise where ruby@3.4.13)/bin/ruby" \
  ./external_evaluations/osem_event_methods/run_abstract_word_count.sh
```

The script rejects a checkout at any revision other than the pinned SHA. It
writes transient Rails observations and generated projections under
`/tmp/osem-abstract-word-count` by default.

## Regression suite status

After the change, RubyCore's `rubycore` Lake target builds and the focused
split regression plus the 507-string method-level differential corpus agree
with CRuby. The broader RubyLean `regressions` tier was also run under Ruby
3.4.13: 227 cases total, 184 agree, 42 disagree, and 1 is unsupported. The
tier is therefore not green. The investigated disagreement cases did not use
the changed no-argument or `split(" ")` route; the remaining failures are not
claimed as fixed by this patch.
