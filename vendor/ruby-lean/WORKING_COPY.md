# ruby-lean working copy

Fork branch: codex-features

This is a source snapshot for the public compiler. Its RubyCore base is
`stockedge/ruby-lean` commit `8011467a1980136dcdb0629160971ddb6ee0a838`
(`codex/lean-4.36.0`), with the 17 generic `ruby-lean/` source files changed
through private branch commit `a784dfa79d2d99e0ecd0d5ba6c106ce6f1dd4e5d`
(`codex-features`) overlaid. The overlay also includes source worktree edits
present at copy time in `ruby-lean/Main.lean`,
`RubyCore/Generated/PreludeJson.lean`, `RubyCore/Interp.lean`,
`RubyCore/Interp/Dispatch.lean`, `RubyCore/Interp/Kont.lean`,
`RubyCore/Interp/Send.lean`, `RubyCore/Machine.lean`,
`RubyCore/Sorbet/Fragment.lean`, `RubyCore/Syntax.lean`, and
`RubyCore/Trace.lean`. The branch checkout was dirty, so these edits are not
attributed to commit `a784dfa`. Private application scan reports and
application code are excluded. The source checkout was left in place and was
not modified by the copy. `scripts/verify_ruby_lean_snapshot.py` pins the exact
vendored source tree, including these worktree edits.

Git metadata and ignored `.lake` build caches are omitted. This directory is
managed as ordinary files by the parent `ruby_lemma` repository; use
the original checkout if fork-local branch history or Git operations are
needed. New work intended for this repository should be made in this snapshot.
`SOURCE_SNAPSHOT.json` records the source branch/commit and the digest checked by
`scripts/verify_ruby_lean_snapshot.py`. The digest identifies the actual local
tree, including source worktree edits; the branch commit alone does not certify
byte-for-byte equality with that branch head.

## Public-side integration deltas

The vendored source now matches the private branch's selected RubyCore source
worktree files, including the `pit` parameter for Ruby 3.4+'s implicit block
`it`. Public-side additions include the proof-oriented `rationalCoerceOther`
refactor in `RubyCore/Builtins/Rationals.lean` and hash-literal `**` decoding
in `RubyCore/Syntax.lean`, which maps the Prism export into the existing
hash-parts runtime form. These differences are pinned by the source digest and
are not claimed to exist on the private branch.
