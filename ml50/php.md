# PHP authorization and fees (#122)

The `php854-fee/1` profile uses 64-bit PHP CLI 8.5.4 with `-n` and the
tokenizer extension. The frontend calls nikic PHP-Parser 5.7.0 for PHP
8.5 syntax. Only [fee.php](../test/fixtures/ml50/php122/fee.php) is
accepted. Both the normalized source and complete parser output must
match their reviewed digests. The frontend records signatures, statement
operators, return types and zero-based half-open source byte spans.
The ordered array entries become a Lean plan. Changes to the AST, types,
function names and unsupported constructs require separate review.

## Contract

The PHP manual defines [strict calls](https://www.php.net/manual/en/language.types.declarations.php),
[comparisons](https://www.php.net/manual/en/language.operators.comparison.php),
[array keys](https://www.php.net/manual/en/language.types.array.php) and
[integer arithmetic](https://www.php.net/manual/en/language.types.integer.php).

Every result includes both the loose and strict comparison with null.
For the selected tokens, null matches both, integer zero and the empty
string match only loosely, and string zero matches neither. A missing token
returns missing. A token loosely equal to zero returns revoked after that
test. Only integer one passes the identity check.

PHP converts the string key "1" to integer one. The later fee seven
overwrites 99. Padded "01" keeps its fee eleven. Integer and string zero
select three. Other keys in the domain have no price. Authorization and
key lookup precede the call to charge. The caller in the fixture enables
strict types, so numeric strings, floats, booleans and null fail the int
parameter. An integer sum above the signed maximum becomes a float and
violates the return type. The driver distinguishes these two TypeErrors
and rethrows other exceptions.

The boundary matrix crosses 14 base values, nine tokens and eight keys.
Seed 122 adds 256 signed integer rows with known fees. Seven invalid calls
exercise the emitted guard. Eight changed programs must disagree with
the reference and reproduce in separate PHP processes. The test also
rejects ten unreviewed ASTs.

## Replay

Use Ubuntu 26.04 amd64 or WSL with Python 3, Ruby and the project Lean
toolchain. The runner extracts packages to fresh temporary directories.
The filenames and SHA-256 values are pinned in tools/ml50_php_native.py.
The CI workflow gives the exact Ubuntu archive URLs and runs PHP in a
network-disabled container. ML50_PHP_PACKAGES can specify a Linux directory
containing the packages instead of .lake/php122.

```sh
mkdir -p .lake/php122
(cd .lake/php122 && apt download php8.5-cli=8.5.4-0ubuntu1.8 php8.5-common=8.5.4-0ubuntu1.8 php-parser=5.7.0-2ubuntu1 libargon2-1=0~20190702+dfsg-5)
lake build ML50
ruby tools/ml50_php.rb > .lake/php122-report.json
ruby test/ml50_php_test.rb
```

Lean proves the comparison, authorization, normalized key and arithmetic
laws for the modeled cases. It represents noninteger bases by a single
rejection case and the promoted result by a return-type failure. The
mapping from PHP values, parser, code generator, floating-point conversion,
exception recognition and CLI runtime remain outside the kernel proof.
This is local evidence for a closed profile.
