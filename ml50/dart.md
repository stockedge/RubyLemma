# Dart tariff (#141)

Run the three commands in .github/workflows/ml50-dart.yml with Dart SDK
3.8.1, Ruby, Node and the repository Lean toolchain. The native comparison
requires the Dart VM and dart2js -O1 under Node. Each invocation must
complete successfully. The source gate recognizes exactly the checked-in
fee.dart after platform newline normalization. The canonical emitted form
reverses the operands and direction of the overflow guard.

For every pair drawn from the 14-element domain in main.dart, suspend once.
Missing base takes precedence over an uninitialized tariff. Otherwise read
the late field and reject negative charges or a sum above 2^53 - 1.
A successful quote must equal the mathematical sum. The two backend probes
exercise rounding beyond that bound and native signed overflow separately.
See [Dart numeric representation](https://dart.dev/resources/language/number-representation),
[late variables](https://dart.dev/language/variables) and
[async and await](https://dart.dev/libraries/async/async-await).

The Lean proofs cover the abstract tariff and event ordering. The two
numeric probes use fixed expected observations. They do not formalize IEEE
rounding or the Dart scheduler. The source gate does not extract analyzer
nodes, types or spans. The SDK, error rendering, JS host, emitter and
source-to-model correspondence remain outside the proof. Native execution,
mutant detection and round-trip acceptance require independent run logs.
