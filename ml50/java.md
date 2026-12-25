# Java 21 authorization profile for #113

Run `lake build ML50` then `ruby tools/ml50_java.rb` at the repository root.
The replay expects OpenJDK 21.0.12.1, Python 3.12 and Ruby. The workflow
verifies the SHA-256 of the Temurin Linux archive before extraction.
Both compilation paths disable annotation processing. Native fixtures
compile with `javac --release 21 -encoding UTF-8 -proc:none -Werror` and
execute in separate JVMs with English diagnostics and UTF-8 text encoding.

The Ruby checker evaluates the 496 inputs independently, including null
dispatch, UTF-16 code units, truncated division, and signed 32/64-bit
wraparound. It reconstructs all seven mutant streams and the first
counterexample for each. The 16 JVM output hashes include the eight
guard failures in the reverse run. Local replay does not establish
runner provenance or independent approval.

## Rules and domain

The [fixture](../test/fixtures/ml50/java113/Policy.java) uses the
[Java SE 21 expression rules](https://docs.oracle.com/javase/specs/jls/se21/html/jls-15.html)
and [String length contract](https://docs.oracle.com/en/java/javase/21/docs/api/java.base/java/lang/String.html).
A missing record, name or role gives NullPointerException. Members need at
least three UTF-16 code units and reviewers need two. A shorter name denies
without evaluating the score. Otherwise zero divisor gives ArithmeticException.
Add one to points with signed 32-bit wrap, divide toward zero, wrap the
quotient to 32 bits and add it to the signed 64-bit balance with wrap.
A nonnegative total authorizes. Observe both intermediate score and total.

The harness transports names as decimal UTF-16 units, so isolated surrogates
survive the process boundary. The [replay](../audit/ml50-java-113.json)
contains 112 explicit cases and 384 generated cases with seed 113.
The independent reference uses magnitude division and bit masking.
Each mutant is compiled and executed again on its first distinguishing input.

## Translation and proof limits

[Analyze.java](../adapters/ml50/java/Analyze.java) uses the
[javac Trees API](https://docs.oracle.com/en/java/javase/21/docs/api/jdk.compiler/com/sun/source/util/Trees.html).
It collects source paths before compiler synthesis and resolves types and
symbols after attribution. The reviewed tree, literals and source spans use
ASCII source with LF line endings. The profile permits only the reviewed
record, two enum implementations and authorization control flow.
Unknown names, type errors, other trees and unproven plan constants fail.
The reverse wrapper checks presence and role tags and checks wider inputs
before narrowing. Null references remain valid test inputs.

[JavaPolicy.lean](../formal/ML50/JavaPolicy.lean) proves the plan identity,
short-circuit and decision properties, the surrogate-pair dispatch example,
signed wrap properties and agreement with the shared integer normalization
and division functions. The proofs apply to the lowered plan. javac, the
tree recognizer, code generator, JVM, harness and operating system remain
outside the proof. The replay has no signed release attestation. Shared
evidence integration and hosted CI remain open.
