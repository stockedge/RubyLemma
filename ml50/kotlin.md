# Kotlin/JVM policy (#137)

The executable target is Kotlin 2.2.21 on JDK 21. This is the reviewed
fixture profile `kotlin2221-policy/1`; the provisional catalog entry
`ML50-L28` in rails_formal/ml50/snapshot.json declares Kotlin/JVM 2.1 and
remains `blocked` in the separate catalog toolchain gate. That catalog
status is neither changed nor satisfied by this profile. Kotlin's references
cover [null safety](https://kotlinlang.org/docs/null-safety.html),
[smart casts](https://kotlinlang.org/docs/typecasts.html),
[sealed classes](https://kotlinlang.org/docs/sealed-classes.html)
and [integer overflow](https://kotlinlang.org/docs/numbers.html).

The test program accepts a nullable Role and a signed 32-bit base.
A null role short-circuits without invoking score. Admin adds ten and
always grants access. Guest subtracts one and denies access. A Reader
adds one and grants access only if enabled and the wrapped result is
nonnegative. The reverse emitter swaps the two pure Reader predicates.
A proof checks the ordering change for Boolean results.

The source digest restricts lowering to the reviewed Policy.kt fixture.
The compiler runs with -Werror, -no-stdlib, -no-reflect and -jvm-target 21
using an explicit standard library. The harness records line spans,
checks typed IR before JvmValidateIrBeforeLowering and extracts the
three arithmetic operators and constants. javap checks invokevirtual, instanceof
and checkcast. General Kotlin parsing, compiler correctness, JVM
execution and regenerated code are outside the kernel proof.

Use the Maven Central download step in ml50-profiles.yml. Store the
seven jar files listed in adapters/ml50/kotlin/packages.sha256 in
.lake/kotlin137 or set ML50_KOTLIN to that directory. The harness
verifies SHA-256 before invoking the compiler. Run `lake build ML50`,
then `ruby tools/ml50_kotlin.rb` from a clean checkout. The 640 cases
cross five roles with 128 base values. Each of eight compiled mutations
is replayed in a fresh JVM using its first differing input. Two separate
compilations check rejection of an unresolved member and a Long argument
where Int is required. Six malformed inputs must fail in the regenerated
JVM program without printing a decision. Run
`ruby test/ml50_kotlin_test.rb` to check archived observations.
