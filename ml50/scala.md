# Scala 3.3.6 authorization (#158)

Scope follows the Scala 3 reference (context parameters and pattern matching)
and JVM SE 21 instructions iadd and isub. Only the exact Auth.scala template
is accepted. Build ML50.Scala, run ruby test/ml50_scala_test.rb and set
SCALA_JARS to the nine verified dependencies in the workflow before running
ruby tools/ml50_scala.rb. Scala compiler defaults, explicit classpath and output
directory, JDK 21. No user programs, nulls, extra rules or arbitrary givens.

In-memory Scala compiler and JVM replay on Windows used a virtual output
directory and combined Auth and Main. Source and Lean output each matched
all 800 observations including overflow and equality. The independent Ruby
oracle packs to signed 32 bits. Exhaustive grid order is x, y, option, policy.
Mutants in runner order differed at 85, 85, 22, 200, 57 rows respectively,
first differing at zero-based indices 20, 22, 15, 0, 5.

Lean proves the modeled dispatch arithmetic and permission condition, missing
and disabled branches. The compiler, fixture binding, JVM and emitter remain
outside the proof. No general typed TASTy importer or common IR certificate yet.
The disk workflow and javap checks require separate verification.
