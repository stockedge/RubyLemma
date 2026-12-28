# Plan: Python 3.12, Java 21, and Kotlin 2.2.21 Verification & Multi-Target Emission (W225–W229)

Base commit: `main` (`5a49dcc1`)
Integration branch: `feat/python-java-kotlin-w225-w229`

## Live Verified Toolchains on Host
- **Python**: CPython `3.12.10` (`dis` 140 opcodes, `ast`, `sqlite3`, `ctypes`, `threading`, `pytest 9.1.1`)
- **Java / JVM**: OpenJDK `21.0.12.1` LTS (`java`, `javac`, `javap`)
- **Kotlin**: Kotlin `2.2.21` (`kotlin-compiler-embeddable-2.2.21.jar`, `kotlin-stdlib-2.2.21.jar`, `kotlinx-coroutines-core-jvm-1.8.0.jar`)
- **Ruby / Lean**: CRuby `3.4.13` (`+PRISM`), Lean `4.36.0` / Lake `5.0.0`, GCC `16.2.0`

## Scope
1. **W225**: Total (0 `partial`) Lean 4 → **Python 3.12 / Java 21 / Kotlin 2.2.21** multi-target emitter (`LeanRuby/Emit/MultiTarget.lean`, `LeanRuby/Emit/MultiTargetProofs.lean`, 6 kernel theorems) + live 4-way differential execution across CRuby 3.4.13, CPython 3.12.10, Java 21, and Kotlin 2.2.21 (`tools/multi_target_emitter.rb`).
2. **W226**: **Python 3.12** deep verification stack (`Rails/PythonDeepVerification.lean`, 6 kernel theorems) covering CPython 3.12 `dis` bytecode semantics (`dis.opmap` 140 opcodes), `ast` + `pytest 9.1.1` extraction, floor-div/zero-div, monkey-patch/`eval` boundaries, `threading.Lock` deadlock vs ordered safety, SQLite WAL transactions, and live `ctypes` DLL boundary (`tools/python_deep_verification.rb`).
3. **W227**: **Java 21** deep verification stack (`Rails/JavaDeepVerification.lean`, 6 kernel theorems) covering JVM 21 bytecode (`javap -c`) direct parsing & stack-frame semantics, `int32` two's-complement wraparound counterexample vs `Math.addExact`, `/ by zero` `ArithmeticException`, `synchronized` deadlock vs ordered locking + `AtomicLong`, and reflection/JNI fail-closed (`tools/java_deep_verification.rb`).
4. **W228**: **Kotlin 2.2.21** deep verification stack (`Rails/KotlinDeepVerification.lean`, 6 kernel theorems) covering null-safety (`?.`, `?:`, `!!` NPE counterexample), exhaustive `sealed class` / `when` & smart casts (`javap -c` `instanceof`/`checkcast`), `tailrec`, live `kotlinx-coroutines` 1.8.0 `Mutex` conservation vs unsynchronized race counterexample, and Java platform-type/reflection fail-closed (`tools/kotlin_deep_verification.rb`).
5. **W229**: Unified polyglot auditor (`tools/polyglot_py_java_kt_audit.rb`) verifying **0 `partial` across all `LeanRuby/**/*.lean` files**, all 24 new Lean theorems (standard axioms only, 0 forbidden tokens), live probes across all 4 tracks (Python 3.12.10 + Java 21 + Kotlin 2.2.21 + CRuby 3.4.13), 0 PII/user-path leaks, and honest boundaries.
