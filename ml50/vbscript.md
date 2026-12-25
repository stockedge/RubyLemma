# VBScript fee updates (#151)

Run `lake build --wfail ML50.VBScript`, `ruby test/ml50_vbscript_test.rb`
and `ruby tools/ml50_vbscript.rb wsh` on Windows with VBScript installed.
The default runner uses cscript with batch mode, no logo and a 30 second
timeout. A missing engine or incomplete output fails. The optional
`ruby tools/ml50_vbscript.rb com` runs a separate 32-bit ScriptControl
comparison. It does not establish the Windows Script Host result.

The grammar accepts one ASCII function template with a decimal threshold
from 0 through 9999. The IR stores the threshold and its half-open byte
span after newline normalization. The emitter reverses the comparison.
Null bypasses conversion. Empty converts to zero. True converts to -1.
CInt conversion errors 6 and 13 must be observed before clearing Err.
The intermediate sum uses Long, followed by checked Integer narrowing.
Only success updates the caller. The model treats the balance as a single
unaliased reference and supports only the listed numeric and bad strings.
No arbitrary COM automation or external object coercion is admitted.

At 9fddd4e plus the in-memory patch, 32-bit ScriptControl reported engine
10.8.16384 with SysWOW64 vbscript.dll file version 10.0.26100.10248.
Both functions matched the independent oracle and Lean for 176 cases.
LF-joined observations without a trailing LF had SHA-256
4c8fd1d590ccfa4caa505ffd80f6ea8d4252a42d8fa0bc46b6ccb04977f034c8.
The six mutants changed 53, 9, 22, 96, 33 and 98 observations respectively.
These local results are unsigned. The proofs cover the abstract fee
operation and its write conditions. Host conversion, parsing, error
dispatch and runtime correspondence require separate evidence.
