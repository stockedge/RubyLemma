# Lua 5.4 WebAssembly replay (#143)

With wasmoon 1.16.0 installed, run `lake build --wfail ML50.Lua` followed
by `node tools/ml50_lua_wasm.cjs`. This supplements the pinned Lua 5.4.8
native compiler and interpreter checks.

At base 9fddd4e with the Lua patch, Node 24.18.0 ran the npm distribution
with SHA-512 (base64)
`FlRLb15WwAOz1A9OQDbf6oOKKSiefi5VK0ZRF2wgH9xk3o5SnU11tNPaOnQuAh1Ucr66cwwvVXaeVRaFdRBt5g==`.
The archive loader supplied the original glue.wasm bytes from memory in
place of reading the module from disk. The engine returned Lua 5.4 and
math.maxinteger 9223372036854775807. Original and Lean-emitted functions
matched the 488 Lean rows, SHA-256 without a final LF
`1b70842aae0457a4b0d504764a16761814570e84dc3559f59920c92c3663a0ed`.
The six mutants in driver order produced 20, 25, 96, 30, 102 and 288
differing rows. This unsigned observation does not establish the patch
release of the embedded interpreter or certify a desktop run.
