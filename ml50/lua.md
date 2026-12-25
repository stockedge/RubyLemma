# Lua 5.4.8 decision (#143)

Use the default 64-bit integer configuration of the [Lua 5.4 release](https://www.lua.org/ftp/)
and [Lua language manual](https://www.lua.org/manual/5.4/manual.html).
The workflow builds the SHA-256 pinned distribution. Run
`lake build --wfail ML50.Lua`, `ruby test/ml50_lua_test.rb` and
`ruby tools/ml50_lua.rb` with lua and luac on PATH.

The input contract requires a plain table without a metatable. Slots
two and three must be present integers. Other keys beyond three are ignored.
Slot one is a condition, so nil and false disable the rule and zero and
the empty string enable it. Return a Boolean, reason and original amount
(or nil for a malformed row). The runner checks both multiple returns
including a trailing nil and the first value in a parenthesized call.

The model projects strings and floats to tags. No string contents or
floating arithmetic affect the outcome. The kernel checks the decision
against an existential specification for all model rows. The fixture
enumerates 486 combinations plus two shape errors. Table length is never
used to infer presence. The driver requires six mutant counterexamples.

The source gate recognizes two exact forms after newline normalization.
luac validates syntax. No general parser, source-span mapping or proof
of runtime correspondence is supplied. Only an actual successful native
run can establish differential and reverse-emission results.
