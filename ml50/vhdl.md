# Three-bit synchronous counter (#145)

Use GHDL 4.1.0 mcode with VHDL-2008, IEEE std_logic_1164 and numeric_std.
Run `lake build --wfail ML50.VHDL`, `ruby test/ml50_vhdl_test.rb` and
`ruby tools/ml50_vhdl.rb`. The simulator is mandatory for native validation.

The fixture tests 8 initial states, all 81 clock pairs, resets 0/1/X and
all 9 enable values in declaration order. A rising transition goes from
0 or L to 1 or H. Only strong 1 asserts a control. Reset wins. The
variable changes immediately and the signal changes on the next delta.
Compare the pre-update signal, variable and settled signal on every row.
Reproduction uses the printed tuple of state, old clock, new clock,
reset and enable. The harness reloads the initial state for each case.

The kernel checks the bounded-state invariant on arbitrary input lists
and a refinement against explicit rollover. The two delta observations
are projections of a single-driver process without delay or resolution
conflicts. The simulator driver also replaces the update block with a
Lean-emitted explicit rollover and runs six faulty variants. A compile
failure or malformed trace cannot satisfy the mutation check.
No general GHDL AST importer or proof of simulator equivalence is claimed.
