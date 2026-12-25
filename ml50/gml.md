# GameMaker instance scoring (#144)

Use two instances of the same object in a fresh room. Assign create.gml,
begin.gml, step.gml and end.gml to Create, Begin Step, Step and End Step.
No other object may write the fixture global. Capture the 486 ML144 lines
in their original order, without runner prefixes. Preserve the raw runner
log separately. Run `lake build --wfail ML50.GML`, `ruby test/ml50_gml_test.rb`
and `ruby tools/ml50_gml.rb trace.txt`.

The actors use a shared case domain with one actor offset by 17.
Undefined means waiting, noone means absent, and a live self reference
enables the bonus. Compare the updated points with the inclusive threshold.
All inputs, sums and thresholds are exact half points. The parser accepts
only the four fixed event templates and a nonnegative threshold from
0.0 through 99.5 in increments of 0.5. Byte offsets refer to the LF-normalized
End Step event. Arbitrary real operations and other instance references
are outside the model.

The [event order manual](https://manual.gamemaker.io/beta/en/The_Asset_Editors/Object_Properties/Event_Order.htm)
distinguishes phase order from instance order. Lean checks arbitrary
within-phase permutations of two actors, including a counterexample
to swapping phases. Fixtures reinitialize scores each frame.
The log comparator checks content only. It cannot certify provenance.
No licensed runtime build, native witness, general GML frontend,
project generator or reverse translation is claimed.
