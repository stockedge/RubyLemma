# LabVIEW threshold model (#140)

Run `lake build --wfail ML50.LabVIEW` then `ruby test/ml50_labview_test.rb` from the root.
The positional inputs are signed I32 measurement, low and high, Boolean
previous alarm and a status/code/source cluster. Reject low >= high or a
wrong terminal type. Both comparisons consume their own measurement copy.
At or above high set the alarm, at or below low reset it, otherwise hold.
On error hold the previous alarm. Pass the entire cluster through unchanged,
including warnings. This is a fixture-specific choice of error handling.
See [NI error cluster conventions](https://www.ni.com/docs/en-US/csh?context=rfmxlte_rfmxlte_standard_functionality_for_error_out_parameters).

The kernel checks the two complete schedules, single firing per node,
the join barrier and equivalence with the piecewise specification.
The Ruby test enumerates 162 input combinations and both schedules and
runs three executable comparison and error-guard mutants.

Native validation is blocked. There is no licensed VI run, API extraction,
source mapping, reverse emitter or evidence of actual parallel timing here.
The input wires start at the model boundary. No general VI support is claimed.
