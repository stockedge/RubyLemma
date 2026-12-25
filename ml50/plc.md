# PLCopen LD scan model (#156)

The neutral fixture requests a timed grant. Run `lake build --wfail ML50.PLCopen`,
`python -m unittest discover -s test -p test_ml50_plc.py` and
`python tools/ml50_plc.py --model`. Use Python 3.12 with lxml and
`python tools/ml50_plc.py --schema` for the additional TC6 XML 2.01 check.
The XSD is retrieved from Beremiz b857b7f7552de165a3755022aac30c6624feb412
and checked against its SHA-256. The digest gate accepts only this
LF-normalized document. The restricted interpreter follows the contact
connections, parallel branches, coil updates and TON preset.

Simulator target for separate validation is the Beremiz local simulator
at that revision. Instantiate one PermitScan function block in a 10 ms
cyclic task. Reset all memory between sequences. Supply five sampled
pairs per run, using the five base-four digits of the zero-based run
number most significant first. The high bit is StartReq and the low bit
is CancelReq. The initial state is unlatched. The first latched sample
starts at zero milliseconds. Cancel has priority and clears the latch
and elapsed time. Record sequence id, scan index, Latched, Delay.ET in
milliseconds and Granted as five space-separated integers after each
call. Pass the trace file path in place of --model to compare observations.

The proofs cover synchronous snapshots, cancel priority and arbitrary
input lists under ideal 10 ms spacing. The Python interpreter computes
elapsed time from the first active scan rather than accumulating a
counter. The in-memory run matched 5120 rows and detected four graph
mutations. This is a model comparison only. No Beremiz execution,
scheduler timing guarantee, hardware validation or general LD importer
is attested. The fixture is for software simulation only.
