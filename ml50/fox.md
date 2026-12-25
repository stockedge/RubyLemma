# Visual FoxPro 9 SP2 free tables (#159)

The fixture uses non-SQL comparison with SET COLLATE MACHINE and SET EXACT
on or off. See [SET EXACT](https://vfphelp.com/help/html/5ac68f23-c330-42c4-a4a3-c38f7278b22a.htm)
and [DBF structure](https://hackfox.github.io/section1/s1c2.html).
The accepted DBF representation fixes all metadata, date, reserved bytes,
field descriptors, deletion marker, EOF and null map. It is limited to one
or two rows of C(2) uppercase ASCII and nullable N(9,2). Amounts use integer
cents in the model, never binary floating point. Only the supplied program
is admitted. The normalized IR is a pair of lists of optional amounts and
trimmed codes with a selected area and comparison mode.

Run lake build --wfail ML50.FoxPro, python tools/ml50_fox.py and
python -m unittest discover -s test -p test_ml50_fox.py.
The in-memory model run compared 4096 observations in domain product order,
sales then refunds, OFF then ON. SHA-256 of the LF-terminated decimal trace
was 8e9e965da6a078cecdeb4256525b9fd1d82ac249a3dd6bf6e1dd0a7f992c0d9f.

For licensed Windows testing run python tools/ml50_fox_native.py with the
absolute VFP9.exe path as argument. The separate VFP process should exit
after writing each trace. Five mutations exercise equality, area selection,
scaling, addition and signed filtering. No native run has been verified.
CI checks only DBF and model agreement. Kernel proofs cover scan, NULL,
empty codes, area isolation and prefix behavior. The PRG binding, DBF layout,
numeric conversions, native execution and reverse generation remain outside
these proofs. Typed source spans and common certificates remain outstanding.
