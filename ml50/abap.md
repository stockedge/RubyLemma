# Packed fees and keyed documents (#147)

Run `lake build --wfail ML50.ABAP` and, with @abaplint/core 2.120.145,
`node tools/ml50_abap.cjs --model`. The exact-source gate accepts only the
provided report with LF or CRLF. The frontend emits statement kinds and
positions, checks key operations and extracts the final non-overflowing
amount. Other reports are rejected. No general ABAP lowering is implied.

For SAP execution use fixed point arithmetic and the standard list output
of ZML_FEE147 with no headings in the comparison file. Keep the original
runner log separately. Pass the 600 detail lines instead of --model as a
file path. The comparator checks content only. It cannot prove origin.

Two packed decimal places and three bytes permit five digits. All modeled
inputs are exact cents. Duplicate insertion leaves the first amount in
place. Capture sy-subrc before another statement changes it. Distinguish
a missing row from a found initial value. Credit and waived amounts incur
no fee. A charge of 125 cents applies at 10000 cents unless the result
would exceed 99999 cents. See [SAP table insertion](https://help.sap.com/saphelp_autoid2007/helpdata/EN/fc/eb361f358411d1829f0000e829fbfe/content.htm?no_cache=true).

In-memory replay used the core exported from the @abaplint/cli 2.120.145
bundle. Its 59 parsed statements had no reported syntax issues. Five source
mutations were rejected. All 600 model rows matched an independent JS Map
oracle with SHA-256 6e7fabb73d14d33e8a4618548d94b6d1e24f95ba7cc248d30c8ac9e715895cd7
over LF-separated rows without final LF. No SAP runtime version or native
observation is attested. The proof covers integer cents and a functional
unique-key table. Decimal conversion, SAP output formatting, source
correspondence and reverse generation remain outside it.
