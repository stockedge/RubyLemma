# tcsh file decisions (#154)

Use tcsh 6.24.10 on Ubuntu 24.04 with -f, LC_ALL=C and an empty
temporary HOME per layout. See the [tcsh manual](https://manpages.debian.org/bookworm/tcsh/tcsh.1.en.html)
for filename substitution and quoted expansion. Run
`lake build --wfail ML50.Tcsh`, `ruby test/ml50_tcsh_test.rb`
and `ruby tools/ml50_tcsh.rb`.

The fixed grammar accepts a decimal threshold from 0 to 99999 in
the checked-in ASCII template. The parser records the LF-normalized
half-open byte span. The alternate emission reverses the comparison.
Only the fixture's seven names and ten decimal arguments are passed
to the shell. No input string is interpolated into a command line.

Each directory has base.txt, .private.txt and note.bin. Independently
toggle two words.txt, the literal *.txt and extra.txt. A glob always
matches at least base.txt. Count only nonhidden matches. Test the
quoted argument as a single regular file and capture the status before
computing three times the argument plus the match count. Missing files
exit 4, scores below threshold exit 2 and successful decisions exit 0.
The observation includes the expanded name, count, test status, score
and process exit code. Replay by zero-based layout, name and number
indices in that order, with number varying fastest.

The Lean proof models these finite filenames and mathematical integers.
The score bound excludes overflow in the input range. The independent
Ruby oracle uses File.fnmatch? and repeated addition. The in-memory
comparison covered 560 cases. Native tcsh runs of both source forms and
six mutants require a Unix filesystem. No equivalence for arbitrary shell
scripts, unmatched patterns, symlinks or concurrent mutation is claimed.
