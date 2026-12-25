identification division.
program-id. approval.
data division.
working-storage section.
01 days-count pic 999 value 500.
procedure division.
    if days-count <= 500 display "1" else display "0" end-if
    stop run.
