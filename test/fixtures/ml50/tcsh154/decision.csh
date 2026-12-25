set target = "$argv[1]"
set hits = ( *.txt )
/usr/bin/test -f "$target"
set rc = $status
@ score = ( $argv[2] * 3 ) + $#hits
echo "$target" "$#hits" "$rc" "$score"
if ( $rc != 0 ) then
    exit 4
endif
if ( $score >= 10 ) then
    exit 0
endif
exit 2
