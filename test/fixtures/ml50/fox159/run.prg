SET TALK OFF
SET SAFETY ON
SET EXCLUSIVE OFF
SET COLLATE TO "MACHINE"
SET DELETED ON
LOCAL i, j, k, lcBase, lcSales, lcReturns, lnValue, lcResult
lcResult = ""
FOR i = 0 TO 1023
    lcBase = "t" + PADL(ALLTRIM(STR(i)), 4, "0")
    lcSales = lcBase + "1.dbf"
    lcReturns = lcBase + "2.dbf"
    USE (lcSales) IN 1 ALIAS sales NOUPDATE
    USE (lcReturns) IN 2 ALIAS refunds NOUPDATE
    FOR j = 1 TO 2
        FOR k = 0 TO 1
            lnValue = sumarea(k = 1, j)
            lcResult = lcResult + ALLTRIM(STR(lnValue, 12, 0)) + CHR(10)
        ENDFOR
    ENDFOR
    USE IN sales
    USE IN refunds
ENDFOR
=STRTOFILE(lcResult, "trace.txt")
=STRTOFILE(VERSION(), "version.txt")
QUIT
