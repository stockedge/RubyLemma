LPARAMETERS tlExact, tnArea
LOCAL lnTotal
IF tlExact
    SET EXACT ON
ELSE
    SET EXACT OFF
ENDIF
SELECT (tnArea)
lnTotal = 0
SCAN
    IF NOT ISNULL(amount) AND NOT EMPTY(code)
        IF code = "A"
            lnTotal = lnTotal + ROUND(amount * 100, 0)
        ENDIF
    ENDIF
ENDSCAN
RETURN lnTotal
