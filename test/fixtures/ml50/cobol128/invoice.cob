identification division.
program-id. invoice.
data division.
working-storage section.
01 raw-amount pic x(7).
01 amount-cents pic s9(6) comp-3.
01 truncated-total pic s9(3)v99 comp-3.
01 rounded-total pic s9(3)v99 comp-3.
01 truncated-error pic 9.
01 rounded-error pic 9.
01 shown-t pic +999.99.
01 shown-r pic +999.99.
procedure division.
    perform forever
        accept raw-amount
        if raw-amount = spaces stop run end-if
        move function numval(raw-amount) to amount-cents
        move 0 to truncated-error rounded-error
        move 7.77 to truncated-total rounded-total
        compute truncated-total = amount-cents * 1.05 / 100
            on size error move 1 to truncated-error
        end-compute
        compute rounded-total rounded = amount-cents * 1.05 / 100
            on size error move 1 to rounded-error
        end-compute
        move truncated-total to shown-t
        move rounded-total to shown-r
        display shown-t " " truncated-error " " shown-r " " rounded-error
    end-perform.
