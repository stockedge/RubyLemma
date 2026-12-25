REPORT zml_fee147.
TYPES ty_money TYPE p LENGTH 3 DECIMALS 2.
TYPES: BEGIN OF ty_doc,
         docid TYPE i,
         amount TYPE ty_money,
       END OF ty_doc.
DATA documents TYPE SORTED TABLE OF ty_doc WITH UNIQUE KEY docid.
DATA samples TYPE STANDARD TABLE OF i WITH EMPTY KEY.
DATA: old_cents TYPE i, new_cents TYPE i, second_id TYPE i, lookup TYPE i,
      doc TYPE ty_doc, inserted TYPE i, found TYPE i,
      label TYPE string, total TYPE ty_money, cents TYPE i.
START-OF-SELECTION.
  samples = VALUE #( ( -99999 ) ( -1 ) ( 0 ) ( 1 ) ( 9999 ) ( 10000 )
                     ( 10001 ) ( 99874 ) ( 99875 ) ( 99999 ) ).
  LOOP AT samples INTO old_cents.
    LOOP AT samples INTO new_cents.
      DO 2 TIMES.
        second_id = sy-index.
        CLEAR documents.
        doc-docid = 1.
        doc-amount = old_cents / 100.
        INSERT doc INTO TABLE documents.
        ASSERT sy-subrc = 0.
        doc-docid = second_id.
        doc-amount = new_cents / 100.
        INSERT doc INTO TABLE documents.
        inserted = sy-subrc.
        DO 3 TIMES.
          lookup = sy-index.
          CLEAR: doc, cents.
          READ TABLE documents WITH TABLE KEY docid = lookup INTO doc.
          found = sy-subrc.
          IF found <> 0.
            label = 'missing'.
          ELSEIF doc-amount IS INITIAL.
            label = 'initial'.
          ELSEIF doc-amount < 0.
            label = 'credit'.
          ELSEIF doc-amount < 100.
            label = 'waived'.
          ELSEIF doc-amount > '998.74'.
            label = 'overflow'.
          ELSE.
            total = doc-amount + '1.25'.
            cents = total * 100.
            label = 'charged'.
          ENDIF.
          WRITE / |{ inserted } { found } { label } { cents }|.
        ENDDO.
      ENDDO.
    ENDLOOP.
  ENDLOOP.
