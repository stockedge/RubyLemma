Function Charge(ByVal item, ByRef balance)
  Dim n, nextValue, failure
  If IsNull(item) Then
    Charge = "null"
    Exit Function
  End If
  On Error Resume Next
  Err.Clear
  n = CInt(item)
  failure = Err.Number
  Err.Clear
  If failure <> 0 Then
    Charge = "input" & CStr(failure)
    Exit Function
  End If
  nextValue = CInt(CLng(balance) + CLng(n))
  failure = Err.Number
  Err.Clear
  On Error GoTo 0
  If failure <> 0 Then
    Charge = "sum" & CStr(failure)
  ElseIf nextValue > 200 Then
    Charge = "limit"
  Else
    balance = nextValue
    Charge = "ok"
  End If
End Function
