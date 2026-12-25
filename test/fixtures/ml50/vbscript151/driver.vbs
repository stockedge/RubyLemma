Function Observe()
  Dim inputs, balances, i, j, x, b, result, trace
  inputs = Array(Empty, Null, False, True, "12", "bad", -32769, -32768, -1, 0, 1, 199, 200, 201, 32767, 32768)
  balances = Array(-32768, -32767, -200, -1, 0, 1, 199, 200, 201, 32766, 32767)
  trace = ""
  For i = 0 To UBound(inputs)
    For j = 0 To UBound(balances)
      x = inputs(i)
      b = CInt(balances(j))
      result = Charge(x, b)
      trace = trace & CStr(VarType(x)) & " " & result & " " & CStr(b) & " " & CStr(VarType(b)) & vbLf
    Next
  Next
  Observe = trace
End Function
