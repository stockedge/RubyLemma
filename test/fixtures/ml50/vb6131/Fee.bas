Attribute VB_Name = "Fee"
Option Explicit

Public Function Charge(ByVal raw As Variant, ByRef total As Integer, ByRef attempts As Long) As Long
    Dim units As Integer
    On Error GoTo Failed
    attempts = attempts + 1&
    If IsNull(raw) Then
        Charge = 94&
        Exit Function
    End If
    If IsEmpty(raw) Then
        units = 0
    Else
        units = CInt(raw)
    End If
    If units < 0 Then
        Charge = 5&
        Exit Function
    End If
    total = CInt(CLng(units) + 25&)
    Charge = 0&
    Exit Function
Failed:
    Charge = Err.Number
End Function
