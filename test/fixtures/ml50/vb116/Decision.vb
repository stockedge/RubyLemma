Option Strict On
Option Compare Binary
Option Explicit On

Public Module Decision
    Public Function Decide(code As String, amount As Integer?, adjustment As Integer, units As Integer) As String
        If code = "" Then Return "missing"
        If code <> "OK" OrElse Not amount.HasValue Then Return "deny"
        Dim total As Integer = amount.Value + adjustment
        Dim half As Double = total / 2
        Dim whole As Integer = total \ units
        Return If(half >= 2.5 AndAlso whole >= 1, "allow ", "deny ") & whole.ToString()
    End Function
End Module
