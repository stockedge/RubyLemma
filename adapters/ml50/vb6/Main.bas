Attribute VB_Name = "Driver"
Option Explicit

Public Sub Main()
    Dim raw As Variant
    Dim total As Integer
    Dim attempts As Long
    Dim code As Long
    Dim record As String
    Dim fields() As String
    Open App.Path & "\input.txt" For Input As #1
    Open App.Path & "\output.txt" For Output As #2
    Do Until EOF(1)
        Line Input #1, record
        fields = Split(record, " ")
        Select Case fields(0)
            Case "E"
                raw = Empty
            Case "N"
                raw = Null
            Case "X"
                raw = "not-a-number"
            Case Else
                raw = CLng(fields(0))
        End Select
        total = CInt(fields(1))
        attempts = CLng(fields(2))
        code = Charge(raw, total, attempts)
        Print #2, CStr(code) & " " & CStr(total) & " " & CStr(attempts)
    Loop
    Close #2
    Close #1
End Sub
