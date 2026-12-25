Option Explicit

Dim calls
calls = 0

Function Touch()
  calls = calls + 1
  Touch = True
End Function

Dim negLhs, negRhs, divisor, maximum, tmp, zeroStr, ovfStr
Dim missing, leftVal, scRes, ctrlRes, u

negLhs = CLng(-3) \ CLng(2)
negRhs = CLng(3) \ CLng(-2)

divisor = CLng(0)
On Error Resume Next
tmp = CLng(1) \ divisor
If Err.Number = 11 Then
  zeroStr = "div_by_zero"
Else
  WScript.Quit 1
End If
Err.Clear

maximum = CLng(2147483647)
tmp = CLng(maximum + CLng(1))
If Err.Number = 6 Then
  ovfStr = "overflow_panic"
Else
  WScript.Quit 2
End If
Err.Clear
On Error GoTo 0

missing = Null
If Not IsNull(missing) Then WScript.Quit 3

leftVal = False
If leftVal Then
  scRes = Touch()
Else
  scRes = False
End If
If scRes Or calls <> 0 Then WScript.Quit 4

If True Then
  ctrlRes = Touch()
Else
  ctrlRes = False
End If
If (Not ctrlRes) Or calls <> 1 Then WScript.Quit 5

u = ChrW(&H732B) & ChrW(&HD83D) & ChrW(&HDE42)
If Len(u) <> 3 Then WScript.Quit 6
If (AscW(Mid(u, 1, 1)) And &HFFFF&) <> &H732B& Then WScript.Quit 7
If (AscW(Mid(u, 2, 1)) And &HFFFF&) <> &HD83D& Then WScript.Quit 8
If (AscW(Mid(u, 3, 1)) And &HFFFF&) <> &HDE42& Then WScript.Quit 9

WScript.StdOut.WriteLine "{""neg_lhs"":" & negLhs & ",""neg_rhs"":" & negRhs & ",""zero"":""" & zeroStr & """,""max_plus_one"":""" & ovfStr & """,""null"":null,""short_circuit"":[false,0],""unicode"":""\u732b\ud83d\ude42""}"
