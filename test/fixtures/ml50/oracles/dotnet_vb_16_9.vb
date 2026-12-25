Imports System.Text.Json

Module Oracle
  Private calls As Integer = 0
  Private Function Touch() As Boolean
    calls += 1
    Return True
  End Function

  Sub Main()
    Dim divisor As Integer = 0
    Dim maximum As Integer = Integer.MaxValue
    Dim zero As String
    Dim overflow As String
    Try
      zero = (1 \ divisor).ToString()
    Catch ex As DivideByZeroException
      zero = "div_by_zero"
    End Try
    Try
      overflow = (maximum + 1).ToString()
    Catch ex As OverflowException
      overflow = "overflow_panic"
    End Try
    Dim left As Boolean = False
    Dim observation = New With {
      .neg_lhs = -3 \ 2, .neg_rhs = 3 \ (-2), .zero = zero,
      .max_plus_one = overflow, .[null] = CType(Nothing, Integer?),
      .short_circuit = New Object() {left AndAlso Touch(), calls}, .unicode = "猫🙂"
    }
    If Not (True AndAlso Touch()) OrElse calls <> 1 Then Throw New Exception()
    Console.WriteLine(JsonSerializer.Serialize(observation))
  End Sub
End Module
