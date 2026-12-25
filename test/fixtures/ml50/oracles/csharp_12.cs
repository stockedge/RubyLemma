using System;
using System.Text.Json;

var calls = 0;
bool Touch() { calls++; return true; }
int divisor = 0;
string zero;
try {
    zero = (1 / divisor).ToString();
} catch (DivideByZeroException) {
    zero = "div_by_zero";
}
var max = int.MaxValue;
var left = false;
Console.WriteLine(JsonSerializer.Serialize(new {
    neg_lhs = -3 / 2, neg_rhs = 3 / -2, zero,
    max_plus_one = unchecked(max + 1),
    @null = (int?)null,
    short_circuit = new object[] { left && Touch(), calls },
    unicode = "猫" + "🙂"
}));
