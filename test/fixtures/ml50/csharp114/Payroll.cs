using System;
using System.Linq;

public static class Payroll
{
    public static (decimal, int)? Pay(decimal? gross, decimal?[] adjustments, int revision, bool strict)
    {
        if (!gross.HasValue) return null;
        decimal first = adjustments.FirstOrDefault(a => a.HasValue) ?? 0m;
        decimal net = decimal.Round(gross.Value + first, 2, MidpointRounding.ToEven);
        int next = strict ? checked(revision + 1) : unchecked(revision + 1);
        return (net, next);
    }
}
