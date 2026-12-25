using System.Globalization;
using System.Reflection;
using System.Text.Json;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

CultureInfo.CurrentCulture = CultureInfo.InvariantCulture;
var source = File.ReadAllText(args[1]);
var syntax = CSharpSyntaxTree.ParseText(source, new CSharpParseOptions(LanguageVersion.CSharp12));
var references = ((string)AppContext.GetData("TRUSTED_PLATFORM_ASSEMBLIES")!)
    .Split(Path.PathSeparator).Select(path => MetadataReference.CreateFromFile(path));
var options = new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary,
    optimizationLevel: OptimizationLevel.Release, checkOverflow: false,
    nullableContextOptions: NullableContextOptions.Enable);
var compilation = CSharpCompilation.Create("Policy", new[] { syntax }, references, options);
var diagnostics = compilation.GetDiagnostics()
    .Where(d => d.Severity is DiagnosticSeverity.Error or DiagnosticSeverity.Warning).ToArray();
if (diagnostics.Length > 0)
{
    foreach (var diagnostic in diagnostics) Console.Error.WriteLine(diagnostic);
    return 2;
}
if (args[0] == "lower")
{
    var model = compilation.GetSemanticModel(syntax);
    var nodes = syntax.GetRoot().DescendantNodesAndSelf().Select(n => {
        var expr = n as ExpressionSyntax;
        var type = expr == null ? null : model.GetTypeInfo(expr).Type;
        var symbol = expr == null ? null : model.GetSymbolInfo(expr).Symbol;
        if (type?.TypeKind == TypeKind.Error || n is InvocationExpressionSyntax && symbol == null)
            throw new InvalidOperationException("unresolved expression");
        return new { kind = n.Kind().ToString(), start = n.SpanStart, end = n.Span.End,
            type = type?.ToDisplayString(), symbol = symbol?.ToDisplayString() };
    });
    var tokens = syntax.GetRoot().DescendantTokens().Select(t => t.Text);
    Console.WriteLine(JsonSerializer.Serialize(new { nodes, tokens }));
    return 0;
}
using var stream = new MemoryStream();
var emitted = compilation.Emit(stream);
if (!emitted.Success) throw new InvalidOperationException("emit failed");
var policy = Assembly.Load(stream.ToArray()).GetType("Payroll")!;
var method = policy.GetMethod(args[0] == "reverse" ? "Guarded" : "Pay")!;
decimal? Amount(string s) => s == "_" ? null : decimal.Parse(s) / 1000m;
while (Console.ReadLine() is string line)
{
    var fields = line.Split(' ');
    var adjustments = fields.Skip(3).Select(Amount).ToArray();
    object?[] values = args[0] == "reverse"
        ? new object?[] { Amount(fields[0]), adjustments, long.Parse(fields[1]), int.Parse(fields[2]) }
        : new object?[] { Amount(fields[0]), adjustments, int.Parse(fields[1]), fields[2] == "1" };
    try
    {
        var result = ((decimal, int)?)method.Invoke(null, values);
        if (result is { } pair)
            Console.WriteLine($"{decimal.ToInt64(pair.Item1 * 100m)} {pair.Item2}");
        else Console.WriteLine("null");
    }
    catch (TargetInvocationException error) when (error.InnerException is OverflowException or ArgumentOutOfRangeException)
    {
        Console.WriteLine(error.InnerException.GetType().Name);
    }
}
return 0;
