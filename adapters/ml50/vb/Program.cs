using System.Globalization;
using System.Reflection;
using System.Text.Json;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.VisualBasic;
using Microsoft.CodeAnalysis.VisualBasic.Syntax;

CultureInfo.CurrentCulture = CultureInfo.InvariantCulture;
var source = File.ReadAllText(args[1]);
var syntax = VisualBasicSyntaxTree.ParseText(source, new VisualBasicParseOptions(LanguageVersion.VisualBasic16_9));
var references = ((string)AppContext.GetData("TRUSTED_PLATFORM_ASSEMBLIES")!)
    .Split(Path.PathSeparator).Select(path => MetadataReference.CreateFromFile(path));
var options = new VisualBasicCompilationOptions(OutputKind.DynamicallyLinkedLibrary,
    optimizationLevel: OptimizationLevel.Release, checkOverflow: true,
    optionStrict: OptionStrict.On, optionCompareText: false);
var compilation = VisualBasicCompilation.Create("Policy", new[] { syntax }, references, options);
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
var policy = Assembly.Load(stream.ToArray()).GetType("Decision")!;
var reverse = args[0] == "reverse";
var method = policy.GetMethod(reverse ? "Guarded" : "Decide")!;
object Integer(string s) => reverse ? (object)long.Parse(s) : int.Parse(s);
while (Console.ReadLine() is string line)
{
    var fields = line.Split(' ');
    var code = fields[0] switch { "_" => null, "-" => "", _ => fields[0] };
    object?[] values = { code, fields[1] == "_" ? null : Integer(fields[1]), Integer(fields[2]), Integer(fields[3]) };
    try
    {
        Console.WriteLine((string)method.Invoke(null, values)!);
    }
    catch (TargetInvocationException error) when (error.InnerException is OverflowException or DivideByZeroException or ArgumentOutOfRangeException)
    {
        Console.WriteLine(error.InnerException.GetType().Name);
    }
}
return 0;
