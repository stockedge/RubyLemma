using InteractiveUtils
VERSION == v"1.11.7" || error("requires Julia 1.11.7")
Sys.WORD_SIZE == 64 || error("requires 64-bit Int")

path = abspath(ARGS[1])
source = read(path, String)
tree = Base.JuliaSyntax.parseall(Expr, source; filename=path)
tree.head == :toplevel || error("missing toplevel")
Base.include(Main, path)

for V in (Int64, Missing), D in (Int32, Int64)
    method = which(TypedAmounts.adjust, (V, D))
    first_ir, result = only(code_typed(TypedAmounts.adjust, (V, D); optimize=false))
    result === (V === Missing ? Missing : Int64) || error("ambiguous return")
    println("IR ", V, " ", D, " ", method.line, " ", result, " ", length(first_ir.code))
end

render(x) = ismissing(x) ? "M" : string(x)
function evaluate(line)
    fields = split(line)
    length(fields) >= 3 || error("incomplete request")
    D = fields[1] == "32" ? Int32 : fields[1] == "64" ? Int64 : error("invalid type")
    delta = parse(D, fields[2])
    index = parse(Int, fields[3])
    values = Union{Missing, Int64}[s == "M" ? missing : parse(Int64, s) for s in fields[4:end]]
    try
        adjusted, selected = TypedAmounts.quote_at(values, delta, index)
        return join(render.(adjusted), ",") * "|" * render(selected)
    catch ex
        ex isa BoundsError || rethrow()
        return "BoundsError"
    end
end
for line in eachline(stdin)
    println(evaluate(line))
end
