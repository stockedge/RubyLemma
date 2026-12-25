// The SDK only compiles this adapter. Input programs are parsed and type
// checked, then interpreted as straight-line int64 LIR.
package main

import (
	"crypto/sha256"
	"encoding/json"
	"flag"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"runtime"
	"strconv"
	"strings"
)

type obj = map[string]any
type request struct {
	Schema   string `json:"schema_version"`
	Protocol int    `json:"protocol_version"`
	ID       string `json:"request_id"`
	Language string
	Adapter  string `json:"adapter_id"`
	Source   struct {
		Name, Text string
		Size       int    `json:"byte_size"`
		Hash       string `json:"content_sha256"`
	}
	Options struct {
		Stage string
		Max   int `json:"max_steps"`
	}
}
type failure struct {
	code, message string
	unsupported   bool
}

func reject(code, message string) { panic(failure{code, message, false}) }
func unsupported(message string)  { panic(failure{"E_UNSUPPORTED_SYNTAX", message, true}) }
func digest(s string) string      { return fmt.Sprintf("%x", sha256.Sum256([]byte(s))) }

type builder struct {
	files                        *token.FileSet
	hash                         string
	nodes, symbols, instructions []obj
	names                        map[string]string
}

func (b *builder) node(n ast.Node, kind, content string, symbol, fields, ins obj, children ...string) string {
	id := fmt.Sprintf("n%d", len(b.nodes)+1)
	start, end := b.files.PositionFor(n.Pos(), false), b.files.PositionFor(n.End(), false)
	if children == nil {
		children = []string{}
	}
	sid, _ := symbol["id"].(string)
	payload := []string{"ml50.node/1", id, kind, strconv.Itoa(start.Offset), strconv.Itoa(end.Offset), "t_integer", symbol["role"].(string), sid, strings.Join(children, ","), content}
	fields["id"], fields["kind"], fields["children"] = id, kind, children
	fields["type"], fields["symbol"] = obj{"id": "t_integer"}, symbol
	fields["content_hash"] = digest(strings.Join(payload, "\n"))
	fields["span"] = obj{"start_byte": start.Offset, "end_byte": end.Offset, "start_line": start.Line, "end_line": end.Line, "start_column": start.Column - 1, "end_column": end.Column - 1, "source_sha256": b.hash}
	b.nodes = append(b.nodes, fields)
	ins["node_id"], ins["type_id"], ins["dst"] = id, "t_integer", id
	b.instructions = append(b.instructions, ins)
	return id
}
func (b *builder) expr(e ast.Expr) string {
	switch x := e.(type) {
	case *ast.ParenExpr:
		return b.expr(x.X)
	case *ast.BasicLit:
		value, err := strconv.ParseInt(x.Value, 0, 64)
		if x.Kind != token.INT || err != nil {
			unsupported("only signed 64-bit integer literals are supported")
		}
		return b.node(x, "literal", "literal:integer:"+strconv.FormatInt(value, 10), obj{"role": "none"}, obj{"value": value, "value_kind": "integer"}, obj{"op": "const", "value": value, "value_kind": "integer"})
	case *ast.Ident:
		sid, ok := b.names[x.Name]
		if !ok {
			reject("E_UNRESOLVED_SYMBOL", "unknown local")
		}
		return b.node(x, "variable", "variable", obj{"role": "reference", "id": sid}, obj{}, obj{"op": "load", "symbol_id": sid, "symbol_name": x.Name})
	case *ast.BinaryExpr:
		if x.Op != token.ADD && x.Op != token.SUB && x.Op != token.MUL {
			unsupported("expected +, - or *")
		}
		left, right := b.expr(x.X), b.expr(x.Y)
		op := x.Op.String()
		return b.node(x, "binary", "binary:"+op, obj{"role": "operator", "name": op}, obj{"operator": op}, obj{"op": "binary", "operator": op, "left": left, "right": right}, left, right)
	}
	unsupported("unsupported expression")
	return ""
}

func (b *builder) parse(src string) obj {
	file, err := parser.ParseFile(b.files, "input.go", src, parser.ParseComments)
	if err != nil {
		reject("E_PARSE_ERROR", err.Error())
	}
	if len(file.Decls) != 1 || file.Name.Name != "fixture" || len(file.Comments) > 0 {
		unsupported("expected package fixture with a single function and no directives or comments")
	}
	fn, ok := file.Decls[0].(*ast.FuncDecl)
	if !ok || fn.Name.Name != "Eval" || fn.Recv != nil || fn.Type.TypeParams != nil || fn.Type.Params.NumFields() != 0 || fn.Type.Results.NumFields() != 1 || fn.Body == nil {
		unsupported("expected func Eval() int64")
	}
	result := fn.Type.Results.List[0]
	typ, ok := result.Type.(*ast.Ident)
	if !ok || typ.Name != "int64" || len(result.Names) > 0 {
		unsupported("expected unnamed int64 result")
	}
	config := types.Config{Sizes: types.SizesFor("gc", "amd64"), GoVersion: "go1.22"}
	if _, err := config.Check("fixture", b.files, []*ast.File{file}, nil); err != nil {
		reject("E_TYPE_ERROR", err.Error())
	}
	var children []string
	var ret string
	for i, s := range fn.Body.List {
		switch stmt := s.(type) {
		case *ast.DeclStmt:
			decl, ok := stmt.Decl.(*ast.GenDecl)
			if !ok || decl.Tok != token.VAR || len(decl.Specs) != 1 {
				unsupported("expected a single var declaration")
			}
			spec := decl.Specs[0].(*ast.ValueSpec)
			t, ok := spec.Type.(*ast.Ident)
			if !ok || t.Name != "int64" || len(spec.Names) != 1 || len(spec.Values) != 1 || spec.Names[0].Name == "_" {
				unsupported("expected var name int64 = expression")
			}
			name := spec.Names[0].Name
			value := b.expr(spec.Values[0])
			sid := fmt.Sprintf("s%d", len(b.symbols)+1)
			id := b.node(stmt, "let", "let:"+name, obj{"role": "definition", "id": sid}, obj{"name": name}, obj{"op": "store", "symbol_name": name, "symbol_id": sid, "src": value}, value)
			b.names[name] = sid
			b.symbols = append(b.symbols, obj{"id": sid, "name": name, "kind": "local", "scope": "program", "node_id": id, "type_id": "t_integer"})
			children = append(children, id)
		case *ast.ReturnStmt:
			if i != len(fn.Body.List)-1 || len(stmt.Results) != 1 {
				unsupported("expected one final return")
			}
			ret = b.expr(stmt.Results[0])
			children = append(children, ret)
		default:
			unsupported("expected a declaration or return")
		}
	}
	if ret == "" {
		reject("E_RETURN", "missing return")
	}
	entry := b.node(file, "program", "program", obj{"role": "none"}, obj{}, obj{"op": "return", "src": ret}, children...)
	return obj{"schema_version": "ml50.ir/1", "language": "go", "nodes": b.nodes, "entry": entry, "symbols": b.symbols, "types": []obj{{"kind": "integer", "id": "t_integer", "name": "int64"}}, "result_type": "t_integer"}
}

// Emit from the lowered instructions so round trips exercise the IR.
func (b *builder) emit() string {
	var out strings.Builder
	out.WriteString("package fixture\nfunc Eval() int64 {\n")
	values := map[any]string{}
	for _, ins := range b.instructions {
		dst := ins["dst"]
		switch ins["op"] {
		case "const":
			values[dst] = strconv.FormatInt(ins["value"].(int64), 10)
		case "load":
			values[dst] = ins["symbol_name"].(string)
		case "binary":
			values[dst] = fmt.Sprintf("(%s %s %s)", values[ins["left"]], ins["operator"], values[ins["right"]])
		case "store":
			fmt.Fprintf(&out, "var %s int64 = %s\n", ins["symbol_name"], values[ins["src"]])
		case "return":
			fmt.Fprintf(&out, "return %s\n}\n", values[ins["src"]])
		}
	}
	return out.String()
}

func (b *builder) execute(limit int) obj {
	regs, env := map[any]int64{}, map[any]int64{}
	var v int64
	for i, ins := range b.instructions {
		if i >= limit {
			reject("E_STEP_LIMIT", "execution step limit exceeded")
		}
		switch ins["op"] {
		case "const":
			v = ins["value"].(int64)
		case "store":
			v = regs[ins["src"]]
			env[ins["symbol_id"]] = v
		case "load":
			v = env[ins["symbol_id"]]
		case "binary":
			l, r := regs[ins["left"]], regs[ins["right"]]
			switch ins["operator"] {
			case "+":
				v = l + r
			case "-":
				v = l - r
			case "*":
				v = l * r
			}
		case "return":
			v = regs[ins["src"]]
		}
		regs[ins["dst"]] = v
	}
	return obj{"value": v, "value_kind": "integer", "steps": len(b.instructions), "status": "ok"}
}

func run(req request, protocol int) (res obj, code int) {
	stage, s := req.Options.Stage, req.Source
	res = obj{"schema_version": "ml50.ir/1", "protocol_version": 1, "request_id": req.ID, "language": "go", "stage": stage, "status": "ok", "diagnostics": []obj{}, "artifacts": obj{},
		"adapter": obj{"id": "ml50-go", "version": "1.0.0", "runtime": obj{"name": "go", "version": runtime.Version()}},
		"source":  obj{"name": s.Name, "byte_size": s.Size, "content_sha256": s.Hash}}
	defer func() {
		if r := recover(); r != nil {
			f, ok := r.(failure)
			if !ok {
				panic(r)
			}
			code = 2
			res["status"] = "rejected"
			if f.unsupported {
				code = 4
				res["status"] = "unsupported"
			}
			if strings.HasPrefix(f.code, "E_UNSUPPORTED_") && strings.HasSuffix(f.code, "VERSION") {
				code = 3
			}
			delete(res, "program")
			delete(res, "execution")
			res["artifacts"] = obj{}
			res["diagnostics"] = []obj{{"code": f.code, "message": f.message, "severity": "error"}}
		}
	}()
	if req.Schema != "ml50.adapter-request/1" {
		panic(failure{"E_UNSUPPORTED_SCHEMA_VERSION", "invalid request schema", true})
	}
	if protocol != 1 || req.Protocol != 1 {
		panic(failure{"E_UNSUPPORTED_PROTOCOL_VERSION", "invalid protocol", true})
	}
	if req.Language != "go" || req.Adapter != "ml50-go" {
		reject("E_ADAPTER_MISROUTING", "expected ml50-go")
	}
	if len(s.Text) != s.Size || digest(s.Text) != s.Hash {
		reject("E_SOURCE_HASH_MISMATCH", "source mismatch")
	}
	b := builder{files: token.NewFileSet(), hash: s.Hash, names: map[string]string{}, symbols: []obj{}}
	p := b.parse(s.Text)
	res["program"] = p
	switch stage {
	case "parse", "typecheck", "diagnostics":
		return
	case "all", "lower", "emit", "execute":
		p["lowered"] = obj{"language": "go", "schema_version": "ml50.lir/1", "instructions": b.instructions, "result": p["entry"], "result_type": "t_integer"}
	default:
		reject("E_STAGE", "unknown stage")
	}
	if stage == "emit" || stage == "all" {
		text, err := format.Source([]byte(b.emit()))
		if err != nil {
			reject("E_EMIT", err.Error())
		}
		res["artifacts"] = obj{"emitted": obj{"language": "go", "text": string(text), "sha256": digest(string(text))}}
	}
	if stage == "execute" || stage == "all" {
		res["execution"] = b.execute(req.Options.Max)
	}
	return
}
func main() {
	protocol := flag.Int("protocol-version", 0, "SDK version")
	input := flag.String("request", "", "input JSON")
	output := flag.String("response", "", "output JSON")
	flag.Parse()
	data, err := os.ReadFile(*input)
	var req request
	if err != nil || json.Unmarshal(data, &req) != nil {
		os.Exit(65)
	}
	res, code := run(req, *protocol)
	data, err = json.Marshal(res)
	if err != nil || os.WriteFile(*output, data, 0600) != nil {
		os.Exit(70)
	}
	os.Exit(code)
}
