package main

import (
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"runtime"

	"golang.org/x/tools/go/ssa"
)

type Node struct {
	Start, End         int
	Syntax, Type, Text string
}

func main() {
	if runtime.Version() != "go1.22.12" {
		panic(runtime.Version())
	}
	source, err := os.ReadFile(os.Args[1])
	if err != nil {
		panic(err)
	}
	fs := token.NewFileSet()
	file, err := parser.ParseFile(fs, "fee.go", source, parser.AllErrors)
	if err != nil {
		panic(err)
	}
	if len(file.Imports) != 0 {
		panic("unsupported imports")
	}
	sizes := types.SizesFor("gc", os.Args[2])
	config := types.Config{GoVersion: "go1.22", Sizes: sizes}
	info := types.Info{
		Types:      make(map[ast.Expr]types.TypeAndValue),
		Defs:       make(map[*ast.Ident]types.Object),
		Uses:       make(map[*ast.Ident]types.Object),
		Implicits:  make(map[ast.Node]types.Object),
		Selections: make(map[*ast.SelectorExpr]*types.Selection),
		Scopes:     make(map[ast.Node]*types.Scope),
	}
	pkg, err := config.Check("main", fs, []*ast.File{file}, &info)
	if err != nil {
		panic(err)
	}
	var nodes []Node
	ast.Inspect(file, func(n ast.Node) bool {
		e, ok := n.(ast.Expr)
		if !ok || info.TypeOf(e) == nil {
			return true
		}
		start, end := fs.Position(e.Pos()).Offset, fs.Position(e.End()).Offset
		nodes = append(nodes, Node{start, end, fmt.Sprintf("%T", e), info.TypeOf(e).String(), string(source[start:end])})
		return true
	})
	prog := ssa.NewProgram(fs, ssa.SanityCheckFunctions)
	p := prog.CreatePackage(pkg, []*ast.File{file}, &info, true)
	p.Build()
	var blocks [][]string
	for _, b := range p.Func("Authorize").Blocks {
		var ops []string
		for _, op := range b.Instrs {
			ops = append(ops, op.String())
		}
		blocks = append(blocks, ops)
	}
	if err := json.NewEncoder(os.Stdout).Encode(map[string]any{"bits": 8 * sizes.Sizeof(types.Typ[types.Int]), "nodes": nodes, "blocks": blocks}); err != nil {
		panic(err)
	}
}
