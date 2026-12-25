"use strict";
const path = require("node:path");
const ts = require(path.resolve(path.dirname(process.env.ML50_TSC_JS), ".."));
if (ts.version !== "5.9.3") throw Error("unreviewed compiler");
const file = path.resolve(process.argv[2]);
const program = ts.createProgram([file], {
  allowJs: true, checkJs: true, strict: true, noEmit: true, types: [],
  target: ts.ScriptTarget.ES2024, module: ts.ModuleKind.ESNext,
  lib: ["lib.es2024.d.ts"], skipLibCheck: true
});
const diagnostics = ts.getPreEmitDiagnostics(program);
if (diagnostics.length) {
  console.error(diagnostics.map(d => "TS" + d.code).join(","));
  process.exit(2);
}
const source = program.getSourceFile(file);
const checker = program.getTypeChecker();
const nodes = [];
function visit(node, depth) {
  if (node.kind === ts.SyntaxKind.EndOfFileToken) return;
  const expr = ts.isExpression(node);
  const type = expr || ts.isParameter(node) ? checker.getTypeAtLocation(node) : null;
  if (expr && (type.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown))) throw Error("ambiguous type");
  const symbol = ts.isIdentifier(node) ? checker.getSymbolAtLocation(node) : null;
  if (ts.isIdentifier(node) && !symbol) throw Error("unresolved identifier");
  const leaf = ts.isIdentifier(node) || ts.isLiteralExpression(node) ||
    node.kind === ts.SyntaxKind.NullKeyword || ts.isToken(node);
  nodes.push({kind: ts.SyntaxKind[node.kind], depth, span: [node.getStart(source), node.end],
    type: expr || ts.isParameter(node) ? checker.typeToString(type, node, ts.TypeFormatFlags.NoTruncation) : null,
    binding: symbol ? checker.getFullyQualifiedName(symbol).replace(/^".*"\./, "") : null,
    token: leaf ? node.getText(source) : null});
  ts.forEachChild(node, child => visit(child, depth + 1));
}
visit(source, 0);
const fn = source.statements[0];
const result = fn.body.statements[2].expression;
const guards = [];
function split(node) {
  if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) {
    split(node.left);
    split(node.right);
    return;
  }
  guards.push(node.getText(source));
}
split(result.condition);
console.log(JSON.stringify({profile: "javascript-es2024/1", compiler: ts.version, nodes, guards}));
