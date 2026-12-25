#!/usr/bin/env node
// ML50 TypeScript adapter for the versioned adapter CLI contract.
//
// This is a checked-in subset parser, not tsc.  It parses typed let/const
// declarations and integer/string/boolean expressions, annotates every node,
// and executes the lowered instruction list.  The host validates the response.

"use strict";

const crypto = require("crypto");
const fs = require("fs");

const IR_SCHEMA = "ml50.ir/1";
const REQUEST_SCHEMA = "ml50.adapter-request/1";
const LIR_SCHEMA = "ml50.lir/1";
const PROTOCOL_VERSION = 1;
const ADAPTER_ID = "ml50-typescript";
const ADAPTER_VERSION = "1.0.0";
const NODE_HASH_SCHEMA = "ml50.node/1";
const ARITHMETIC_OPS = new Set(["+", "-", "*", "/", "%"]);
const COMPARE_OPS = new Set(["<", "<=", ">", ">=", "==", "!="]);
const TYPE_NAMES = {
  number: ["t_integer", "integer", "Integer"],
  string: ["t_string", "string", "String"],
  boolean: ["t_boolean", "boolean", "Boolean"],
};
const TYPE_TABLE = [
  { id: "t_integer", kind: "integer", name: "Integer" },
  { id: "t_string", kind: "string", name: "String" },
  { id: "t_boolean", kind: "boolean", name: "Boolean" },
  { id: "t_unit", kind: "unit", name: "Unit" },
];

function sha256(data) {
  return crypto.createHash("sha256").update(data).digest("hex");
}

function stable(value) {
  if (Array.isArray(value)) return value.map(stable);
  if (value && typeof value === "object") {
    const out = {};
    for (const key of Object.keys(value).sort()) out[key] = stable(value[key]);
    return out;
  }
  return value;
}

function nodeContent(node) {
  switch (node.kind) {
    case "literal": return `literal:${node.value_kind}:${JSON.stringify(node.value)}`;
    case "let": return `let:${node.name}`;
    case "binary": return `binary:${node.operator}`;
    case "variable": return "variable";
    case "program": return "program";
    default: throw new Error(`unknown node kind ${node.kind}`);
  }
}

function nodeHash(node) {
  const payload = [
    NODE_HASH_SCHEMA,
    node.id,
    node.kind,
    String(node.span.start_byte),
    String(node.span.end_byte),
    node.type.id,
    node.symbol.role,
    node.symbol.id || "",
    node.children.join(","),
    nodeContent(node),
  ].join("\n");
  return sha256(Buffer.from(payload, "utf8"));
}

class Rejected extends Error {
  constructor(diagnostic) {
    super(diagnostic.message);
    this.diagnostic = diagnostic;
  }
}

class Unsupported extends Error {
  constructor(diagnostic) {
    super(diagnostic.message);
    this.diagnostic = diagnostic;
  }
}

class Builder {
  constructor(sourceBytes, sourceText) {
    this.sourceBytes = sourceBytes;
    this.sourceText = sourceText;
    this.sourceSha = sha256(sourceBytes);
    this.nodes = [];
    this.symbols = [];
    this.nodeCounter = 0;
    this.symbolCounter = 0;
    this.scopes = new Map();
    this.lineStarts = [0];
    for (let index = 0; index < sourceText.length; index += 1) {
      if (sourceText[index] === "\n") this.lineStarts.push(index + 1);
    }
  }

  position(index) {
    let line = 0;
    while (line + 1 < this.lineStarts.length && this.lineStarts[line + 1] <= index) line += 1;
    const before = this.sourceText.slice(this.lineStarts[line], index);
    const byteInLine = Buffer.byteLength(before, "utf8");
    const byteOffset = Buffer.byteLength(this.sourceText.slice(0, index), "utf8");
    return { line: line + 1, column: byteInLine, byte: byteOffset };
  }

  span(startIndex, endIndex) {
    const start = this.position(startIndex);
    const end = this.position(endIndex);
    return {
      start_line: start.line,
      start_column: start.column,
      start_byte: start.byte,
      end_line: end.line,
      end_column: end.column,
      end_byte: end.byte,
      source_sha256: this.sourceSha,
    };
  }

  diagnostic(code, message, span, severity = "error") {
    return { code, severity, message, span };
  }

  addNode(kind, span, typeId, symbol, children, extra = {}) {
    this.nodeCounter += 1;
    const node = {
      id: `n${this.nodeCounter}`,
      kind,
      span,
      type: { id: typeId },
      symbol,
      children,
      ...extra,
    };
    node.content_hash = nodeHash(node);
    this.nodes.push(node);
    return node;
  }

  literal(value, span) {
    let valueKind;
    let typeId;
    if (typeof value === "boolean") {
      valueKind = "boolean";
      typeId = "t_boolean";
    } else if (typeof value === "number" && Number.isSafeInteger(value)) {
      valueKind = "integer";
      typeId = "t_integer";
    } else if (typeof value === "string") {
      valueKind = "string";
      typeId = "t_string";
    } else {
      throw new Unsupported(this.diagnostic("E_UNSUPPORTED_SYNTAX", "unsupported literal", span, "unsupported"));
    }
    return this.addNode("literal", span, typeId, { role: "none" }, [], { value_kind: valueKind, value });
  }

  variable(name, span) {
    const symbol = this.scopes.get(name);
    if (!symbol) throw new Rejected(this.diagnostic("E_UNDEFINED_SYMBOL", `undefined name ${JSON.stringify(name)}`, span));
    return this.addNode("variable", span, symbol.type_id, { id: symbol.id, role: "reference" }, []);
  }

  binary(operator, left, right, span) {
    const leftType = left.type.id;
    const rightType = right.type.id;
    let resultType;
    if (ARITHMETIC_OPS.has(operator)) {
      if (leftType !== "t_integer" || rightType !== "t_integer") {
        throw new Rejected(this.diagnostic("E_TYPE_MISMATCH", `operator ${operator} requires numbers`, span));
      }
      resultType = "t_integer";
    } else if (COMPARE_OPS.has(operator)) {
      if (leftType !== rightType) {
        throw new Rejected(this.diagnostic("E_TYPE_MISMATCH", "comparison operands must have the same type", span));
      }
      resultType = "t_boolean";
    } else {
      throw new Unsupported(this.diagnostic("E_UNSUPPORTED_SYNTAX", `unsupported operator ${operator}`, span, "unsupported"));
    }
    return this.addNode("binary", span, resultType, { role: "operator", name: operator },
      [left.id, right.id], { operator });
  }

  let(name, valueNode, span) {
    const node = this.addNode("let", span, valueNode.type.id, { role: "none" }, [valueNode.id], { name });
    this.symbolCounter += 1;
    const symbol = {
      id: `s${this.symbolCounter}`,
      name,
      kind: "local",
      node_id: node.id,
      type_id: valueNode.type.id,
      scope: "program",
    };
    this.symbols.push(symbol);
    this.scopes.set(name, symbol);
    node.symbol = { id: symbol.id, role: "definition" };
    node.content_hash = nodeHash(node);
    return node;
  }

  program(statements) {
    const first = statements.length ? statements[0].span.start_byte : 0;
    const last = statements.length ? statements[statements.length - 1].span.end_byte : 0;
    const startIndex = this.byteToIndex(first);
    const endIndex = this.byteToIndex(last);
    const resultType = statements.length ? statements[statements.length - 1].type.id : "t_unit";
    return this.addNode("program", this.span(startIndex, endIndex), resultType, { role: "none" },
      statements.map((statement) => statement.id));
  }

  byteToIndex(byte) {
    if (byte === 0) return 0;
    let low = 0;
    let high = this.sourceText.length;
    while (low < high) {
      const mid = Math.floor((low + high) / 2);
      if (Buffer.byteLength(this.sourceText.slice(0, mid), "utf8") < byte) low = mid + 1;
      else high = mid;
    }
    return low;
  }
}

class Lexer {
  constructor(builder) {
    this.builder = builder;
    this.text = builder.sourceText;
    this.index = 0;
    this.tokens = [];
  }

  tokenize() {
    while (this.index < this.text.length) {
      const char = this.text[this.index];
      if (/\s/.test(char)) {
        this.index += 1;
        continue;
      }
      if (char === "/" && this.text[this.index + 1] === "/") {
        while (this.index < this.text.length && this.text[this.index] !== "\n") this.index += 1;
        continue;
      }
      const start = this.index;
      if (/[A-Za-z_$]/.test(char)) {
        this.index += 1;
        while (this.index < this.text.length && /[A-Za-z0-9_$]/.test(this.text[this.index])) this.index += 1;
        this.tokens.push({ type: "ident", value: this.text.slice(start, this.index), start, end: this.index });
        continue;
      }
      if (/[0-9]/.test(char)) {
        this.index += 1;
        while (this.index < this.text.length && /[0-9]/.test(this.text[this.index])) this.index += 1;
        this.tokens.push({ type: "number", value: Number(this.text.slice(start, this.index)), start, end: this.index });
        continue;
      }
      if (char === '"' || char === "'") {
        const quote = char;
        this.index += 1;
        let value = "";
        let closed = false;
        while (this.index < this.text.length) {
          const current = this.text[this.index];
          if (current === "\\") {
            const escaped = this.text[this.index + 1];
            const table = { n: "\n", r: "\r", t: "\t", "\\": "\\", '"': '"', "'": "'" };
            value += table[escaped] === undefined ? escaped : table[escaped];
            this.index += 2;
            continue;
          }
          if (current === quote) {
            this.index += 1;
            closed = true;
            break;
          }
          value += current;
          this.index += 1;
        }
        if (!closed) {
          throw new Unsupported(this.builder.diagnostic("E_PARSE_ERROR", "unterminated string", this.builder.span(start, this.index)));
        }
        this.tokens.push({ type: "string", value, start, end: this.index });
        continue;
      }
      const two = this.text.slice(this.index, this.index + 2);
      if (["<=", ">=", "==", "!="].includes(two)) {
        this.index += 2;
        this.tokens.push({ type: "punct", value: two, start, end: this.index });
        continue;
      }
      if ("+-*/%<>=;:()".includes(char)) {
        this.index += 1;
        this.tokens.push({ type: "punct", value: char, start, end: this.index });
        continue;
      }
      throw new Unsupported(this.builder.diagnostic("E_UNSUPPORTED_SYNTAX", `unexpected character ${JSON.stringify(char)}`,
        this.builder.span(start, start + 1), "unsupported"));
    }
    this.tokens.push({ type: "eof", value: null, start: this.text.length, end: this.text.length });
    return this.tokens;
  }
}

class Parser {
  constructor(builder, tokens) {
    this.builder = builder;
    this.tokens = tokens;
    this.index = 0;
  }

  peek(offset = 0) {
    return this.tokens[Math.min(this.index + offset, this.tokens.length - 1)];
  }

  match(value) {
    if (this.peek().value === value) {
      this.index += 1;
      return true;
    }
    return false;
  }

  expect(value) {
    if (!this.match(value)) {
      throw new Rejected(this.builder.diagnostic("E_PARSE_ERROR", `expected ${value}`, this.spanFor(this.peek())));
    }
  }

  spanFor(token) {
    return this.builder.span(token.start, token.end);
  }

  parseProgram() {
    const statements = [];
    while (this.peek().type !== "eof") statements.push(this.statement());
    if (!statements.length) {
      throw new Rejected(this.builder.diagnostic("E_EMPTY_PROGRAM", "program has no expressions", this.builder.span(0, 0)));
    }
    return this.builder.program(statements);
  }

  statement() {
    const token = this.peek();
    if (token.type === "ident" && (token.value === "let" || token.value === "const")) {
      this.index += 1;
      const nameToken = this.peek();
      if (nameToken.type !== "ident") {
        throw new Rejected(this.builder.diagnostic("E_PARSE_ERROR", "declaration needs a name", this.spanFor(nameToken)));
      }
      this.index += 1;
      this.expect(":");
      const annotationToken = this.peek();
      if (annotationToken.type !== "ident" || !TYPE_NAMES[annotationToken.value]) {
        throw new Unsupported(this.builder.diagnostic("E_UNSUPPORTED_SYNTAX", "unsupported type annotation",
          this.spanFor(annotationToken), "unsupported"));
      }
      this.index += 1;
      this.expect("=");
      const value = this.expression();
      this.match(";");
      const expected = TYPE_NAMES[annotationToken.value][0];
      if (value.type.id !== expected) {
        throw new Rejected(this.builder.diagnostic("E_TYPE_MISMATCH", "annotation does not match inferred type",
          this.spanFor(token)));
      }
      return this.define(nameToken.value, value, this.builder.span(token.start, this.tokens[this.index - 1].end));
    }
    const expression = this.expression();
    this.match(";");
    return expression;
  }

  define(name, value, span) {
    if (this.builder.scopes.has(name)) {
      throw new Rejected(this.builder.diagnostic("E_REBINDING_UNSUPPORTED", `redeclaration of ${name} is unsupported`, span));
    }
    return this.builder.let(name, value, span);
  }

  expression() {
    return this.comparison();
  }

  comparison() {
    let left = this.additive();
    const token = this.peek();
    if (token.type === "punct" && COMPARE_OPS.has(token.value)) {
      this.index += 1;
      const right = this.additive();
      left = this.builder.binary(token.value, left, right, this.mergedSpan(left, right));
    }
    return left;
  }

  additive() {
    let left = this.multiplicative();
    while (this.peek().type === "punct" && ["+", "-"].includes(this.peek().value)) {
      const token = this.peek();
      this.index += 1;
      const right = this.multiplicative();
      left = this.builder.binary(token.value, left, right, this.mergedSpan(left, right));
    }
    return left;
  }

  multiplicative() {
    let left = this.unary();
    while (this.peek().type === "punct" && ["*", "/", "%"].includes(this.peek().value)) {
      const token = this.peek();
      this.index += 1;
      const right = this.unary();
      left = this.builder.binary(token.value, left, right, this.mergedSpan(left, right));
    }
    return left;
  }

  unary() {
    if (this.peek().value === "-") {
      const token = this.peek();
      this.index += 1;
      const operand = this.unary();
      const zero = this.builder.literal(0, this.spanFor(token));
      return this.builder.binary("-", zero, operand, this.mergedSpan(zero, operand));
    }
    return this.primary();
  }

  primary() {
    const token = this.peek();
    if (token.type === "number" || token.type === "string") {
      this.index += 1;
      return this.builder.literal(token.value, this.spanFor(token));
    }
    if (token.type === "ident") {
      this.index += 1;
      if (token.value === "true") return this.builder.literal(true, this.spanFor(token));
      if (token.value === "false") return this.builder.literal(false, this.spanFor(token));
      return this.builder.variable(token.value, this.spanFor(token));
    }
    if (token.value === "(") {
      this.index += 1;
      const inner = this.expression();
      this.expect(")");
      return inner;
    }
    throw new Rejected(this.builder.diagnostic("E_PARSE_ERROR", "expected an expression", this.spanFor(token)));
  }

  mergedSpan(left, right) {
    const leftStart = Math.min(left.span.start_byte, right.span.start_byte);
    const rightEnd = Math.max(left.span.end_byte, right.span.end_byte);
    return this.builder.span(this.builder.byteToIndex(leftStart), this.builder.byteToIndex(rightEnd));
  }
}

class Lowerer {
  constructor(nodes, symbols) {
    this.nodes = new Map(nodes.map((node) => [node.id, node]));
    this.namesBySymbol = new Map(symbols.map((symbol) => [symbol.id, symbol.name]));
    this.instructions = [];
    this.counter = 0;
  }

  lower(programNode) {
    let result = null;
    for (const childId of programNode.children) result = this.lowerNode(this.nodes.get(childId));
    if (!result) result = this.emit("const", { value: null, value_kind: "unit", type_id: "t_unit", node_id: programNode.id });
    this.emit("return", { src: result, type_id: this.nodes.get(programNode.id).type.id, node_id: programNode.id });
    return result;
  }

  emit(op, fields) {
    this.counter += 1;
    const register = `v${this.counter}`;
    this.instructions.push({ op, dst: register, ...fields });
    return register;
  }

  lowerNode(node) {
    switch (node.kind) {
      case "literal":
        return this.emit("const", { value: node.value, value_kind: node.value_kind, type_id: node.type.id, node_id: node.id });
      case "variable":
        return this.emit("load", {
          symbol_name: this.namesBySymbol.get(node.symbol.id),
          symbol_id: node.symbol.id,
          type_id: node.type.id,
          node_id: node.id,
        });
      case "binary": {
        const left = this.lowerNode(this.nodes.get(node.children[0]));
        const right = this.lowerNode(this.nodes.get(node.children[1]));
        return this.emit("binary", { operator: node.operator, left, right, type_id: node.type.id, node_id: node.id });
      }
      case "let": {
        const value = this.lowerNode(this.nodes.get(node.children[0]));
        this.emit("store", {
          symbol_name: node.name,
          symbol_id: node.symbol.id,
          src: value,
          type_id: node.type.id,
          node_id: node.id,
        });
        return value;
      }
      default:
        throw new Error(`cannot lower ${node.kind}`);
    }
  }
}

class Evaluator {
  constructor(instructions, maxSteps) {
    this.instructions = instructions;
    this.maxSteps = maxSteps;
  }

  execute() {
    const registers = new Map();
    const environment = new Map();
    let result = null;
    let steps = 0;
    for (const instruction of this.instructions) {
      steps += 1;
      if (steps > this.maxSteps) {
        const error = new Error("step limit");
        error.code = "E_STEP_LIMIT";
        throw error;
      }
      let value;
      switch (instruction.op) {
        case "const": value = instruction.value; break;
        case "load": value = environment.get(instruction.symbol_id); break;
        case "binary":
          value = applyBinary(instruction.operator, registers.get(instruction.left), registers.get(instruction.right));
          break;
        case "store":
          value = registers.get(instruction.src);
          environment.set(instruction.symbol_id, value);
          break;
        case "return":
          value = registers.get(instruction.src);
          result = value;
          break;
        default: throw new Error(`unknown op ${instruction.op}`);
      }
      registers.set(instruction.dst, value);
    }
    return { value: result, steps };
  }
}

function applyBinary(operator, left, right) {
  switch (operator) {
    case "+": return left + right;
    case "-": return left - right;
    case "*": return left * right;
    case "/":
      if (right === 0) throw Object.assign(new Error("division by zero"), { code: "E_RUNTIME" });
      return Math.floor(left / right);
    case "%":
      if (right === 0) throw Object.assign(new Error("division by zero"), { code: "E_RUNTIME" });
      return ((left % right) + right) % right;
    case "<": return left < right;
    case "<=": return left <= right;
    case ">": return left > right;
    case ">=": return left >= right;
    case "==": return left === right;
    case "!=": return left !== right;
    default: throw new Error(`unknown operator ${operator}`);
  }
}

class Emitter {
  constructor(nodes, symbols) {
    this.nodes = new Map(nodes.map((node) => [node.id, node]));
    this.symbols = new Map(symbols.map((symbol) => [symbol.id, symbol]));
  }

  emit(programNode) {
    const lines = programNode.children.map((childId) => this.statement(this.nodes.get(childId)));
    return `${lines.join("\n")}\n`;
  }

  statement(node) {
    if (node.kind === "let") {
      const annotation = { t_integer: "number", t_string: "string", t_boolean: "boolean", t_unit: "void" }[node.type.id];
      return `let ${node.name}: ${annotation} = ${this.expression(this.nodes.get(node.children[0]))};`;
    }
    return this.expression(node);
  }

  expression(node) {
    switch (node.kind) {
      case "literal":
        if (node.value_kind === "boolean") return node.value ? "true" : "false";
        if (node.value_kind === "string") return JSON.stringify(node.value);
        return String(node.value);
      case "variable":
        return this.symbols.get(node.symbol.id).name;
      case "binary":
        return `(${this.expression(this.nodes.get(node.children[0]))} ${node.operator} ${this.expression(this.nodes.get(node.children[1]))})`;
      default:
        throw new Error(`cannot emit ${node.kind}`);
    }
  }
}

class Adapter {
  constructor(request) {
    this.request = request;
    this.source = request.source;
    this.sourceBytes = Buffer.from(this.source.text, "utf8");
    this.sourceSha = this.source.content_sha256;
    this.stage = request.options.stage;
    this.maxSteps = request.options.max_steps;
    this.diagnostics = [];
  }

  baseResponse() {
    return {
      schema_version: IR_SCHEMA,
      protocol_version: PROTOCOL_VERSION,
      request_id: this.request.request_id,
      language: "typescript",
      adapter: {
        id: ADAPTER_ID,
        version: ADAPTER_VERSION,
        runtime: { name: "node", version: process.version.replace(/^v/, "") },
      },
      status: "ok",
      stage: this.stage,
      source: {
        name: this.source.name,
        content_sha256: this.sourceSha,
        byte_size: this.source.byte_size,
      },
      program: null,
      artifacts: {},
      diagnostics: [],
    };
  }

  run() {
    const response = this.baseResponse();
    try {
      this.build(response);
    } catch (error) {
      if (error instanceof Rejected || error instanceof Unsupported) {
        this.diagnostics.push(error.diagnostic);
        response.status = error instanceof Unsupported ? "unsupported" : "rejected";
        response.program = null;
        response.artifacts = {};
        response.diagnostics = this.diagnostics;
      } else {
        throw error;
      }
    }
    return response;
  }

  build(response) {
    const builder = new Builder(this.sourceBytes, this.source.text);
    const tokens = new Lexer(builder).tokenize();
    const programNode = new Parser(builder, tokens).parseProgram();
    const nodes = builder.nodes.sort((a, b) => Number(a.id.slice(1)) - Number(b.id.slice(1)));
    const program = {
      schema_version: IR_SCHEMA,
      language: "typescript",
      entry: programNode.id,
      nodes,
      types: TYPE_TABLE,
      symbols: builder.symbols,
      result_type: programNode.type.id,
    };
    response.program = program;

    if (["lower", "emit", "execute", "all"].includes(this.stage)) {
      const lowerer = new Lowerer(nodes, builder.symbols);
      const resultRegister = lowerer.lower(programNode);
      program.lowered = {
        schema_version: LIR_SCHEMA,
        language: "typescript",
        instructions: lowerer.instructions,
        result: resultRegister,
        result_type: program.result_type,
      };
    }
    if (["emit", "all"].includes(this.stage)) {
      const emitted = new Emitter(nodes, builder.symbols).emit(programNode);
      response.artifacts = {
        emitted: { language: "typescript", text: emitted, sha256: sha256(Buffer.from(emitted, "utf8")) },
      };
    }
    if (["execute", "all"].includes(this.stage)) {
      if (!this.execute(response, program)) return;
    }
    response.status = "ok";
    response.diagnostics = this.diagnostics.sort((a, b) => {
      const left = a.span ? a.span.start_byte : -1;
      const right = b.span ? b.span.start_byte : -1;
      return left - right || String(a.code).localeCompare(String(b.code));
    });
  }

  execute(response, program) {
    const evaluator = new Evaluator(program.lowered.instructions, this.maxSteps);
    let result;
    try {
      result = evaluator.execute();
    } catch (error) {
      if (error.code !== "E_STEP_LIMIT" && error.code !== "E_RUNTIME") throw error;
      this.diagnostics.push({ code: error.code, severity: "error", message: error.message });
      response.status = "rejected";
      response.program = null;
      response.artifacts = {};
      response.execution = { status: "error", value: null, steps: error.code === "E_STEP_LIMIT" ? this.maxSteps : 0, code: error.code };
      response.diagnostics = this.diagnostics;
      return false;
    }
    const value = result.value;
    let valueKind = "unit";
    if (typeof value === "boolean") valueKind = "boolean";
    else if (typeof value === "number" && Number.isSafeInteger(value)) valueKind = "integer";
    else if (typeof value === "string") valueKind = "string";
    else if (value !== null) valueKind = "unknown";
    response.execution = { status: "ok", value, value_kind: valueKind, steps: result.steps };
    return true;
  }
}

function protocolResponse(request, code, message) {
  const unsupportedVersion = ["E_UNSUPPORTED_SCHEMA_VERSION", "E_UNSUPPORTED_PROTOCOL_VERSION"].includes(code);
  return {
    schema_version: IR_SCHEMA,
    protocol_version: PROTOCOL_VERSION,
    request_id: String(request.request_id || ""),
    language: String(request.language || ""),
    adapter: {
      id: ADAPTER_ID,
      version: ADAPTER_VERSION,
      runtime: { name: "node", version: process.version.replace(/^v/, "") },
    },
    status: unsupportedVersion ? "unsupported" : "rejected",
    stage: String((request.options || {}).stage || ""),
    source: {
      name: String((request.source || {}).name || ""),
      content_sha256: String((request.source || {}).content_sha256 || ""),
      byte_size: (request.source || {}).byte_size || 0,
    },
    program: null,
    artifacts: {},
    diagnostics: [{ code, severity: unsupportedVersion ? "unsupported" : "error", message }],
  };
}

function validateAndRun(request, protocol) {
  if (protocol !== PROTOCOL_VERSION || request.protocol_version !== PROTOCOL_VERSION) {
    return protocolResponse(request, "E_UNSUPPORTED_PROTOCOL_VERSION", `protocol_version must be ${PROTOCOL_VERSION}`);
  }
  if (request.schema_version !== REQUEST_SCHEMA) {
    return protocolResponse(request, "E_UNSUPPORTED_SCHEMA_VERSION", `request schema_version must be ${REQUEST_SCHEMA}`);
  }
  if (!request.source || typeof request.source.text !== "string") {
    return protocolResponse(request, "E_MISSING_SOURCE", "source.text is required");
  }
  const bytes = Buffer.from(request.source.text, "utf8");
  if (request.source.content_sha256 !== sha256(bytes)) {
    return protocolResponse(request, "E_SOURCE_HASH_MISMATCH", "source hash does not match source text");
  }
  if (request.source.byte_size !== bytes.length) {
    return protocolResponse(request, "E_SOURCE_SIZE", "source byte_size does not match source text");
  }
  if (request.language !== "typescript") {
    return protocolResponse(request, "E_ADAPTER_MISROUTING", `TypeScript adapter received language ${JSON.stringify(request.language)}`);
  }
  if (request.adapter_id !== ADAPTER_ID) {
    return protocolResponse(request, "E_ADAPTER_MISROUTING", `TypeScript adapter received adapter_id ${JSON.stringify(request.adapter_id)}`);
  }
  return new Adapter(request).run();
}

function parseArgv(argv) {
  const options = {};
  for (let index = 0; index < argv.length;) {
    const arg = argv[index];
    if (arg === "--protocol-version") {
      options.protocol = argv[index + 1];
      index += 2;
    } else if (arg === "--request") {
      options.request = argv[index + 1];
      index += 2;
    } else if (arg === "--response") {
      options.response = argv[index + 1];
      index += 2;
    } else if (arg === "--help") {
      process.stdout.write("usage: adapter.js --protocol-version 1 --request REQ.json --response RES.json\n");
      return null;
    } else {
      process.stderr.write(`unknown argument ${JSON.stringify(arg)}\n`);
      process.exit(2);
    }
  }
  if (!options.protocol || !options.request || !options.response) {
    process.stderr.write("missing --protocol-version, --request or --response\n");
    process.exit(2);
  }
  return options;
}

function main(argv) {
  const options = parseArgv(argv);
  if (!options) return 0;
  let request;
  try {
    request = JSON.parse(fs.readFileSync(options.request, "utf8"));
  } catch (error) {
    process.stderr.write(`cannot read request: ${error.name}: ${error.message}\n`);
    return 70;
  }
  let response;
  try {
    response = validateAndRun(request, Number(options.protocol));
  } catch (error) {
    process.stderr.write(`adapter failure: ${error.name}: ${error.message}\n${error.stack || ""}\n`);
    return 70;
  }
  fs.writeFileSync(options.response, `${JSON.stringify(stable(response))}\n`, "utf8");
  if (response.status === "ok") return 0;
  if (response.status === "rejected") return 2;
  if (response.status === "unsupported") {
    const codes = new Set(response.diagnostics.map((item) => item.code));
    return codes.has("E_UNSUPPORTED_SCHEMA_VERSION") || codes.has("E_UNSUPPORTED_PROTOCOL_VERSION") ? 3 : 4;
  }
  if (response.status === "blocked") return 5;
  return 70;
}

if (require.main === module) {
  process.exit(main(process.argv.slice(2)));
}
