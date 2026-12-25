#!/usr/bin/env python3
"""ML50 Python adapter for the versioned adapter CLI contract.

This adapter implements a small annotated Python subset.  It is self-contained
and never imports host code; the host validates the JSON response.
"""

import ast
import hashlib
import json
import sys
import traceback

IR_SCHEMA = "ml50.ir/1"
REQUEST_SCHEMA = "ml50.adapter-request/1"
LIR_SCHEMA = "ml50.lir/1"
PROTOCOL_VERSION = 1
ADAPTER_ID = "ml50-python"
ADAPTER_VERSION = "1.0.0"
NODE_HASH_SCHEMA = "ml50.node/1"
ARITHMETIC_OPS = {"+", "-", "*", "//", "%"}
COMPARE_OPS = {"<", "<=", ">", ">=", "==", "!="}
TYPE_NAMES = {
    "int": ("t_integer", "integer", "Integer"),
    "str": ("t_string", "string", "String"),
    "bool": ("t_boolean", "boolean", "Boolean"),
}
TYPE_TABLE = [
    {"id": "t_integer", "kind": "integer", "name": "Integer"},
    {"id": "t_string", "kind": "string", "name": "String"},
    {"id": "t_boolean", "kind": "boolean", "name": "Boolean"},
    {"id": "t_unit", "kind": "unit", "name": "Unit"},
]


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def scalar_json(value) -> str:
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"))


def node_content(node: dict) -> str:
    kind = node["kind"]
    if kind == "literal":
        return f"literal:{node['value_kind']}:{scalar_json(node['value'])}"
    if kind == "let":
        return f"let:{node['name']}"
    if kind == "binary":
        return f"binary:{node['operator']}"
    if kind in ("variable", "program"):
        return kind
    raise ValueError(f"unknown node kind {kind}")


def node_hash(node: dict) -> str:
    span = node["span"]
    symbol = node["symbol"]
    payload = "\n".join([
        NODE_HASH_SCHEMA,
        node["id"],
        node["kind"],
        str(span["start_byte"]),
        str(span["end_byte"]),
        node["type"]["id"],
        symbol["role"],
        str(symbol.get("id") or ""),
        ",".join(node["children"]),
        node_content(node),
    ])
    return sha256_bytes(payload.encode("utf-8"))


class Rejected(Exception):
    def __init__(self, diagnostic):
        super().__init__(diagnostic["message"])
        self.diagnostic = diagnostic


class Unsupported(Exception):
    def __init__(self, diagnostic):
        super().__init__(diagnostic["message"])
        self.diagnostic = diagnostic


class Builder:
    def __init__(self, source_bytes: bytes):
        self.source_bytes = source_bytes
        self.source_sha = sha256_bytes(source_bytes)
        self.text = source_bytes.decode("utf-8")
        self.lines = source_bytes.splitlines(keepends=True)
        self.line_offsets = []
        offset = 0
        for line in self.lines:
            self.line_offsets.append(offset)
            offset += len(line)
        if not self.line_offsets:
            self.line_offsets = [0]
        self.nodes = []
        self.symbols = []
        self.node_counter = 0
        self.symbol_counter = 0
        self.scopes = {}

    def position(self, byte_offset: int):
        line_index = 0
        for idx, start in enumerate(self.line_offsets):
            if byte_offset >= start:
                line_index = idx
            else:
                break
        return line_index + 1, byte_offset - self.line_offsets[line_index]

    def span_bytes(self, start_byte: int, end_byte: int):
        start_line, start_col = self.position(start_byte)
        end_line, end_col = self.position(end_byte)
        return {
            "start_line": start_line,
            "start_column": start_col,
            "start_byte": start_byte,
            "end_line": end_line,
            "end_column": end_col,
            "end_byte": end_byte,
            "source_sha256": self.source_sha,
        }

    def span_node(self, node):
        start = self.line_offsets[node.lineno - 1] + node.col_offset
        end = self.line_offsets[node.end_lineno - 1] + node.end_col_offset
        return self.span_bytes(start, end)

    def diagnostic(self, code, message, span, severity="error"):
        return {"code": code, "severity": severity, "message": message, "span": span}

    def add_node(self, kind, span, type_id, symbol, children, **extra):
        self.node_counter += 1
        node = {
            "id": f"n{self.node_counter}",
            "kind": kind,
            "span": span,
            "type": {"id": type_id},
            "symbol": symbol,
            "children": children,
        }
        node.update(extra)
        node["content_hash"] = node_hash(node)
        self.nodes.append(node)
        return node

    def literal(self, value, span):
        if isinstance(value, bool):
            value_kind, type_id = "boolean", "t_boolean"
        elif isinstance(value, int):
            value_kind, type_id = "integer", "t_integer"
        elif isinstance(value, str):
            value_kind, type_id = "string", "t_string"
        else:
            raise Unsupported(self.diagnostic("E_UNSUPPORTED_SYNTAX", "unsupported literal", span, "unsupported"))
        return self.add_node("literal", span, type_id, {"role": "none"}, [],
                             value_kind=value_kind, value=value)

    def variable(self, name, span):
        symbol = self.scopes.get(name)
        if not symbol:
            raise Rejected(self.diagnostic("E_UNDEFINED_SYMBOL", f"undefined name {name!r}", span))
        return self.add_node("variable", span, symbol["type_id"],
                             {"id": symbol["id"], "role": "reference"}, [])

    def binary(self, operator, left, right, span):
        left_type = left["type"]["id"]
        right_type = right["type"]["id"]
        if operator in ARITHMETIC_OPS:
            if left_type != "t_integer" or right_type != "t_integer":
                raise Rejected(self.diagnostic("E_TYPE_MISMATCH", f"operator {operator} requires integers", span))
            result_type = "t_integer"
        elif operator in COMPARE_OPS:
            if left_type != right_type:
                raise Rejected(self.diagnostic("E_TYPE_MISMATCH", "comparison operands must have the same type", span))
            result_type = "t_boolean"
        else:
            raise Unsupported(self.diagnostic("E_UNSUPPORTED_SYNTAX", f"unsupported operator {operator!r}", span, "unsupported"))
        return self.add_node("binary", span, result_type,
                             {"role": "operator", "name": operator},
                             [left["id"], right["id"]], operator=operator)

    def let(self, name, value_node, span):
        node = self.add_node("let", span, value_node["type"]["id"], {"role": "none"},
                             [value_node["id"]], name=name)
        self.symbol_counter += 1
        symbol = {
            "id": f"s{self.symbol_counter}",
            "name": name,
            "kind": "local",
            "node_id": node["id"],
            "type_id": value_node["type"]["id"],
            "scope": "program",
        }
        self.symbols.append(symbol)
        self.scopes[name] = symbol
        node["symbol"] = {"id": symbol["id"], "role": "definition"}
        node["content_hash"] = node_hash(node)
        return node

    def program(self, statements):
        if statements:
            start = statements[0]["span"]["start_byte"]
            end = statements[-1]["span"]["end_byte"]
            result_type = statements[-1]["type"]["id"]
        else:
            start = end = 0
            result_type = "t_unit"
        node = self.add_node("program", self.span_bytes(start, end), result_type,
                             {"role": "none"}, [statement["id"] for statement in statements])
        return node


class Parser:
    def __init__(self, builder: Builder):
        self.builder = builder

    def parse(self, module):
        statements = []
        for statement in module.body:
            statements.append(self.statement(statement))
        if not statements:
            raise Rejected(self.builder.diagnostic("E_EMPTY_PROGRAM", "program has no expressions",
                                                   self.builder.span_bytes(0, 0)))
        return self.builder.program(statements)

    def statement(self, node):
        if isinstance(node, ast.Assign):
            if len(node.targets) != 1 or not isinstance(node.targets[0], ast.Name):
                raise Unsupported(self.builder.diagnostic("E_UNSUPPORTED_SYNTAX", "only single-name assignment is supported",
                                                          self.builder.span_node(node), "unsupported"))
            name = node.targets[0].id
            value = self.expression(node.value)
            return self.define(name, value, None, node)
        if isinstance(node, ast.AnnAssign):
            if not isinstance(node.target, ast.Name) or node.value is None:
                raise Unsupported(self.builder.diagnostic("E_UNSUPPORTED_SYNTAX", "annotation must target a name and have a value",
                                                          self.builder.span_node(node), "unsupported"))
            annotation = self.annotation(node.annotation, node)
            value = self.expression(node.value)
            return self.define(node.target.id, value, annotation, node)
        if isinstance(node, ast.Expr):
            return self.expression(node.value)
        raise Unsupported(self.builder.diagnostic("E_UNSUPPORTED_SYNTAX",
                                                  f"unsupported Python statement {node.__class__.__name__}",
                                                  self.builder.span_node(node), "unsupported"))

    def annotation(self, node, owner):
        if isinstance(node, ast.Name) and node.id in TYPE_NAMES:
            type_id, _kind, _name = TYPE_NAMES[node.id]
            return type_id
        raise Unsupported(self.builder.diagnostic("E_UNSUPPORTED_SYNTAX", "unsupported type annotation",
                                                  self.builder.span_node(owner), "unsupported"))

    def define(self, name, value, annotation, owner):
        if annotation and annotation != value["type"]["id"]:
            raise Rejected(self.builder.diagnostic("E_TYPE_MISMATCH",
                                                   f"annotation {annotation} does not match inferred {value['type']['id']}",
                                                   self.builder.span_node(owner)))
        if name in self.builder.scopes:
            raise Rejected(self.builder.diagnostic("E_REBINDING_UNSUPPORTED", f"reassignment of {name!r} is unsupported",
                                                   self.builder.span_node(owner)))
        return self.builder.let(name, value, self.builder.span_node(owner))

    def expression(self, node):
        if isinstance(node, ast.Constant):
            if isinstance(node.value, float) or node.value is None:
                raise Unsupported(self.builder.diagnostic("E_UNSUPPORTED_SYNTAX", "unsupported literal type",
                                                          self.builder.span_node(node), "unsupported"))
            return self.builder.literal(node.value, self.builder.span_node(node))
        if isinstance(node, ast.Name):
            if not isinstance(node.ctx, ast.Load):
                raise Unsupported(self.builder.diagnostic("E_UNSUPPORTED_SYNTAX", "only reads are supported",
                                                          self.builder.span_node(node), "unsupported"))
            return self.builder.variable(node.id, self.builder.span_node(node))
        if isinstance(node, ast.BinOp):
            operator = self.operator(node.op, node)
            left = self.expression(node.left)
            right = self.expression(node.right)
            return self.builder.binary(operator, left, right, self.builder.span_node(node))
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            operand = self.expression(node.operand)
            if operand["type"]["id"] != "t_integer":
                raise Rejected(self.builder.diagnostic("E_TYPE_MISMATCH", "unary minus requires an integer",
                                                       self.builder.span_node(node)))
            return self.builder.binary("-", self.builder.literal(0, self.builder.span_node(node)),
                                       operand, self.builder.span_node(node))
        if isinstance(node, ast.Compare) and len(node.ops) == 1:
            operator = self.operator(node.ops[0], node)
            left = self.expression(node.left)
            right = self.expression(node.comparators[0])
            return self.builder.binary(operator, left, right, self.builder.span_node(node))
        raise Unsupported(self.builder.diagnostic("E_UNSUPPORTED_SYNTAX",
                                                  f"unsupported Python expression {node.__class__.__name__}",
                                                  self.builder.span_node(node), "unsupported"))

    def operator(self, node, owner):
        mapping = {
            ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.FloorDiv: "//", ast.Mod: "%",
            ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Eq: "==", ast.NotEq: "!=",
        }
        operator = mapping.get(type(node))
        if not operator:
            raise Unsupported(self.builder.diagnostic("E_UNSUPPORTED_SYNTAX", "unsupported operator",
                                                      self.builder.span_node(owner), "unsupported"))
        return operator


class Lowerer:
    def __init__(self, nodes, symbols):
        self.nodes = {node["id"]: node for node in nodes}
        self.symbol_names = {symbol["id"]: symbol["name"] for symbol in symbols}
        self.instructions = []
        self.counter = 0

    def lower(self, program_node):
        result = None
        for child_id in program_node["children"]:
            result = self.lower_node(self.nodes[child_id])
        if result is None:
            result = self.emit("const", value=None, value_kind="unit", type_id="t_unit", node_id=program_node["id"])
        self.emit("return", src=result, type_id=self.nodes[program_node["id"]]["type"]["id"], node_id=program_node["id"])
        return result

    def emit(self, op, **fields):
        self.counter += 1
        register = f"v{self.counter}"
        instruction = {"op": op, "dst": register}
        instruction.update(fields)
        self.instructions.append(instruction)
        return register

    def lower_node(self, node):
        kind = node["kind"]
        if kind == "literal":
            return self.emit("const", value=node["value"], value_kind=node["value_kind"],
                             type_id=node["type"]["id"], node_id=node["id"])
        if kind == "variable":
            symbol_id = node["symbol"]["id"]
            return self.emit("load", symbol_name=self.symbol_names[symbol_id], symbol_id=symbol_id,
                             type_id=node["type"]["id"], node_id=node["id"])
        if kind == "binary":
            left = self.lower_node(self.nodes[node["children"][0]])
            right = self.lower_node(self.nodes[node["children"][1]])
            return self.emit("binary", operator=node["operator"], left=left, right=right,
                             type_id=node["type"]["id"], node_id=node["id"])
        if kind == "let":
            value = self.lower_node(self.nodes[node["children"][0]])
            self.emit("store", symbol_name=node["name"], symbol_id=node["symbol"]["id"],
                      src=value, type_id=node["type"]["id"], node_id=node["id"])
            return value
        raise ValueError(f"cannot lower {kind}")


class Evaluator:
    class StepLimit(Exception):
        pass

    def __init__(self, instructions, max_steps):
        self.instructions = instructions
        self.max_steps = max_steps

    def execute(self):
        registers = {}
        environment = {}
        result = None
        steps = 0
        for instruction in self.instructions:
            steps += 1
            if steps > self.max_steps:
                raise self.StepLimit()
            op = instruction["op"]
            if op == "const":
                value = instruction["value"]
            elif op == "load":
                value = environment[instruction["symbol_id"]]
            elif op == "binary":
                value = self.apply_binary(instruction["operator"],
                                          registers[instruction["left"]], registers[instruction["right"]])
            elif op == "store":
                value = registers[instruction["src"]]
                environment[instruction["symbol_id"]] = value
            elif op == "return":
                value = registers[instruction["src"]]
                result = value
            else:
                raise ValueError(f"unknown op {op}")
            registers[instruction["dst"]] = value
        return {"value": result, "steps": steps}

    @staticmethod
    def apply_binary(operator, left, right):
        if operator == "+":
            return left + right
        if operator == "-":
            return left - right
        if operator == "*":
            return left * right
        if operator == "//":
            return left // right
        if operator == "%":
            return left % right
        if operator == "<":
            return left < right
        if operator == "<=":
            return left <= right
        if operator == ">":
            return left > right
        if operator == ">=":
            return left >= right
        if operator == "==":
            return left == right
        if operator == "!=":
            return left != right
        raise ValueError(f"unknown operator {operator}")


class Emitter:
    def __init__(self, nodes, symbols):
        self.nodes = {node["id"]: node for node in nodes}
        self.symbols = {symbol["id"]: symbol for symbol in symbols}

    def emit(self, program_node):
        lines = [self.statement(self.nodes[child_id]) for child_id in program_node["children"]]
        return "\n".join(lines) + "\n"

    def statement(self, node):
        if node["kind"] == "let":
            annotation = {
                "t_integer": "int", "t_string": "str", "t_boolean": "bool", "t_unit": "None",
            }[node["type"]["id"]]
            return f"{node['name']}: {annotation} = {self.expression(self.nodes[node['children'][0]])}"
        return self.expression(node)

    def expression(self, node):
        kind = node["kind"]
        if kind == "literal":
            if node["value_kind"] == "boolean":
                return "True" if node["value"] else "False"
            if node["value_kind"] == "string":
                return json.dumps(node["value"], ensure_ascii=False)
            return str(node["value"])
        if kind == "variable":
            return self.symbols[node["symbol"]["id"]]["name"]
        if kind == "binary":
            return (f"({self.expression(self.nodes[node['children'][0]])} {node['operator']} "
                    f"{self.expression(self.nodes[node['children'][1]])})")
        raise ValueError(f"cannot emit {kind}")


class Adapter:
    def __init__(self, request):
        self.request = request
        self.source = request["source"]
        self.source_bytes = self.source["text"].encode("utf-8")
        self.source_sha = self.source["content_sha256"]
        self.stage = request["options"]["stage"]
        self.max_steps = request["options"]["max_steps"]
        self.diagnostics = []

    def base_response(self):
        return {
            "schema_version": IR_SCHEMA,
            "protocol_version": PROTOCOL_VERSION,
            "request_id": self.request["request_id"],
            "language": "python",
            "adapter": {
                "id": ADAPTER_ID,
                "version": ADAPTER_VERSION,
                "runtime": {"name": "python", "version": sys.version.split()[0]},
            },
            "status": "ok",
            "stage": self.stage,
            "source": {
                "name": self.source["name"],
                "content_sha256": self.source_sha,
                "byte_size": self.source["byte_size"],
            },
            "program": None,
            "artifacts": {},
            "diagnostics": [],
        }

    def run(self):
        response = self.base_response()
        try:
            self.build(response)
        except Unsupported as error:
            self.diagnostics.append(error.diagnostic)
            response["status"] = "unsupported"
            response["program"] = None
            response["artifacts"] = {}
            response["diagnostics"] = self.diagnostics
        except Rejected as error:
            self.diagnostics.append(error.diagnostic)
            response["status"] = "rejected"
            response["program"] = None
            response["artifacts"] = {}
            response["diagnostics"] = self.diagnostics
        return response

    def build(self, response):
        try:
            module = ast.parse(self.source["text"])
        except SyntaxError as error:
            span = Builder(self.source_bytes).span_bytes(
                max(0, (error.offset or 1) - 1), max(0, error.offset or 1)
            )
            raise Rejected({"code": "E_PARSE_ERROR", "severity": "error",
                            "message": str(error.msg), "span": span})
        builder = Builder(self.source_bytes)
        program_node = Parser(builder).parse(module)
        nodes = sorted(builder.nodes, key=lambda node: int(node["id"][1:]))
        program = {
            "schema_version": IR_SCHEMA,
            "language": "python",
            "entry": program_node["id"],
            "nodes": nodes,
            "types": TYPE_TABLE,
            "symbols": builder.symbols,
            "result_type": program_node["type"]["id"],
        }
        response["program"] = program

        if self.stage in ("lower", "emit", "execute", "all"):
            lowerer = Lowerer(nodes, builder.symbols)
            result_register = lowerer.lower(program_node)
            program["lowered"] = {
                "schema_version": LIR_SCHEMA,
                "language": "python",
                "instructions": lowerer.instructions,
                "result": result_register,
                "result_type": program["result_type"],
            }
        if self.stage in ("emit", "all"):
            emitted = Emitter(nodes, builder.symbols).emit(program_node)
            response["artifacts"] = {
                "emitted": {
                    "language": "python",
                    "text": emitted,
                    "sha256": sha256_bytes(emitted.encode("utf-8")),
                }
            }
        if self.stage in ("execute", "all"):
            if not self.execute(response, program):
                return
        response["status"] = "ok"
        response["diagnostics"] = sorted(
            self.diagnostics, key=lambda item: item.get("span", {}).get("start_byte", -1)
        )

    def execute(self, response, program):
        evaluator = Evaluator(program["lowered"]["instructions"], self.max_steps)
        try:
            result = evaluator.execute()
        except Evaluator.StepLimit:
            self.diagnostics.append({"code": "E_STEP_LIMIT", "severity": "error",
                                     "message": f"execution exceeded {self.max_steps} steps"})
            response["status"] = "rejected"
            response["execution"] = {"status": "error", "value": None, "steps": self.max_steps, "code": "E_STEP_LIMIT"}
            response["program"] = None
            response["artifacts"] = {}
            response["diagnostics"] = self.diagnostics
            return False
        except ZeroDivisionError:
            self.diagnostics.append({"code": "E_RUNTIME", "severity": "error", "message": "division by zero"})
            response["status"] = "rejected"
            response["execution"] = {"status": "error", "value": None, "steps": 0, "code": "E_RUNTIME"}
            response["program"] = None
            response["artifacts"] = {}
            response["diagnostics"] = self.diagnostics
            return False
        value = result["value"]
        if isinstance(value, bool):
            value_kind = "boolean"
        elif isinstance(value, int):
            value_kind = "integer"
        elif isinstance(value, str):
            value_kind = "string"
        elif value is None:
            value_kind = "unit"
        else:
            value_kind = "unknown"
        response["execution"] = {
            "status": "ok", "value": value, "value_kind": value_kind, "steps": result["steps"],
        }
        return True


def protocol_response(request, code, message):
    unsupported_version = code in ("E_UNSUPPORTED_SCHEMA_VERSION", "E_UNSUPPORTED_PROTOCOL_VERSION")
    return {
        "schema_version": IR_SCHEMA,
        "protocol_version": PROTOCOL_VERSION,
        "request_id": str(request.get("request_id", "")),
        "language": str(request.get("language", "")),
        "adapter": {
            "id": ADAPTER_ID,
            "version": ADAPTER_VERSION,
            "runtime": {"name": "python", "version": sys.version.split()[0]},
        },
        "status": "unsupported" if unsupported_version else "rejected",
        "stage": str((request.get("options") or {}).get("stage", "")),
        "source": {
            "name": str((request.get("source") or {}).get("name", "")),
            "content_sha256": str((request.get("source") or {}).get("content_sha256", "")),
            "byte_size": (request.get("source") or {}).get("byte_size") or 0,
        },
        "program": None,
        "artifacts": {},
        "diagnostics": [{
            "code": code,
            "severity": "unsupported" if unsupported_version else "error",
            "message": message,
        }],
    }


def validate_and_run(request, protocol):
    if (protocol != PROTOCOL_VERSION or type(request.get("protocol_version")) is not int
            or request["protocol_version"] != PROTOCOL_VERSION):
        return protocol_response(request, "E_UNSUPPORTED_PROTOCOL_VERSION",
                                 f"protocol_version must be {PROTOCOL_VERSION}")
    if request.get("schema_version") != REQUEST_SCHEMA:
        return protocol_response(request, "E_UNSUPPORTED_SCHEMA_VERSION",
                                 f"request schema_version must be {REQUEST_SCHEMA}")
    source = request.get("source")
    if not isinstance(source, dict) or not isinstance(source.get("text"), str):
        return protocol_response(request, "E_MISSING_SOURCE", "source.text is required")
    source_bytes = source["text"].encode("utf-8")
    if source.get("content_sha256") != sha256_bytes(source_bytes):
        return protocol_response(request, "E_SOURCE_HASH_MISMATCH", "source hash does not match source text")
    if source.get("byte_size") != len(source_bytes):
        return protocol_response(request, "E_SOURCE_SIZE", "source byte_size does not match source text")
    if request.get("language") != "python":
        return protocol_response(request, "E_ADAPTER_MISROUTING",
                                 f"Python adapter received language {request.get('language')!r}")
    if request.get("adapter_id") != ADAPTER_ID:
        return protocol_response(request, "E_ADAPTER_MISROUTING",
                                 f"Python adapter received adapter_id {request.get('adapter_id')!r}")
    return Adapter(request).run()


def parse_argv(argv):
    options = {}
    index = 0
    while index < len(argv):
        arg = argv[index]
        if arg == "--protocol-version":
            options["protocol"] = argv[index + 1]
            index += 2
        elif arg == "--request":
            options["request"] = argv[index + 1]
            index += 2
        elif arg == "--response":
            options["response"] = argv[index + 1]
            index += 2
        elif arg == "--help":
            print("usage: adapter.py --protocol-version 1 --request REQ.json --response RES.json")
            return None
        else:
            print(f"unknown argument {arg!r}", file=sys.stderr)
            raise SystemExit(2)
    if not all(options.get(key) for key in ("protocol", "request", "response")):
        print("missing --protocol-version, --request or --response", file=sys.stderr)
        raise SystemExit(2)
    return options


def main(argv):
    options = parse_argv(argv)
    if options is None:
        return 0
    try:
        with open(options["request"], "rb") as handle:
            request = json.loads(handle.read().decode("utf-8"))
    except Exception as error:  # noqa: BLE001 - protocol boundary
        print(f"cannot read request: {type(error).__name__}: {error}", file=sys.stderr)
        return 70
    try:
        response = validate_and_run(request, int(options["protocol"]))
    except Exception as error:  # noqa: BLE001 - protocol boundary
        print(f"adapter failure: {type(error).__name__}: {error}", file=sys.stderr)
        traceback.print_exc()
        return 70
    with open(options["response"], "wb") as handle:
        handle.write(json.dumps(response, sort_keys=True, separators=(",", ":"),
                                ensure_ascii=False).encode("utf-8") + b"\n")
    status = response["status"]
    if status == "ok":
        return 0
    if status == "rejected":
        return 2
    if status == "unsupported":
        codes = {item.get("code") for item in response.get("diagnostics", [])}
        return 3 if codes & {"E_UNSUPPORTED_SCHEMA_VERSION", "E_UNSUPPORTED_PROTOCOL_VERSION"} else 4
    if status == "blocked":
        return 5
    return 70


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
