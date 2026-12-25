"""Recognize the C17 packet profile from Clang JSON, preserving byte ranges."""
from pathlib import Path

SHAPE = Path(__file__).with_name("bounds.ast")


def lower(tree, source):
    if not source.isascii() or any(x in source for x in ("#", "%:", "??", "\\", "\0")):
        raise ValueError("preprocessing outside profile")
    if tree["kind"] != "TranslationUnitDecl":
        raise ValueError("expected translation unit")
    nodes, lines, constants, symbols = [], [], [], {}

    def visit(n, depth):
        kind = n["kind"]
        name = n.get("name", "")
        ty = n.get("type", {}).get("qualType", "")
        if kind in ("ParmVarDecl", "VarDecl", "FieldDecl"):
            symbols[name] = n["id"]
        if kind == "DeclRefExpr":
            ref = n["referencedDecl"]
            name = ref["name"]
            if symbols.get(name) != ref["id"]:
                raise ValueError("unresolved symbol")
        if kind == "MemberExpr" and n["referencedMemberDecl"] != symbols["bytes"]:
            raise ValueError("unresolved field")
        if kind == "RecordDecl" and n.get("tagUsed") != "struct":
            raise ValueError("unexpected layout")
        if n.get("storageClass") or n.get("inline") or n.get("isArrow"):
            raise ValueError("unsupported declaration or access")
        begin, end = n["range"]["begin"], n["range"]["end"]
        span = [begin["offset"], end["offset"] + end["tokLen"]]
        if not 0 <= span[0] < span[1] <= len(source):
            raise ValueError("missing source span")
        op = n.get("opcode", n.get("castKind", ""))
        value = n.get("value", "")
        if kind == "IntegerLiteral":
            constants.append(int(value))
        lines.append("  " * depth + " ".join(filter(None, (kind, name, ty, op, value))))
        nodes.append(dict(kind=kind, name=name, type=ty, operation=op, value=value, span=span))
        for child in n.get("inner", []):
            visit(child, depth + 1)

    for node in tree["inner"]:
        if not node.get("isImplicit"):
            visit(node, 0)
    shape = "\n".join(lines)
    if shape != SHAPE.read_text(encoding="utf-8").strip():
        raise ValueError("unrecognized typed syntax or conversion")
    low, high, bounds, maximum, overflow = constants
    return dict(profile="c17-packet/1", nodes=nodes, plan=[low, high, maximum, bounds, overflow])
