"""Closed C++20 value-record fee profile. Locations are UTF-8 byte intervals."""
from pathlib import Path


def lower(tree, source):
    if not source.isascii() or any(x in source for x in ("#", "%:", "\\", "\0")):
        raise ValueError("unsupported preprocessing")
    if tree["kind"] != "TranslationUnitDecl":
        raise ValueError("expected translation unit")
    nodes, shape, constants, targets = [], [], [], []
    declarations = {}

    def visit(n, depth):
        if n.get("isImplicit"):
            return
        kind = n["kind"]
        name = n.get("name", "")
        ty = n.get("type", {}).get("qualType", "")
        op = n.get("opcode", n.get("castKind", ""))
        if n.get("storageClass") or n.get("inline") or n.get("isArrow") and n.get("name") not in ("trace", "tag"):
            raise ValueError("unsupported declaration or member access")
        if kind == "CXXRecordDecl" and n.get("tagUsed") != "struct":
            raise ValueError("unexpected record layout")
        if kind in ("FunctionDecl", "ParmVarDecl", "VarDecl", "FieldDecl"):
            declarations[n["id"]] = (name, ty)
        if kind == "DeclRefExpr":
            ref = n["referencedDecl"]
            name = ref["name"]
            if declarations.get(ref["id"]) != (name, ref["type"]["qualType"]):
                raise ValueError("unresolved or inconsistent symbol")
            if name == "price":
                targets.append(ty)
        if kind == "MemberExpr" and declarations[n["referencedMemberDecl"]][0] != name:
            raise ValueError("unresolved member")
        begin, end = n["range"]["begin"], n["range"]["end"]
        span = [begin["offset"], end["offset"] + end["tokLen"]]
        if not 0 <= span[0] < span[1] <= len(source):
            raise ValueError("invalid source span")
        if kind == "IntegerLiteral":
            constants.append(int(n["value"]))
        shape.append("  " * depth + " ".join(filter(None, (kind, name, ty, op))))
        nodes.append(dict(kind=kind, name=name, type=ty, operation=op, span=span,
                          value=n.get("value"), depth=depth))
        for child in n.get("inner", []):
            visit(child, depth + 1)

    for node in tree["inner"]:
        visit(node, 0)
    if "\n".join(shape) != Path(__file__).with_name("fee.ast").read_text(encoding="utf-8").strip():
        raise ValueError("unsupported typed tree")
    if targets != ["int (unsigned int)", "int (int)"] or len(constants) != 9:
        raise ValueError("unsupported overload or plan")
    return dict(profile="cpp20-fee/1", nodes=nodes, targets=targets, plan=constants)
