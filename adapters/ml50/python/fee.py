"""CPython 3.12 annotated fee profile. Only the certified binding layout is admitted."""
import ast
import json

PARAMS = {"active": "bool", "amount": "int", "limit": "int | None",
          "approvals": "list[int]", "divisor": "int", "bonus": "bool"}


def lower(source):
    tree = ast.parse(source, feature_version=(3, 12), type_comments=True)
    if tree.type_ignores or len(tree.body) != 1 or not isinstance(tree.body[0], ast.FunctionDef):
        raise ValueError("expected one function")
    fn = tree.body[0]
    args = fn.args
    if (fn.name != "fee" or fn.decorator_list or fn.type_params or fn.type_comment
            or args.vararg or args.kwarg or args.posonlyargs or args.kwonlyargs or args.defaults
            or [p.arg for p in args.args] != list(PARAMS)
            or any(not p.annotation or ast.unparse(p.annotation) != PARAMS[p.arg]
                   or p.type_comment for p in args.args)
            or not fn.returns or ast.unparse(fn.returns) != "int | None"
            or len(fn.body) != 1 or not isinstance(fn.body[0], ast.Return)):
        raise ValueError("unsupported signature or statements")
    nodes = []

    def record(node, kind, text):
        nodes.append(dict(span=[node.lineno, node.col_offset, node.end_lineno, node.end_col_offset],
                          type=kind, expr=text))
        return text

    def value(node):
        if isinstance(node, ast.Name) and node.id in PARAMS:
            return record(node, PARAMS[node.id], f'(.var "{node.id}")')
        raise ValueError("unresolved binding or expression")

    def condition(node):
        if isinstance(node, ast.BoolOp) and isinstance(node.op, ast.And):
            parts = [condition(n) for n in node.values]
            last = parts.pop()
            for part in reversed(parts):
                last = f"(.bin .and {part} {last})"
            return record(node, "condition", last)
        if isinstance(node, ast.Compare) and len(node.ops) == 1:
            right = node.comparators[0]
            if (isinstance(node.ops[0], ast.IsNot) and isinstance(node.left, ast.Name)
                    and node.left.id == "limit" and isinstance(right, ast.Constant) and right.value is None):
                return record(node, "bool", '(.var "limit_present")')
            if isinstance(node.ops[0], ast.LtE):
                return record(node, "bool", f"(.bin .le {value(node.left)} {value(right)})")
        return value(node)

    def arithmetic(node):
        if isinstance(node, ast.BinOp):
            op = {ast.Add: "add", ast.FloorDiv: "div", ast.Mod: "mod"}.get(type(node.op))
            if op:
                return record(node, "int", f"(.bin .{op} {arithmetic(node.left)} {arithmetic(node.right)})")
        return value(node)

    body = fn.body[0].value
    if not (isinstance(body, ast.IfExp) and isinstance(body.orelse, ast.Constant)
            and body.orelse.value is None):
        raise ValueError("expected optional result")
    cond = condition(body.test)
    fee = arithmetic(body.body)
    # Restrict narrowing to the proven order. The kernel also checks the full
    # expression against the theorem before any generated Python is executed.
    if cond != ('(.bin .and (.var "active") (.bin .and (.var "approvals") '
                '(.bin .and (.var "limit_present") (.bin .le (.var "amount") (.var "limit")))))'):
        raise ValueError("unproven control flow")
    if fee != ('(.bin .add (.bin .add (.bin .div (.var "amount") (.var "divisor")) '
               '(.bin .mod (.var "amount") (.var "divisor"))) (.var "bonus"))'):
        raise ValueError("unproven arithmetic")
    other = record(body.orelse, "None", "(.lit .none)")
    expr = record(body, "int | None", f"(.ite {cond} {fee} {other})")
    return dict(profile="python-fee/1", parameters=PARAMS, nodes=nodes, expr=expr)


if __name__ == "__main__":
    import sys
    print(json.dumps(lower(sys.stdin.read())))
