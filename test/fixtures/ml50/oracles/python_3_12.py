import json

calls = 0


def touch():
    global calls
    calls += 1
    return True


try:
    _ = 1 // 0
    zero = "ok"
except ZeroDivisionError:
    zero = "div_by_zero"

sc_result = False and touch()
unicode_val = "猫" + "🙂"

print(
    json.dumps(
        {
            "neg_lhs": -3 // 2,
            "neg_rhs": 3 // -2,
            "zero": zero,
            "max_plus_one": (2**63 - 1) + 1,
            "null": None,
            "short_circuit": [sc_result, calls],
            "unicode": unicode_val,
        }
    )
)
