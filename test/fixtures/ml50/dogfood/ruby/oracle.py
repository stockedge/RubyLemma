#!/usr/bin/env python3
"""Independent integer oracle for the Issue #95 payment contract."""

import json
import sys


def decide(role: int, amount: int) -> list[int]:
    allowed = role in (1, 2) and 1 <= amount <= 750
    approved = allowed and (role == 2 or amount <= 250)
    fee = amount // 10 + (5 if amount < 375 else 3)
    net = amount + fee if approved else 0
    return [role, amount, int(allowed), int(approved), fee, net]


if __name__ == "__main__":
    request = sys.stdin.read()
    if request:
        inputs = json.loads(request)
        if not isinstance(inputs, list) or any(
            not isinstance(row, list)
            or len(row) != 2
            or any(type(value) is not int for value in row)
            for row in inputs
        ):
            raise SystemExit("input rows must contain two integers")
    else:
        inputs = [[role, amount] for role in range(4) for amount in range(752)]
    print(json.dumps([decide(role, amount) for role, amount in inputs]))
