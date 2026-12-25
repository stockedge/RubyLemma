import json


def decision(role: int, amount: int) -> tuple[int, int, int, int]:
    if role not in (1, 2) or not 0 < amount <= 1000:
        return 0, 0, 0, 0
    fee = amount // 10 + (3 if amount >= 500 else 5)
    if amount <= 500 or role == 2:
        return 1, fee, 1, fee + amount
    return 1, fee, 0, 0


for role in range(-1, 4):
    for amount in range(-1, 1002):
        print(json.dumps([role, amount, *decision(role, amount)]))
