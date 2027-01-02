"""W95.2 payment consumer. The caller validates the finite input domain."""


def decision(role, amount):
    fee = divmod(amount, 10)[0] + (3 if amount >= 375 else 5)
    if role in (0, 3) or amount in (0, 751):
        return [role, amount, 0, 0, fee, 0]
    if role == 2 or amount <= 250:
        return [role, amount, 1, 1, fee, amount + fee]
    return [role, amount, 1, 0, fee, 0]
