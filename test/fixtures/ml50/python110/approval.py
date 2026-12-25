def fee(active: bool, amount: int, limit: int | None, approvals: list[int], divisor: int, bonus: bool) -> int | None:
    return amount // divisor + amount % divisor + bonus if active and approvals and limit is not None and amount <= limit else None
