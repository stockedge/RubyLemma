#!/usr/bin/env python3
"""Turn actual OSEM Rails method observations into fixed Quint regression cases."""
import json
from pathlib import Path
import sys

source = Path(sys.argv[1] if len(sys.argv) > 1 else "actual_observations.json")
target = Path(sys.argv[2] if len(sys.argv) > 2 else "registration_possible_observations.qnt")
rows = json.loads(source.read_text())
if not isinstance(rows, list) or len(rows) != 192:
    raise SystemExit("expected the 192-case OSEM registration observation matrix")
lines = [
    "module osem_registration_probe {",
    "  pure def possible(required: bool, state: str, hasLimit: bool, limit: int, count: int): bool =",
    '    if (required and state == "confirmed") { if (hasLimit) { count < limit } else { true } } else { false }',
    "  var observed: bool",
    "  action init(value: bool): bool = observed' = value",
]
for index, row in enumerate(rows):
    if set(row) != {"required", "state", "limit", "count", "actual"}:
        raise SystemExit(f"invalid observation fields at index {index}")
    has_limit = row["limit"] is not None
    limit = row["limit"] if has_limit else 0
    lines.append(
        f'  run registrationCase{index}Test = '
        f'(init(possible({str(row["required"]).lower()}, "{row["state"]}", '
        f'{str(has_limit).lower()}, {limit}, {row["count"]}))).expect(observed == '
        f'{str(row["actual"]).lower()})'
    )
lines.append("}")
target.write_text("\n".join(lines) + "\n")
print(f"generated {len(rows)} OSEM observation checks: {target}")
