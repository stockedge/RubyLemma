#!/usr/bin/env python3
"""Require the OSEM RubyCore refinement lemmas to use only approved axioms."""

import re
import sys
from pathlib import Path

EXPECTED_THEOREMS = {
    "rubyCore_rejects_nonconfirmed",
    "rubyCore_unlimited_returns_requirement",
    "rubyCore_finite_limit_matches_integer_order",
    "rubyCore_finite_limit_matches_comparison",
    "rubyCore_refines_abstraction_nonconfirmed",
    "rubyCore_refines_abstraction_unlimited",
    "rubyCore_refines_abstraction_finite_limit",
    "rubyCore_refines_abstraction_disabled",
    "rubyCore_refines_abstraction_all",
    "extracted_registration_method_matches_model",
}
EXPECTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_NO_AXIOMS = {"extracted_registration_method_matches_model"}

if len(sys.argv) != 2:
    raise SystemExit("usage: check_osem_rubycore_axioms.py LEAN_OUTPUT")

lines = Path(sys.argv[1]).read_text().splitlines()
found = {}
pattern = re.compile(r"^'OsemRubyCore\.(?P<name>[^']+)' depends on axioms: \[(?P<axioms>[^]]*)\]$")
for line in lines:
    match = pattern.match(line.strip())
    if match:
        found[match.group("name")] = {
            name.strip() for name in match.group("axioms").split(",") if name.strip()
        }
    else:
        match = re.match(r"^'OsemRubyCore\.(?P<name>[^']+)' does not depend on any axioms$", line.strip())
        if match:
            found[match.group("name")] = set()

if set(found) != EXPECTED_THEOREMS:
    raise SystemExit(
        f"expected axiom reports for {sorted(EXPECTED_THEOREMS)}, got {sorted(found)}"
    )
for name, axioms in found.items():
    expected = set() if name in EXPECTED_NO_AXIOMS else EXPECTED_AXIOMS
    if axioms != expected:
        raise SystemExit(f"{name} uses unexpected axioms: {sorted(axioms)}")
print(f"Audited {len(found)} OSEM RubyCore theorems: exact axiom allowlist matched")
