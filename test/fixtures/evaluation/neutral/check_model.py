#!/usr/bin/env python3
"""Bounded SMT model checks for the neutral evaluation fixtures.

These checks encode the reduced fixture semantics in Z3 and ask for a model of
the negation of each property. `unsat` means the property holds over the
declared input domain; `sat` returns a counterexample. This is a solver check
over the encoded domain, not a proof that the Ruby parser or CRuby integer
semantics agree with the encoding.
"""

import argparse
import json

from z3 import And, Bool, BoolVal, If, Int, IntVal, Not, Or, Solver, sat, unsat


def check(solver, label):
    result = solver.check()
    if result == unsat:
        return {"property": label, "status": "proved"}
    if result == sat:
        model = solver.model()
        return {
            "property": label,
            "status": "counterexample",
            "model": {str(d): str(model[d]) for d in model.decls()},
        }
    return {"property": label, "status": "unknown", "reason": str(result)}


def authorization():
    # Symbolic domains: role 0=admin, 1=manager, 2=member, 3=guest.
    role = Int("role")
    own = Int("own_department")
    resource = Int("resource_department")
    archived = Bool("archived")
    action = Int("action")  # 0=read, 1=approve, 2=delete
    amount = Int("amount")
    limit = Int("approval_limit")
    domain = And(role >= 0, role <= 3, own >= 0, own <= 2, resource >= 0, resource <= 2,
                 action >= 0, action <= 2, amount >= 0, limit >= 0)

    def authorize(role, action, archived, own, resource):
        is_read = action == 0
        return If(And(archived, Not(is_read)), BoolVal(False),
                  If(role == 0, BoolVal(True),
                     If(role == 1, own == resource,
                        If(role == 2, And(own == resource, is_read), BoolVal(False)))))

    checks = []
    s = Solver()
    s.add(domain, archived, action != 0, authorize(role, action, archived, own, resource))
    checks.append(check(s, "archived non-read is denied"))
    s = Solver()
    s.add(domain, role == 0, action == 0, Not(authorize(role, action, archived, own, resource)))
    checks.append(check(s, "admin can read"))
    s = Solver()
    s.add(domain, role == 2, action == 1, authorize(role, action, archived, own, resource))
    checks.append(check(s, "member cannot approve"))
    s = Solver()
    s.add(domain, role == 1, own != resource, authorize(role, action, archived, own, resource))
    checks.append(check(s, "manager of another department is denied"))
    return checks


def approval():
    requester = Int("requester")
    approver = Int("approver")
    amount = Int("amount")
    limit = Int("limit")
    blocked = Bool("blocked")
    domain = And(requester >= 0, requester <= 3, approver >= 0, approver <= 3,
                 amount >= 0, amount <= 1000, limit >= 0, limit <= 1000)
    approve = If(blocked, BoolVal(False),
                 If(requester == approver, BoolVal(False), amount <= limit))
    checks = []
    s = Solver()
    s.add(domain, approve, blocked)
    checks.append(check(s, "blocked request is denied"))
    s = Solver()
    s.add(domain, approve, requester == approver)
    checks.append(check(s, "self approval is denied"))
    s = Solver()
    s.add(domain, approve, amount > limit)
    checks.append(check(s, "accepted request fits the limit"))
    return checks


def calculation():
    total = Int("total")
    used = Int("used")
    period = Int("period")
    domain = And(total >= 0, used >= 0, period >= 1, used <= period)
    prorate = total * used / period
    checks = []
    s = Solver()
    s.add(domain, Or(prorate < 0, prorate > total))
    checks.append(check(s, "prorate is within [0, total]"))
    s = Solver()
    remaining = total - prorate
    s.add(domain, remaining < 0)
    checks.append(check(s, "remaining is non-negative"))
    s = Solver()
    s.add(domain, prorate + remaining != total)
    checks.append(check(s, "prorate + remaining = total"))
    return checks


def billing():
    unit = Int("unit_cents")
    quantity = Int("quantity")
    bps = Int("discount_bps")
    domain = And(unit >= 0, unit <= 100000, quantity >= 0, quantity <= 1000,
                 bps >= 0, bps <= 10000)
    gross = unit * quantity
    discount = gross * bps / 10000
    total = gross - discount
    checks = []
    s = Solver()
    s.add(domain, Or(total < 0, total > gross))
    checks.append(check(s, "discounted total is within [0, gross]"))
    s = Solver()
    s.add(domain, total + discount != gross)
    checks.append(check(s, "total + discount = gross"))
    return checks


def concurrency():
    current = Int("current_version")
    expected = Int("expected_version")
    seats = Int("seats_left")
    requested = Int("requested")
    domain = And(current >= 0, current <= 10, expected >= 0, expected <= 10,
                 seats >= 0, seats <= 100, requested >= 0, requested <= 200)
    commit = And(current == expected, requested <= seats)
    checks = []
    s = Solver()
    s.add(domain, commit, requested > seats)
    checks.append(check(s, "accepted request fits seats"))
    s = Solver()
    s.add(domain, commit, current != expected)
    checks.append(check(s, "accepted version matches expected"))
    return checks


def sync():
    local_version = Int("local_version")
    remote_version = Int("remote_version")
    base_version = Int("base_version")
    local_value = Int("local_value")
    remote_value = Int("remote_value")
    domain = And(local_version >= 0, local_version <= 6, remote_version >= 0, remote_version <= 6,
                 base_version >= 0, base_version <= 6,
                 local_value >= 0, local_value <= 100, remote_value >= 0, remote_value <= 100)
    # status: 0=in_sync, 1=remote_wins, 2=local_wins, 3=conflict ; value: -1 = none
    status = If(local_version == remote_version, IntVal(0),
                If(local_version < remote_version, IntVal(1),
                   If(remote_version < base_version, IntVal(2), IntVal(3))))
    value = If(local_version == remote_version, local_value,
               If(local_version < remote_version, remote_value,
                  If(remote_version < base_version, local_value, IntVal(-1))))
    checks = []
    s = Solver()
    s.add(domain, local_version == remote_version, Or(status != 0, value != local_value))
    checks.append(check(s, "same version is in sync with the local value"))
    s = Solver()
    s.add(domain, local_version < remote_version, Or(status != 1, value != remote_value))
    checks.append(check(s, "newer remote wins"))
    s = Solver()
    s.add(domain, remote_version < local_version, base_version <= remote_version,
          Or(status != 3, value != -1))
    checks.append(check(s, "conflict has no value"))
    return checks


APPS = {
    "authorization": authorization,
    "calculation": calculation,
    "approval": approval,
    "sync": sync,
    "billing": billing,
    "concurrency": concurrency,
}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--app", required=True, choices=sorted(APPS))
    args = parser.parse_args()
    checks = APPS[args.app]()
    status = "counterexample" if any(c["status"] == "counterexample" for c in checks) else (
        "unknown" if any(c["status"] == "unknown" for c in checks) else "proved")
    print(json.dumps({
        "status": status,
        "app": args.app,
        "solver": f"z3 {__import__('z3').get_version_string()}",
        "scope": "Encoded reduced semantics over the declared bounded integer/boolean domain; Ruby/RubyCore agreement is not proved.",
        "checks": checks,
    }, indent=2))
    return 0 if status == "proved" else 1


if __name__ == "__main__":
    raise SystemExit(main())
