# Neutral Rails tenant authorization requirement

Version: 1.0.0

This is a synthetic, publicly shareable requirement used only to exercise the
AXON-03 shared-misconception audit. It contains no customer or internal data.

## Normative behaviour

An actor may perform the protected update on a resource only when both hold:

1. the actor's role is `admin`; and
2. the actor and the resource belong to the same tenant.

A successful authorization performs exactly one database update. A denied
authorization performs zero database updates. The authorization decision and
the database-write observation are both part of the required observation set.

## Fixed expected results

The expected results were fixed from this requirement before the specification
artifact was authored. They are recorded in `expectations.json` and are never
derived from the specification, implementation, proof, or another generated
artifact.

| Case | Role | Actor tenant | Resource tenant | allowed | db_writes |
|---|---|---|---|---|---|
| same_tenant_admin_allowed | admin | tenant-a | tenant-a | true | 1 |
| different_tenant_admin_denied | admin | tenant-a | tenant-b | false | 0 |
| regular_user_same_tenant_denied | member | tenant-a | tenant-a | false | 0 |
| regular_user_different_tenant_denied | member | tenant-a | tenant-b | false | 0 |

The finite case projection covers both admitted roles and both tenant-relation
classes (same tenant and different tenant). Inputs outside `{admin, member}`
are outside this fixture's declared domain and are not silently approximated.
