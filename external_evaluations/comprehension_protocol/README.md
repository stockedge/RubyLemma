# Comprehension study protocol (#43)

This directory records the **protocol and the external-evidence gate**, not a
human study result.

- `protocol_v1.json` (in `test/fixtures/comprehension/`) defines the neutral
  study design: metrics, counterbalanced order, prior-experience control,
  task-based review procedure, negative-effect reporting, and forbidden
  proof-count/line-count proxies. It has no participant responses.
- `design_gate.json` runs the design gate and the external-evidence wrapper on
  that protocol. Status is `external_required`; claims are `["no comprehension
  claim"]`.
- `synthetic_fixture_gate.json` runs the same wrapper on the existing
  `test/fixtures/spec_views/comprehension_study.json` fixture. The design gate
  accepts the numbers (`ready_for_analysis`), but the fixture has no human
  provenance, so the wrapper reports `insufficient_evidence`.

Reproduce:

```sh
ruby tools/architecture.rb comprehension \
  --study test/fixtures/comprehension/protocol_v1.json \
  --output external_evaluations/comprehension_protocol/design_gate.json

ruby tools/architecture.rb comprehension \
  --study test/fixtures/spec_views/comprehension_study.json \
  --output external_evaluations/comprehension_protocol/synthetic_fixture_gate.json
```

## Needed change outside this cluster

`RailsFormal::SpecViews::ComprehensionGate` validates the design but does not
require human-study provenance. A results-shaped file can therefore reach
`ready_for_analysis` without participants. The wrapper here closes that gap for
evaluation reports; the gate itself should also require a provenance block
(`kind: executed_human_study`, ethics approval, consent, and a pinned raw
response artifact) before any comprehension claim. `spec_views.rb` is owned by
another workstream, so this directory only records the needed change.

## External blocker

A real study needs human participants, consent, and ethical approval. None are
available in this checkout, so the result stays external and no accuracy,
duration, or improvement number is claimed.
