# AXON-05 neutral fixtures

These fixtures are public and neutral. They contain no customer, internal, or
personal data.

- `neutral_method_comparison/raw.json` is a neutral **reference input** for
  AXON-05 C1-C4. Its `provenance.kind` is `neutral_reference_fixture` and its
  execution status is `not_run`: it is not an executed measurement. It exercises
  sequential addition, standalone results, leave-one-out ablation, order
  dependence, published-real-defect vs artificial-mutant cohorts, false
  positives, unverifiable/not_applicable/not_run outcomes, and unmeasured vs
  zero cost/time fields.
- `neutral_cost_benefit/raw.json` is a neutral **reference input** for
  GAP.209.1 fixed/adjusted cost attribution for #43 and #47 and for GAP.209.2
  measured-comprehension vs assumed-incident sensitivity across pessimistic,
  baseline, and optimistic scenarios. It is not an executed accounting result.

Regenerate JSON and Markdown tables with:

```sh
ruby tools/axon05.rb compare \
  --raw test/fixtures/axon05/neutral_method_comparison/raw.json \
  --json-out OUT/comparison.json --markdown-out OUT/comparison.md

ruby tools/axon05.rb economics \
  --input test/fixtures/axon05/neutral_cost_benefit/raw.json \
  --output OUT/economics.json --markdown OUT/economics.md
```

Unmeasured values are `null` or `"unmeasured"` and are never silently converted
to zero. Detection counts are finite observations and never claim a general
defect-free guarantee.
