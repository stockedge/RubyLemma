# AXON-04 neutral candidate exchange fixture

This fixture is public and neutral. It contains no customer, internal, or
personal data.

It defines a small Boolean Policy IR fragment and three candidate-generation
routes:

- lightweight LLM route (recorded offline responses, explicit `recorded_offline` execution mode),
- high-end LLM route (recorded offline responses, explicit `recorded_offline` execution mode),
- deterministic local transformer (builds a candidate certificate without a model call).

All routes use the same request/response schema and the unchanged AXON-01
`PolicyCertificate.check_document` checker. The fixture fixes independent
expectations for:

1. the same candidate passing through every route with the same checker verdict;
2. recovery from a rejected candidate or provider failure to a later good candidate;
3. rejection when all candidates fail or when an attempt/time/cost limit stops retries;
4. recorded offline replay being distinct from real model execution.

The recorded responses contain candidate certificates written independently of
the deterministic transformer; the deterministic transformer's output is
compared against the expected accepted candidate digest rather than being used
to define the expectation.
