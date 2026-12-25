# External and executed evaluation evidence

Each directory states whether it is executed evidence, synthetic input, or an
external blocker.

| Directory | Kind | Summary |
|---|---|---|
| `rubycore_ruby4_matrix/` | executed | 27 supported features matched CRuby 4; 10 declared boundaries fail closed |
| `neutral_matrix/` | executed | six neutral apps × four methods × two modes × two seeds; Z3 + Lean + mutation + coverage |
| `bidirectional_demo/` | executed | Ruby↔Lean cores plus a real Rails/Action Pack request boundary |
| `end_to_end/` | executed | bounded composition of one declared chain with the dual-path run; no new theorem claimed |
| `architecture/` | executed | layer and composition boundary report (`linked_with_contracts`) |
| `comprehension_protocol/` | protocol only | design gate + `external_required`/`insufficient_evidence`; no human results |

Human comprehension and arbitrary multi-application OSS evaluation remain
external. None of these reports promotes a test, a model check, or a linked
declaration into a kernel-checked theorem.
