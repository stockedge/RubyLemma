# Ruby Legacy CLI Compatibility & ML50 Migration Guide (#94)

This guide documents compatibility guarantees for the existing Ruby CLIs and how to migrate eligible Ruby workflows onto the unified ML50 Ruby adapter (`ml50-ruby`, profile `ruby-subset/1`).

## 1. Compatibility Guarantee

All legacy Ruby tools and Lean-Ruby frontends remain supported without breaking CLI flags or output formats:

| Legacy CLI | Primary Responsibility | Status |
|---|---|---|
| `lake exe lean_ruby` (`Main.lean`) | Lean -> Ruby transpilation (`emit-runtime`, `transpile`, `report`) and Ruby -> Lean import (`import-ruby`, `import-ruby-effects`, `import-ruby-dynamic`, `compile-ruby`) | Supported (unchanged) |
| `tools/rspec_to_quint.rb` | Prism-based RSpec expectation extraction (`rails-rspec-extraction/v1`) and Quint scenario projection | Supported (unchanged) |
| `tools/policy_expression_backends.rb` (and `tools/*policy*`) | Canonical Rails policy expression evaluation, finite-row backend validation (Ruby/JSON/SMT/Quint), and SMT equivalence | Supported (unchanged) |
| `tools/ml50_ruby.rb` (`ruby40-leave/1`) | Ruby 4 + Prism + RBS leave/fee profile with RubyCore dynamic bridge compatibility | Supported (see `ml50/ruby.md`) |

## 2. Unified ML50 Ruby Adapter (`ml50-ruby`)

The ML50 Adapter SDK provides a single sandboxed CLI across Ruby, Python, Go, and TypeScript (`tools/ml50_adapter_sdk.rb`) backed by the self-contained Ruby adapter `adapters/ml50/ruby/adapter.rb`:

```sh
# Inspect detected toolchains and adapter capabilities (preflight only)
ruby tools/ml50_adapter_sdk.rb capabilities

# Run the Ruby adapter (stages: parse | diagnostics | all)
ruby tools/ml50_adapter_sdk.rb run \
  --language ruby \
  --source test/fixtures/ml50/positive/arith.rb \
  --stage all \
  --timeout-ms 20000 \
  --out result.json

# Validate an adapter response envelope against the fail-closed schema
ruby tools/ml50_adapter_sdk.rb validate --response result.json

# Execute the cross-language self-test suite
ruby tools/ml50_adapter_sdk.rb selftest --out-dir .ml50-evidence --timeout-ms 120000
```

### Contract Highlights
- **Versioned schemas**: `ml50.adapter-request/1`, `ml50.ir/1`, `ml50.lir/1`, `protocol_version: 1`.
- **Mandatory node metadata**: every IR node carries `span` (with `source_sha256`), `type`, `symbol`, and SHA-256 `content_hash`.
- **Fail-closed validation**: unknown node kinds (`E_UNKNOWN_NODE`, exit `2`) and unsupported schema/protocol/LIR versions (`E_UNSUPPORTED_*`, exit `3`) are rejected deterministically.
- **Process isolation & timeout distinction**: adapters run with scrubbed environment variables and direct `argv` execution (no shell). Timeouts return `outcome: "timeout"` and exit `124` (`timed_out: true, success: false, failure: false`).

## 3. Migration Matrix

| Workload | Legacy Entrypoint | Recommended Path | Notes |
|---|---|---|---|
| Pure local arithmetic, boolean/comparison expressions, cross-language IR/LIR checks | Ad-hoc Ruby scripts / `ML50::Adapters` | **Migrate** to `tools/ml50_adapter_sdk.rb run --language ruby` | Gains versioned IR/LIR envelopes, content hashes, deterministic diagnostics, and cross-language parity with Python/Go/TS. |
| Pure Ruby class/method + RBS import to Lean | `lean_ruby import-ruby` / `compile-ruby` | **Keep** on `lean_ruby` | `ruby-subset/1` intentionally excludes classes, methods, blocks, exceptions, and I/O. |
| Effectful or dynamic RubyCore import | `lean_ruby import-ruby-effects` / `import-ruby-dynamic` | **Keep** on `lean_ruby` | Uses Level 2 effect lowering and Level 3 vendored RubyCore. |
| Rails RSpec -> Quint scenario extraction | `tools/rspec_to_quint.rb` | **Keep** on `tools/rspec_to_quint.rb` | Emits `rails-rspec-extraction/v1` consumed by Lean IR checks and Quint workflows. |
| Rails policy expression synthesis & SMT/Quint validation | `tools/policy_expression_backends.rb` | **Keep** on `tools/policy_expression_backends.rb` | Covers scalar/set policy DSL with Z3 and Quint backend checks. |

## 4. Step-by-Step Migration for Eligible Ruby Files

1. **Check subset compatibility**: ensure the source file uses only local variable bindings, integer/string/boolean literals, and arithmetic/comparison operators (`ruby-subset/1`).
2. **Run diagnostics first**:
   ```sh
   ruby tools/ml50_adapter_sdk.rb run --language ruby --source path/to/rule.rb --stage diagnostics
   ```
   Unsupported constructs fail closed with `E_UNSUPPORTED_SYNTAX` (exit `4`); type errors fail closed with `E_TYPE_MISMATCH` (exit `2`).
3. **Verify round-trip emission and LIR execution**:
   Run with `--stage all --out rule.json` and validate `rule.json` with `validate`.
4. **Keep legacy regression checks in CI**: run `test/policy_expression_test.rb`, `test/rubycore_feature_inventory_test.rb`, `test/ml50_policy_test.rb`, and `test/ml50_sdk_test.rb` alongside new adapter tests.

## 5. Regression Evidence

- Dedicated legacy Ruby regression audit: `audit/ml50-ruby-94.json`
- Ruby 4 leave/fee & RubyCore compatibility audit: `audit/ml50-ruby-125.json`
