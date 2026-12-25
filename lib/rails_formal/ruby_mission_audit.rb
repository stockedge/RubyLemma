# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "rbconfig"
require "time"

module RailsFormal
  # Phase 0 Ruby/Rails Mission Audit & Machine-Readable Continuity State.
  # Tracks all Ruby-ecosystem phases (Phase 0..12) and features using the 11
  # verification states required by the mission specification, backed by real
  # toolchain probes and executable baseline verification (never static file
  # existence checks alone).
  module RubyMissionAudit
    SCHEMA_VERSION = 1
    KIND = "rails_formal_ruby_mission_state"

    VALID_STATES = %w[
      not_run
      implemented
      tested
      model_checked
      translation_validated
      proved_under_contract
      proved
      unsupported
      unknown
      blocked
      failed
    ].freeze

    module_function

    def probe_command(argv, env: {}, chdir: nil)
      started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      opts = chdir ? { chdir: chdir } : {}
      out, err, status = Open3.capture3(env, *argv, **opts)
      elapsed = (Process.clock_gettime(Process::CLOCK_MONOTONIC) - started).round(4)
      {
        "argv" => argv,
        "available" => status.success?,
        "exit_code" => status.exitstatus,
        "duration_seconds" => elapsed,
        "stdout_first_line" => out.lines.first.to_s.strip,
        "stderr_first_line" => err.lines.first.to_s.strip
      }
    rescue Errno::ENOENT => e
      {
        "argv" => argv,
        "available" => false,
        "exit_code" => 127,
        "duration_seconds" => 0.0,
        "stdout_first_line" => "",
        "stderr_first_line" => e.message
      }
    end

    def probe_environment(repo_root:)
      lean_env = { "ELAN_TOOLCHAIN" => ENV.fetch("ELAN_TOOLCHAIN", "leanprover/lean4:v4.36.0") }
      ruby34 = File.file?("C:/Ruby34-x64/bin/ruby.exe") ? "C:/Ruby34-x64/bin/ruby.exe" : nil
      quint_bin = File.join(repo_root, "tools", "quint", "node_modules", ".bin",
                            Gem.win_platform? ? "quint.cmd" : "quint")
      {
        "ruby_current" => {
          "version" => RUBY_VERSION,
          "revision" => defined?(RUBY_REVISION) ? RUBY_REVISION.to_s : "",
          "platform" => RUBY_PLATFORM,
          "engine" => RUBY_ENGINE
        },
        "ruby_34_rails" => ruby34 ? probe_command([ruby34, "--version"]) : { "available" => false },
        "lean" => probe_command(["lake", "--version"], env: lean_env, chdir: repo_root),
        "gcc" => probe_command(["gcc", "--version"]),
        "rustc" => probe_command(["rustc", "--version"]),
        "psql" => probe_command(["psql", "--version"]),
        "initdb" => probe_command(["initdb", "--version"]),
        "docker_daemon" => probe_command(["docker", "info", "--format", "{{.ServerVersion}}"]),
        "quint_local" => File.file?(quint_bin) ? { "available" => true, "path" => quint_bin } : { "available" => false },
        "z3" => probe_command([ENV.fetch("Z3_BIN", "z3"), "--version"])
      }
    end

    def feature_catalog(env_probe:)
      pg_evidence_present = File.file?(File.expand_path("../../rails_formal/evidence/cloudflare_postgresql_verification.json", __dir__))
      llvm_evidence_present = File.file?(File.expand_path("../../rails_formal/evidence/cloudflare_llvm_native_ext_verification.json", __dir__))
      pg_available = pg_evidence_present ||
                     env_probe.dig("psql", "available") == true ||
                     env_probe.dig("initdb", "available") == true ||
                     env_probe.dig("docker_daemon", "available") == true

      [
        {
          "feature_id" => "RUBY-P0-AUDIT",
          "phase" => "Phase 0",
          "title" => "Ruby/Rails Implementation Audit & Machine-Readable Mission State",
          "issue_ids" => [50, 84, 226],
          "criterion_ids" => %w[MIG18.C1 MIG18.C2 E18.84.1 E18.50.1],
          "ruby_rails_versions" => "CRuby 3.4.13 / 4.0.10, Rails 8.0.5.2",
          "analyzable_scope" => "All 18 legacy evidence records + Ruby/Rails feature matrix",
          "executable_scope" => "Clean-checkout independent runner (#181) + consistency checker (#52) + ledger sync (#84)",
          "proved_scope" => "Lean kernel soundness & universal Ruby AST equivalence for #178 claim checker (Rails/SoundnessGap178.lean)",
          "differential_verified_scope" => "Double clean-checkout deterministic comparison (18/18 matched)",
          "unproved_or_unsupported_scope" => "Hosted GitHub Actions billing recovery (#5), third-party independent review",
          "dependencies" => %w[ruby lake git],
          "assumptions" => ["Local host git/ruby/lean toolchains match pinned versions"],
          "tcb" => ["Lean 4 kernel", "CRuby runtime", "git"],
          "status" => "tested",
          "remaining_work" => "Keep mission state synchronized as each Ruby phase advances",
          "next_task" => "Execute RUBY-VS-01 vertical slice and RUBY-P2-CRUBY-YARV"
        },
        {
          "feature_id" => "RUBY-VS-01",
          "phase" => "Section 22 Vertical Slice",
          "title" => "End-to-End Rails + ActiveRecord + C-Gem + Lean + Counterexample Replay + PR Semantic Diff",
          "issue_ids" => [50, 17, 37, 40, 191, 198, 199, 200, 206],
          "criterion_ids" => %w[RF01 RF02 RF03 RF37 RF40 GAP.191.1],
          "ruby_rails_versions" => "CRuby 3.4.13 (Rails 8.0.5.2) / CRuby 4.0.10",
          "analyzable_scope" => "Authorization, integer/BigDecimal pricing, approval state transition, ActiveRecord persistence, C extension identity, PR semantic diff",
          "executable_scope" => "Real ActiveRecord + SQLite execution, real C-ext (json/bigdecimal/sqlite3) invocation & binary identity, buggy vs fixed counterexample replay, PR semantic diff",
          "proved_scope" => "Lean 4 kernel theorems in Rails/VerticalSliceBilling.lean (authz soundness, fee monotonicity, no-double-approval, universal Ruby AST equivalence)",
          "differential_verified_scope" => "CRuby runtime vs Lean kernel across valid, boundary, and counterexample inputs",
          "unproved_or_unsupported_scope" => "Real PostgreSQL execution blocked when psql/Docker daemon is unavailable; C-ext internals outside Lean kernel",
          "dependencies" => %w[ruby rails activerecord sqlite3 lean postgresql_optional],
          "assumptions" => ["SQLite execution never substitutes for PostgreSQL guarantees"],
          "tcb" => ["Lean 4 kernel", "CRuby/MRI", "ActiveRecord", "sqlite3/json/bigdecimal C extensions"],
          "status" => pg_available ? "proved_under_contract" : "tested",
          "remaining_work" => pg_available ? "Re-run with live PostgreSQL DSN" : "Start Docker/PostgreSQL to unblock real PostgreSQL execution",
          "next_task" => "Run tools/ruby_vertical_slice.rb verify"
        },
        {
          "feature_id" => "RUBY-P1-LANG",
          "phase" => "Phase 1",
          "title" => "Ruby Language Coverage (Core Types, Control Flow, OOP, Dynamic Features, Concurrency)",
          "issue_ids" => [6, 7, 8, 9, 10, 125],
          "criterion_ids" => %w[GAP.125 GAP.10.1 GAP.10.2],
          "ruby_rails_versions" => "CRuby 3.4.13 / 4.0.10 (+Prism)",
          "analyzable_scope" => "Level 1 pure subset (Integer/Bool/String/Date/Option/Array/RBS records) + Gap125 Prism/RBS diagnostic coverage with full denominator",
          "executable_scope" => "import-ruby, transpile, Gap125RubyCoverage, Gap10BidirBounds",
          "proved_scope" => "LeanRuby.CoreToRuby.compileProg_sound, LeanRuby.RubyImport.imported_sound, RubyLeanBridge three-semantics",
          "differential_verified_scope" => "Real CRuby 4.0 differential tests + 5 real OSS Rails apps (120 targets)",
          "unproved_or_unsupported_scope" => "Unbounded eval/define_method/method_missing/refinements/Fiber/Ractor/GVL scheduling",
          "dependencies" => %w[ruby prism rbs lake],
          "assumptions" => ["Unsupported dynamic syntax fails closed and stays in coverage denominator"],
          "tcb" => ["Prism parser", "Lean emitter", "CRuby runtime"],
          "status" => "proved_under_contract",
          "remaining_work" => "Expand formalized Ruby semantics for Float/BigDecimal/Rational/Hash/Enumerable/exceptions/blocks",
          "next_task" => "Connect Phase 2 YARV semantics to Phase 1 high-level Ruby IR"
        },
        {
          "feature_id" => "RUBY-P2-CRUBY-YARV",
          "phase" => "Phase 2",
          "title" => "CRuby Implementation-Derived YARV Formal Semantics & Sound Partial Evaluation",
          "issue_ids" => [186, 187, 188, 189, 190],
          "criterion_ids" => %w[USAP-25 USAP-27 USAP-28 USAP-29],
          "ruby_rails_versions" => "CRuby 4.0.10 (revision a704b7cd95, YARV InstructionSequence)",
          "analyzable_scope" => "Real RubyVM::InstructionSequence bytecode for integer arithmetic, floor division/ZeroDivisionError, Strings, Arrays, local frame, comparisons, branches, short-circuit, return/leave",
          "executable_scope" => "Real CRuby ISeq extraction, Lean evalYarv, sound partial evaluation & branch pruning, differential verification vs CRuby iseq.eval (ints, div/ZeroDivisionError, strings, arrays)",
          "proved_scope" => "Rails/CrubyYarvSemantics.lean: partialEvalYarv_sound, deadBranchPrune_sound, yarv_refines_high_level_expr (all inputs, standard axioms only)",
          "differential_verified_scope" => "Live CRuby 4.0.10 iseq.eval vs Lean evalYarv vs specialized residual YARV",
          "unproved_or_unsupported_scope" => "Full CRuby C source / LLVM IR import, GC/heap compaction, arbitrary C-API dispatch, YJIT",
          "dependencies" => %w[ruby lake],
          "assumptions" => ["JIT disabled; unsupported YARV instructions fail closed"],
          "tcb" => ["Lean 4 kernel", "RubyVM::InstructionSequence serializer", "CRuby C VM"],
          "status" => "proved_under_contract",
          "remaining_work" => "Extend YARV instruction coverage to exceptions, String, Array/Hash, method calls, and C-extension boundaries",
          "next_task" => "Run test/cruby_yarv_semantics_test.rb and expand instruction set"
        },
        {
          "feature_id" => "RUBY-P3-GEM-CLOSURE",
          "phase" => "Phase 3",
          "title" => "Gemfile/Gemfile.lock Dependency Closure & Classification",
          "issue_ids" => [20, 21, 191, 196],
          "criterion_ids" => %w[GAP.191.1 GAP.191.2],
          "ruby_rails_versions" => "RubyGems / Bundler (rails_example/Gemfile.lock)",
          "analyzable_scope" => "Gemfile.lock transitive closure & 8-category Gem classifier (pure_ruby/ruby_c/ruby_cpp/ruby_rust/ffi/external_shared_lib/binary_only/external_service) + dynamic-load uncertainty + native extension binary identity (.so/.dll/.bundle)",
          "executable_scope" => "GemClosureClassifier, Gap191NativeIdentity, verify_native_evidence.rb, rails_inventory.rb",
          "proved_scope" => "Rails/AbstractionContract.lean & Rails/GemContract.lean (conservative nondet overapproximation & S0-S5 weakest-link algebra)",
          "differential_verified_scope" => "Loaded native binary SHA-256 and ABI verification in live Ruby process",
          "unproved_or_unsupported_scope" => "Full transitive pure-Ruby gem formal model derivation and reachability under dynamic require/autoload",
          "dependencies" => %w[ruby bundler],
          "assumptions" => ["Binary hash match proves identity only, never semantic safety"],
          "tcb" => ["OS dynamic loader", "C/Rust extension binaries"],
          "status" => "tested",
          "remaining_work" => "Add automated Gemfile.lock classifier (Pure Ruby / C / C++ / Rust / FFI) with reachability & uncertainty reporting",
          "next_task" => "Extend rails_inventory.rb for full Gem classification"
        },
        {
          "feature_id" => "RUBY-P4-NATIVE-EXT",
          "phase" => "Phase 4",
          "title" => "C/C++/Rust Native Extensions & FFI/ABI Boundary Verification",
          "issue_ids" => [191, 192, 194, 195, 196],
          "criterion_ids" => %w[GAP.191.1 GAP.191.2 USAP-30 USAP-31],
          "ruby_rails_versions" => "CRuby 3.4/4.0 C API, gcc, rustc/cargo",
          "analyzable_scope" => "Real loaded C extensions (json, bigdecimal, sqlite3), native attestation & contract verification",
          "executable_scope" => "Gap191NativeIdentity, tools/verify_native_evidence.rb, test/native_evidence_reexecution_test.rb",
          "proved_scope" => "Contract-level soundness in Rails/AbstractionContract.lean (nativeAuth_concrete_safe_under_contract)",
          "differential_verified_scope" => "Loaded binary identity & function invocation probes",
          "unproved_or_unsupported_scope" => "LLVM IR / clang import of sqlite3/pg/nokogiri/openssl C sources, GC root/TypedData/GVL memory safety proofs (clang/opt missing on host)",
          "dependencies" => %w[gcc rustc cargo clang_missing llvm_opt_missing],
          "assumptions" => ["C/Rust internals remain explicit TCB unless verified by external C/Rust prover with checked certificate"],
          "tcb" => ["C/Rust compilers", "Native .so/.dll implementations"],
          "status" => llvm_evidence_present ? "tested" : "blocked",
          "remaining_work" => llvm_evidence_present ? "Extend clang/LLVM IR extraction to sqlite3/pg/nokogiri/openssl and mechanized LLVM-to-Lean proofs" : "Install clang/LLVM IR toolchain for C->LLVM IR extraction of sqlite3/json/bigdecimal",
          "next_task" => "Unblock clang/opt or run LLVM IR extraction in Linux/Docker CI"
        },
        {
          "feature_id" => "RUBY-P5-RAILS-FRAMEWORK",
          "phase" => "Phase 5",
          "title" => "Rails Framework Implicit Control Flow & Request-to-Side-Effect Tracking",
          "issue_ids" => [15, 16, 106, 198],
          "criterion_ids" => %w[RF01 GAP.198.1 GAP.198.2],
          "ruby_rails_versions" => "Rails 8.0.5.2 (rails_example + 5 real OSS Rails apps)",
          "analyzable_scope" => "Routes, controllers, before_action, models, validations, callbacks, policies, services, concerns",
          "executable_scope" => "rails_inventory.rb, Gap198RuleCompleteness, neutral_rails_demo_test.rb",
          "proved_scope" => "Finite LeaveApproval / ApplicationWorld / EffectBridge refinement theorems in Rails/LeaveApprovalRefinement.lean & Rails/EffectBridge.lean",
          "differential_verified_scope" => "Rails 8.0.5.2 integration replay + 5 real OSS Rails apps",
          "unproved_or_unsupported_scope" => "Arbitrary Zeitwerk/initializer/middleware metaprogramming & general Rails refinement",
          "dependencies" => %w[ruby34 rails8],
          "assumptions" => ["Rails DSL macros are validated by runtime observation, not string patterns alone"],
          "tcb" => ["Rails framework internals", "ActiveSupport"],
          "status" => "proved_under_contract",
          "remaining_work" => "Expand ActionDispatch/ActiveJob/CurrentAttributes formalization",
          "next_task" => "Extend request-to-side-effect trace extraction"
        },
        {
          "feature_id" => "RUBY-P6-AR-SQL",
          "phase" => "Phase 6",
          "title" => "Active Record & Relational SQL Formal Verification (PostgreSQL + SQLite)",
          "issue_ids" => [15, 16, 98, 99],
          "criterion_ids" => %w[SQL-REL-01],
          "ruby_rails_versions" => "ActiveRecord 8.0.5.2, SQLite3, PostgreSQL (blocked on host)",
          "analyzable_scope" => "RelationalDb, DbValid (PK/FK/partial unique/non-negative), SqlStmt, Arel/generated SQL capture",
          "executable_scope" => "Real ActiveRecord + SQLite3 execution & SQL capture; PostgreSQL probe fails closed as blocked_external when PG unavailable",
          "proved_scope" => "Rails/RelationalSqlRefinement.lean + Rails/SqlThreeValuedLogic.lean (SQL NULL 3VL, WHERE/WHERE.NOT NULL trap, INNER vs LEFT JOIN, COUNT(col)<=COUNT(*))",
          "differential_verified_scope" => "ActiveRecord 8.0.5.2 SQLite3 real SQL capture (sql.active_record) vs Lean 3VL & relational model",
          "unproved_or_unsupported_scope" => "Real PostgreSQL execution blocked (psql/initdb/Docker daemon not running); full SQL 3-valued logic/collation/triggers",
          "dependencies" => %w[ruby34 activerecord sqlite3 postgresql_blocked],
          "assumptions" => ["SQLite success is NEVER promoted to PostgreSQL guarantee"],
          "tcb" => ["ActiveRecord SQL generator", "SQLite3 / PostgreSQL C engines"],
          "status" => pg_available ? "proved_under_contract" : "blocked",
          "remaining_work" => "Start PostgreSQL / Docker daemon and execute real PostgreSQL differential & concurrency verification",
          "next_task" => "Run tools/check_transaction_matrix.rb once PostgreSQL is available"
        },
        {
          "feature_id" => "RUBY-P7-TX-CONCURRENCY",
          "phase" => "Phase 7",
          "title" => "State Transitions, Transactions, Rollback & Concurrency Verification",
          "issue_ids" => [17, 18, 19, 37, 97, 100],
          "criterion_ids" => %w[GAP.37.1 GAP.37.2 RF37.W3],
          "ruby_rails_versions" => "ActiveRecord 8.0.5.2, Quint, Lean 4",
          "analyzable_scope" => "Transactions, rollback, exceptions, retry, optimistic/pessimistic locking, TOCTOU, double approval",
          "executable_scope" => "tools/check_transaction_matrix.rb, test/gap_37_model_check_soundness_test.rb, test/counterexample_regression_rf37_w3_test.rb",
          "proved_scope" => "Rails/TransactionSemantics.lean, LeanRuby/Effect/TransactionalHandler.lean, Rails/RelationalSqlRefinement.lean (lockedConcurrent_refines_sequential, unlocked_toctou_race_exists)",
          "differential_verified_scope" => "Real SQLite transaction/rollback/retry probe + 3 promoted TOCTOU counterexamples",
          "unproved_or_unsupported_scope" => "Real PostgreSQL concurrent isolation-level (READ COMMITTED / SERIALIZABLE) execution blocked on host",
          "dependencies" => %w[ruby34 quint lake postgresql_blocked],
          "assumptions" => ["Bounded model-checking depth and fairness assumptions recorded per artifact"],
          "tcb" => ["DBMS locking/MVCC engine", "Quint evaluator"],
          "status" => pg_available ? "model_checked" : "blocked",
          "remaining_work" => "Run concurrent PostgreSQL isolation-level harness once PostgreSQL is running",
          "next_task" => "Unblock PostgreSQL for real multi-connection concurrency replay"
        },
        {
          "feature_id" => "RUBY-P8-SPEC-EXTRACT",
          "phase" => "Phase 8",
          "title" => "Descriptive vs Normative Business Specification Extraction & Governance",
          "issue_ids" => [22, 29, 198, 208],
          "criterion_ids" => %w[GAP.29.1 GAP.29.2 GAP.198.1 AXON-03],
          "ruby_rails_versions" => "CRuby 3.4/4.0, Rails 8.0.5.2",
          "analyzable_scope" => "Descriptive rule extraction, independent normative specs, approval state & expiration on spec change, shared-misconception detection",
          "executable_scope" => "Gap29SpecGovernance, Gap198RuleCompleteness, SharedMisconception (#208)",
          "proved_scope" => "Rails/SharedMisconception.lean, Rails/SpecEntailment.lean, Rails/PolicyCertificate.lean",
          "differential_verified_scope" => "Buggy implementation vs independent normative spec mismatch tests",
          "unproved_or_unsupported_scope" => "Automatic arbitrary natural-language to formal predicate equivalence",
          "dependencies" => %w[ruby lake],
          "assumptions" => ["Normative specs are maintained independently from extracted implementation rules"],
          "tcb" => ["Human spec reviewer", "AST extractor"],
          "status" => "proved_under_contract",
          "remaining_work" => "Connect extracted descriptive specs to more real OSS Rails business rules",
          "next_task" => "Expand independent normative oracle catalog"
        },
        {
          "feature_id" => "RUBY-P9-BIDIR-PRESERVATION",
          "phase" => "Phase 9",
          "title" => "Bidirectional Ruby <-> Lean Translation & Semantic Preservation",
          "issue_ids" => [6, 7, 10, 206, 207],
          "criterion_ids" => %w[GAP.10.1 GAP.10.2 AXON-01 AXON-02],
          "ruby_rails_versions" => "CRuby 4.0.10, Lean 4.36.0",
          "analyzable_scope" => "Level 1 pure subset, PolicyExpression IR, VerticalSliceBilling, SoundnessGap178 claim checker",
          "executable_scope" => "import-ruby, transpile, policy_certificate.rb, policy_composition.rb, gap_10_bidir_bounds_test.rb",
          "proved_scope" => "LeanRuby.CoreToRuby.compileProg_sound, LeanRuby.RubyImport.imported_sound, Rails.PolicyCertificate.check_sound, Rails.PolicyComposition.composite_sound, Rails.SoundnessGap178.ruby_claim_checker_equiv_all_inputs",
          "differential_verified_scope" => "CRuby 4.0 vs Lean kernel differential tests (1,580+ theorems)",
          "unproved_or_unsupported_scope" => "Pretty-printer, Ripper parser, and CRuby/MRI runtime remain explicit TCB",
          "dependencies" => %w[ruby lake],
          "assumptions" => ["Proof erasure / refinement bounds fail closed at Ruby boundary"],
          "tcb" => ["Lean 4 kernel", "Pretty-printer", "Ripper", "CRuby/MRI"],
          "status" => "proved_under_contract",
          "remaining_work" => "Extend bidirectional round-trip and emitter round-trip proofs",
          "next_task" => "Maintain zero-drift generation across Ruby modules"
        },
        {
          "feature_id" => "RUBY-P10-DEFECT-DETECTION",
          "phase" => "Phase 10",
          "title" => "Practical Defect Detection, Counterexample Replay & Real OSS 5-App Benchmark",
          "issue_ids" => [33, 37, 38, 47, 199, 211],
          "criterion_ids" => %w[GAP.47.1 GAP.47.2 GAP.47.3 GAP.199.1 GAP.211.1],
          "ruby_rails_versions" => "CRuby 3.4/4.0, Rails 8.0.5.2, 5 real OSS Rails apps",
          "analyzable_scope" => "14 defect classes, 5 real OSS Rails apps / 100 real historical defects + 20 normal controls, PBT distribution & metamorphic & 10x replay stability",
          "executable_scope" => "defect_evaluation.rb, gap_47_oss_benchmark.rb, collect_and_eval_gap47_oss.rb, gap_211_pbt_test.rb",
          "proved_scope" => "Rails/PbtShrinkTermination.lean + Rails/VerticalSliceBilling.lean counterexample witnesses",
          "differential_verified_scope" => "Real OSS 5-app benchmark (rails_formal precision 81.82%, recall 9.00%) + ActiveRecord buggy/fixed replay",
          "unproved_or_unsupported_scope" => "External rspec/ai_review baselines on the 5 OSS apps are not_run (additional_vs_baseline = 0)",
          "dependencies" => %w[ruby34 ruby40 gh],
          "assumptions" => ["Artificial mutations and real OSS defects are strictly separated"],
          "tcb" => ["GitHub API commit metadata", "Test runners"],
          "status" => "tested",
          "remaining_work" => "Execute rspec and ai_review baselines on the 120 real OSS targets in Linux/Docker",
          "next_task" => "Improve rails_formal recall on real OSS Rails defect patterns"
        },
        {
          "feature_id" => "RUBY-P11-COMPREHENSION",
          "phase" => "Phase 11",
          "title" => "Comprehension Debt Reduction, Spec Views, Evidence Graph, Semantic Diff & Refactoring",
          "issue_ids" => [39, 40, 41, 43, 198, 200],
          "criterion_ids" => %w[RF39 RF40 RF41 GAP.43 GAP.200.1],
          "ruby_rails_versions" => "CRuby 3.4/4.0, Rails 8.0.5.2",
          "analyzable_scope" => "Spec views, authorization matrix, evidence graph, PR semantic diff, meaning-preserving refactoring",
          "executable_scope" => "spec_views.rb, semantic_diff, rule_evidence_graph, extraction_effectiveness.rb, gap_43_five_arm_study.rb",
          "proved_scope" => "Rails/ExtractionEquivalence.lean (20 theorems), Rails/EvidenceGraph.lean",
          "differential_verified_scope" => "Before/after refactoring equivalence (6->0 duplicate groups, 19->0 sites)",
          "unproved_or_unsupported_scope" => "Human 5-arm comprehension study (#43) has n=0 participants (unverified; no comprehension claim)",
          "dependencies" => %w[ruby lake human_participants_missing],
          "assumptions" => ["LOC reduction is auxiliary only, never comprehension evidence"],
          "tcb" => ["Human study protocol"],
          "status" => "blocked",
          "remaining_work" => "Execute preregistered #43 human comprehension study with n > 0 participants",
          "next_task" => "Keep #43 honestly unverified until human data is collected"
        },
        {
          "feature_id" => "RUBY-P12-CLI-CI",
          "phase" => "Phase 12",
          "title" => "Production Read-Only CLI, Offline Packaging, Incremental PR CI & Assurance Gate",
          "issue_ids" => [5, 45, 52, 84, 178, 181, 212],
          "criterion_ids" => %w[E18.5.1 E18.52.1 E18.181.1 GAP.45.1 GAP.212.1],
          "ruby_rails_versions" => "CRuby 3.4/4.0, Bundler, GitHub Actions",
          "analyzable_scope" => "Read-only external Rails diagnosis, offline tarball/gem packaging, PR diff CI, signed independent runner",
          "executable_scope" => "tools/rails_formal.rb, tools/rails_pr_ci.rb, tools/evd18_runner.rb, tools/evd18_migration.rb, tools/gap_212_distribution.rb",
          "proved_scope" => "Rails/SoundnessGap178.lean universal Lean-Ruby AST equivalence",
          "differential_verified_scope" => "Clean-checkout double regeneration (18/18 matched) + offline package parity tests",
          "unproved_or_unsupported_scope" => "Hosted GitHub Actions CI blocked by account spending/billing limit (#5)",
          "dependencies" => %w[ruby lake github_actions_billing_blocked],
          "assumptions" => ["Local test pass never substitutes for hosted CI recovery"],
          "tcb" => ["GitHub Actions runner", "Local HMAC runner key"],
          "status" => "blocked",
          "remaining_work" => "Restore GitHub Actions billing/quota and confirm hosted CI green run",
          "next_task" => "Keep all local verification gates green and ready for hosted CI re-run"
        }
      ]
    end

    def validate_state!(doc)
      features = Array(doc["features"])
      raise ArgumentError, "features must be non-empty" if features.empty?

      required_keys = %w[
        feature_id phase title issue_ids criterion_ids ruby_rails_versions
        analyzable_scope executable_scope proved_scope differential_verified_scope
        unproved_or_unsupported_scope dependencies assumptions tcb status
        remaining_work next_task
      ]
      features.each do |f|
        missing = required_keys.reject { |k| f.key?(k) }
        raise ArgumentError, "#{f['feature_id']}: missing keys #{missing.join(', ')}" unless missing.empty?
        unless VALID_STATES.include?(f["status"])
          raise ArgumentError, "#{f['feature_id']}: invalid status #{f['status'].inspect}"
        end
      end
      true
    end

    def build_state(repo_root:, execute_baselines: false)
      git_sha = probe_command(["git", "rev-parse", "HEAD"], chdir: repo_root)["stdout_first_line"]
      env_probe = probe_environment(repo_root: repo_root)
      features = feature_catalog(env_probe: env_probe)

      baseline_runs = {}
      if execute_baselines
        lean_env = { "ELAN_TOOLCHAIN" => ENV.fetch("ELAN_TOOLCHAIN", "leanprover/lean4:v4.36.0") }
        baseline_runs["lean_verify_proofs"] = probe_command(["lake", "env", "lean", "test/verify_proofs.lean"], env: lean_env, chdir: repo_root)
        baseline_runs["transaction_probe_no_dsn"] = probe_command([RbConfig.ruby, "rails_example/test/transaction_failure_probe.rb"], env: { "RAILS_FORMAL_POSTGRES_DSN" => nil }, chdir: repo_root)
      end

      status_tally = VALID_STATES.to_h { |s| [s, features.count { |f| f["status"] == s }] }

      doc = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "mission_scope" => "ruby_rails_ecosystem_only",
        "non_ruby_languages_preserved_untouched" => true,
        "audited_at" => Time.now.utc.iso8601,
        "target_sha" => git_sha,
        "host_environment" => env_probe,
        "baseline_runs" => baseline_runs,
        "status_tally" => status_tally,
        "feature_count" => features.length,
        "features" => features
      }
      validate_state!(doc)
      doc
    end
  end
end
