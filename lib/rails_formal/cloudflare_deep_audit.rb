# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "tmpdir"
require_relative "cap_tail_num_print"
require_relative "cruby_insns_def_parser"
require_relative "cloudflare_d1_sync"
require_relative "cloudflare_ai_eval"

module RailsFormal
  # W203: Unified Cloudflare & Deep Refinement Verification Auditor (W199-W203).
  # Audits:
  #   1. Zero `partial` in `LeanRuby/Emit/Expr.lean`, zero `partial def printExprTail` in
  #      `LeanRuby/Emit/Tail.lean`, and zero forbidden proof tokens across all 4 new Lean modules
  #   2. Batched `lake env lean` `#print axioms` audit across all 25 core theorems
  #      (7 W199 + 6 W200 + 6 W201 + 6 W202), standard axioms only
  #   3. Live runtime probes across all 4 areas:
  #      - W199: Prism + CRuby 3.4.13 live probes over totalized `printExprTail` & remaining numeric RPrims
  #      - W200: Direct `DEFINE_INSN` (`insns.def`) parser cross-checked with live CRuby 3.4.13 VM
  #      - W201: Real `wrangler.cmd d1 execute --local` edge SQLite semantics (plus optional remote mode)
  #      - W202: Cloudflare Workers AI spec-only zero-hallucination gate (offline deterministic by default;
  #              live Cloudflare GPU execution verified separately via RUN_CLOUDFLARE_LIVE_EVAL=1)
  #   4. Zero PII/account-ID/token/worker-URL leakage (`account_id_redacted: true`) and strict honest
  #      boundaries (`human_understanding_evaluation: "not_run"`, `live_postgresql_server_execution:
  #      "blocked_not_installed"`, `normative_approved: false`, undecidable boundaries `"unknown"`).
  module CloudflareDeepAudit
    module_function

    ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    FORBIDDEN_LEAN_PATTERN = /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze
    FORBIDDEN_TAIL_PATTERN = /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b/.freeze
    PARTIAL_PRINTEXPRTAIL_PATTERN = /\bpartial\s+def\s+printExprTail\b/.freeze

    PII_PATTERNS = {
      "email" => /[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/,
      "uuid" => /[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}/,
      "account_id_32hex" => /(?<![0-9a-fA-F])[0-9a-fA-F]{32}(?![0-9a-fA-F])/,
      "workers_dev" => /workers\.dev/i,
      "bearer_token" => /Bearer\s+[A-Za-z0-9._-]+/i
    }.freeze

    AREA_MODULES = [
      {
        "area_id" => "W199",
        "title" => "Total LeanRuby.Emit.printExprTail & Remaining Numeric RPrim Proofs",
        "lean_module" => "LeanRuby.Emit.TailAndNumPrintProofs",
        "lean_file" => "LeanRuby/Emit/TailAndNumPrintProofs.lean",
        "theorems" => %w[
          LeanRuby.Emit.TailAndNumPrint.printExpr_nat_div_mod_pow_exact
          LeanRuby.Emit.TailAndNumPrint.printExpr_int_ediv_emod_abs_max_exact
          LeanRuby.Emit.TailAndNumPrint.printExprTail_selfLoop_call_emits_next
          LeanRuby.Emit.TailAndNumPrint.printExprTail_trampoline_call_emits_tailcall
          LeanRuby.Emit.TailAndNumPrint.printExprTail_non_tail_emits_return
          LeanRuby.Emit.TailAndNumPrint.printExprTail_localAssign_identity_elim
          LeanRuby.Emit.TailAndNumPrint.printExprTail_caseIn_bool_if_else
        ]
      },
      {
        "area_id" => "W200",
        "title" => "Direct CRuby insns.def DEFINE_INSN Parser & Stack-Delta/Semantics Verification",
        "lean_module" => "Rails.CrubyInsnsDefParser",
        "lean_file" => "Rails/CrubyInsnsDefParser.lean",
        "theorems" => %w[
          CrubyInsnsDefParser.define_insn_stack_delta_exact
          CrubyInsnsDefParser.parsed_opt_plus_matches_cvm_semantics
          CrubyInsnsDefParser.parsed_putobject_and_getlocal_sound
          CrubyInsnsDefParser.parsed_branchunless_and_leave_sound
          CrubyInsnsDefParser.malformed_insns_def_rejected
          CrubyInsnsDefParser.unmodeled_c_macro_in_insns_def_fails_closed
        ]
      },
      {
        "area_id" => "W201",
        "title" => "Cloudflare D1 Edge SQLite Semantics & Real Wrangler Execution",
        "lean_module" => "Rails.CloudflareD1Sync",
        "lean_file" => "Rails/CloudflareD1Sync.lean",
        "theorems" => %w[
          CloudflareD1Sync.d1_batch_atomic_all_or_nothing
          CloudflareD1Sync.d1_before_insert_trigger_blocks_negative_amount
          CloudflareD1Sync.d1_idempotent_inbox_at_most_once
          CloudflareD1Sync.d1_recursive_cte_bounded_termination
          CloudflareD1Sync.d1_non_atomic_unbatched_partial_write_counterexample
          CloudflareD1Sync.d1_edge_network_or_replica_lag_remains_unknown
        ]
      },
      {
        "area_id" => "W202",
        "title" => "Cloudflare Workers AI Spec-Only Zero-Hallucination Gate & Live Eval Harness",
        "lean_module" => "Rails.CloudflareAiEval",
        "lean_file" => "Rails/CloudflareAiEval.lean",
        "theorems" => %w[
          CloudflareAiEval.spec_only_prompt_blocks_source_leakage
          CloudflareAiEval.deterministic_gate_prevents_llm_hallucination
          CloudflareAiEval.llm_hallucination_caught_counterexample
          CloudflareAiEval.in_scope_llm_agreement_matches_spec_oracle
          CloudflareAiEval.human_study_unrun_keeps_human_measured_false
          CloudflareAiEval.live_ai_run_never_auto_approves_normative_spec
        ]
      }
    ].freeze

    HONEST_BOUNDARIES = {
      "full_arbitrary_ruby_tail_equivalence" => "unknown",
      "unbounded_recursion_termination" => "unknown",
      "full_cruby_c_macro_preprocessor" => "unknown",
      "c_compiler_tcb_gcc_clang" => "unknown",
      "unmodeled_vm_c_helper_calls" => "unknown",
      "cloudflare_edge_network_partitions" => "unknown",
      "d1_read_replica_eventual_consistency" => "unknown",
      "live_postgresql_server_execution" => "blocked_not_installed",
      "live_mysql_server_execution" => "blocked_not_installed",
      "live_redis_kafka_server_execution" => "blocked_not_installed",
      "llm_stochastic_generalization" => "unknown",
      "human_understanding_evaluation" => "not_run",
      "whole_program_unconditional_decision" => "unknown"
    }.freeze

    def repo_root
      File.expand_path("../..", __dir__)
    end

    def strip_lean_comments(source)
      out = +""
      i = 0
      len = source.length
      block_depth = 0
      in_str = false
      while i < len
        ch = source[i]
        nxt = source[i + 1]
        if block_depth > 0
          if ch == "/" && nxt == "-"
            block_depth += 1
            i += 2
          elsif ch == "-" && nxt == "/"
            block_depth -= 1
            i += 2
          else
            out << "\n" if ch == "\n"
            i += 1
          end
        elsif in_str
          out << ch
          if ch == "\\" && i + 1 < len
            out << nxt
            i += 2
          elsif ch == "\""
            in_str = false
            i += 1
          else
            i += 1
          end
        else
          if ch == "/" && nxt == "-"
            block_depth = 1
            i += 2
          elsif ch == "-" && nxt == "-"
            while i < len && source[i] != "\n"
              i += 1
            end
          elsif ch == "\""
            in_str = true
            out << ch
            i += 1
          else
            out << ch
            i += 1
          end
        end
      end
      out
    end

    def audit_static_lean_files(root: repo_root, file_overrides: {})
      checked = {}
      forbidden = []

      # 1. LeanRuby/Emit/Expr.lean must remain 100% free of `partial` and forbidden tokens.
      # 2. LeanRuby/Emit/Tail.lean must have 0 `partial def printExprTail` and 0 forbidden proof tokens.
      # 3. All 4 new Lean proof modules must have 0 forbidden tokens (including `partial`).
      strict_files = ["LeanRuby/Emit/Expr.lean"] + AREA_MODULES.map { |m| m.fetch("lean_file") }

      strict_files.uniq.each do |rel|
        abs_path = file_overrides.fetch(rel, File.join(root, rel))
        unless File.file?(abs_path)
          forbidden << "#{rel}:missing_file"
          checked[rel] = { "exists" => false, "forbidden_tokens" => ["missing_file"] }
          next
        end
        raw = File.read(abs_path, encoding: "UTF-8")
        cleaned = strip_lean_comments(raw)
        f_tokens = cleaned.scan(FORBIDDEN_LEAN_PATTERN).flatten.uniq
        f_tokens.each { |tok| forbidden << "#{rel}:#{tok}" }
        checked[rel] = {
          "exists" => true,
          "sha256" => Digest::SHA256.hexdigest(raw),
          "forbidden_tokens" => f_tokens
        }
      end

      tail_rel = "LeanRuby/Emit/Tail.lean"
      tail_abs = file_overrides.fetch(tail_rel, File.join(root, tail_rel))
      if File.file?(tail_abs)
        raw = File.read(tail_abs, encoding: "UTF-8")
        cleaned = strip_lean_comments(raw)
        f_tokens = cleaned.scan(FORBIDDEN_TAIL_PATTERN).flatten.uniq
        partial_tail_hits = cleaned.scan(PARTIAL_PRINTEXPRTAIL_PATTERN).length
        f_tokens << "partial_def_printExprTail" if partial_tail_hits > 0
        f_tokens.each { |tok| forbidden << "#{tail_rel}:#{tok}" }
        checked[tail_rel] = {
          "exists" => true,
          "sha256" => Digest::SHA256.hexdigest(raw),
          "partial_printExprTail_count" => partial_tail_hits,
          "forbidden_tokens" => f_tokens
        }
      else
        forbidden << "#{tail_rel}:missing_file"
        checked[tail_rel] = { "exists" => false, "forbidden_tokens" => ["missing_file"] }
      end

      {
        "status" => forbidden.empty? ? "passed" : "failed",
        "forbidden_tokens" => forbidden,
        "files" => checked
      }
    end

    def parse_axiom_output(stdout)
      parsed = {}
      text = stdout.to_s
      text.scan(/'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]/m) do |name, list|
        axioms = list.split(",").map(&:strip).reject(&:empty?)
        parsed[name] = axioms
      end
      text.scan(/'([^']+)'\s+does not depend on any axioms/m) do |(name)|
        parsed[name] = []
      end
      parsed
    end

    def audit_lean_axioms(output_dir, root: repo_root, file_overrides: {})
      static = audit_static_lean_files(root: root, file_overrides: file_overrides)
      all_theorems = AREA_MODULES.flat_map { |m| m.fetch("theorems") }

      lines = AREA_MODULES.map { |m| "import #{m.fetch('lean_module')}" }
      lines << ""
      all_theorems.each { |thm| lines << "#print axioms #{thm}" }
      audit_lean = File.join(output_dir, "cloudflare_deep_axioms_audit.lean")
      File.binwrite(audit_lean, lines.join("\n") + "\n")

      stdout, stderr, status = Open3.capture3("lake", "env", "lean", audit_lean, chdir: root)
      parsed = parse_axiom_output("#{stdout}\n#{stderr}")

      theorem_results = {}
      nonstandard = []
      missing = []
      all_theorems.each do |thm|
        if parsed.key?(thm)
          axioms = parsed[thm]
          bad = axioms - ALLOWED_AXIOMS
          nonstandard << "#{thm}:#{bad.join(',')}" unless bad.empty?
          theorem_results[thm] = { "axioms" => axioms, "standard_only" => bad.empty? }
        else
          missing << thm
          theorem_results[thm] = { "axioms" => nil, "standard_only" => false }
        end
      end

      proved = status.exitstatus == 0 &&
               static["status"] == "passed" &&
               missing.empty? &&
               nonstandard.empty? &&
               theorem_results.size == all_theorems.size

      {
        "status" => proved ? "proved" : "rejected",
        "exit_status" => status.exitstatus,
        "module_count" => AREA_MODULES.size,
        "expected_theorems" => all_theorems.size,
        "verified_theorems" => theorem_results.values.count { |r| r["standard_only"] },
        "forbidden_tokens" => static["forbidden_tokens"],
        "missing_theorems" => missing,
        "nonstandard_axioms" => nonstandard,
        "static_files" => static["files"],
        "theorems" => theorem_results
      }
    end

    def scan_pii_leaks(text)
      str = text.to_s
      leaks = []
      PII_PATTERNS.each do |label, pattern|
        leaks << label if str.match?(pattern)
      end
      leaks
    end

    def run_runtime_probes(output_dir, root: repo_root)
      probes = {}

      # W199: Total `LeanRuby.Emit.printExprTail` & remaining numeric RPrims live Prism + CRuby 3.4.13 probes
      w199_res = CapTailNumPrint.audit(repo_root: root, run_runtime: true)
      probes["W199_cap_tail_num_print"] = {
        "status" => (w199_res["status"] == "verified" &&
                     w199_res["partial_count_in_tail_lean"] == 0 &&
                     w199_res.dig("runtime_probes", "verified_probes").to_i >= 14 &&
                     w199_res.dig("prism_parse", "all_parsed") == true &&
                     w199_res["full_arbitrary_ruby_tail_equivalence"] == "unknown") ? "verified" : "unknown",
        "verified_probes" => w199_res.dig("runtime_probes", "verified_probes"),
        "partial_count_in_tail_lean" => w199_res["partial_count_in_tail_lean"],
        "prism_all_parsed" => w199_res.dig("prism_parse", "all_parsed")
      }

      # W200: Direct CRuby 3.4.13 `DEFINE_INSN` (`insns.def`) parser & stack-delta/semantics verification
      w200_ok_dir = File.join(output_dir, "probe_w200_ok")
      w200_mal_dir = File.join(output_dir, "probe_w200_mal")
      w200_unk_dir = File.join(output_dir, "probe_w200_unk")
      [w200_ok_dir, w200_mal_dir, w200_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w200_ok = CrubyInsnsDefParser.analyze({ "scenario" => "authentic_opt_plus_insns_def" }, w200_ok_dir)
      w200_mal = CrubyInsnsDefParser.analyze({ "scenario" => "malformed_insns_def_syntax_rejected" }, w200_mal_dir)
      w200_unk = CrubyInsnsDefParser.analyze({ "scenario" => "unmodeled_c_macro_fail_closed" }, w200_unk_dir)
      probes["W200_cruby_insns_def_parser"] = {
        "status" => (w200_ok["status"] == "checked" &&
                     w200_ok.dig("certificate", "status") == "proved" &&
                     w200_mal["status"] == "refuted" &&
                     w200_mal.dig("certificate", "status") == "proved" &&
                     w200_unk["status"] == "unknown" &&
                     w200_unk.dig("certificate", "status") == "proved" &&
                     w200_ok["full_cruby_c_macro_preprocessor"] == "unknown") ? "verified" : "unknown",
        "opt_plus_status" => w200_ok["status"],
        "malformed_rejected_status" => w200_mal["status"],
        "unmodeled_macro_fail_closed" => w200_unk["status"]
      }

      # W201: Real Cloudflare D1 edge SQLite semantics via `wrangler.cmd d1 execute --local`
      w201_ok_dir = File.join(output_dir, "probe_w201_ok")
      w201_ref_dir = File.join(output_dir, "probe_w201_ref")
      w201_unk_dir = File.join(output_dir, "probe_w201_unk")
      [w201_ok_dir, w201_ref_dir, w201_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w201_ok = CloudflareD1Sync::Runner.new("scenario" => "d1_atomic_batch_rollback", "mode" => "local").run(w201_ok_dir)
      w201_ref = CloudflareD1Sync::Runner.new("scenario" => "d1_unbatched_partial_write_counterexample", "mode" => "local").run(w201_ref_dir)
      w201_unk = CloudflareD1Sync::Runner.new("scenario" => "d1_edge_replica_lag_fail_closed", "mode" => "local").run(w201_unk_dir)
      w201_pii = scan_pii_leaks([w201_ok, w201_ref, w201_unk].map { |r| JSON.generate(r) }.join("\n"))
      probes["W201_cloudflare_d1_sync"] = {
        "status" => (w201_ok["status"] == "checked" &&
                     w201_ok["sql_executed_via_wrangler"] == true &&
                     w201_ok.dig("certificate", "status") == "proved" &&
                     w201_ref["status"] == "refuted" &&
                     w201_ref.dig("certificate", "status") == "proved" &&
                     w201_unk["status"] == "unknown" &&
                     w201_unk.dig("certificate", "status") == "proved" &&
                     w201_ok["account_id_redacted"] == true &&
                     w201_pii.empty?) ? "verified" : "unknown",
        "atomic_batch_status" => w201_ok["status"],
        "unbatched_counterexample" => w201_ref["status"],
        "edge_replica_lag_fail_closed" => w201_unk["status"],
        "database_engine" => w201_ok["database_engine"],
        "account_id_redacted" => w201_ok["account_id_redacted"],
        "pii_leaks" => w201_pii
      }

      # W202: Cloudflare Workers AI spec-only zero-hallucination gate (offline deterministic probe in CI)
      w202_ok_dir = File.join(output_dir, "probe_w202_ok")
      w202_ref_dir = File.join(output_dir, "probe_w202_ref")
      w202_unk_dir = File.join(output_dir, "probe_w202_unk")
      [w202_ok_dir, w202_ref_dir, w202_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w202_ok = CloudflareAiEval.run({ "scenario" => "spec_only_zero_hallucination_gate" }, w202_ok_dir)
      w202_ref = CloudflareAiEval.run({ "scenario" => "raw_llm_hallucination_counterexample" }, w202_ref_dir)
      w202_unk = CloudflareAiEval.run(
        {
          "scenario" => "unverified_llm_stochastic_generalization_fail_closed",
          "claim_unbounded_llm_generalization" => true
        },
        w202_unk_dir
      )
      w202_pii = scan_pii_leaks([w202_ok, w202_ref, w202_unk].map { |r| JSON.generate(r) }.join("\n"))
      probes["W202_cloudflare_ai_eval"] = {
        "status" => (w202_ok["status"] == "checked" &&
                     w202_ok.dig("certificate", "status") == "proved" &&
                     w202_ref["status"] == "refuted" &&
                     w202_ref.dig("certificate", "status") == "proved" &&
                     w202_unk["status"] == "unknown" &&
                     w202_unk.dig("certificate", "status") == "proved" &&
                     w202_ok["human_understanding_evaluation"] == "not_run" &&
                     w202_ok["llm_stochastic_generalization"] == "unknown" &&
                     w202_ok["normative_approved"] == false &&
                     w202_ok["account_id_redacted"] == true &&
                     w202_pii.empty?) ? "verified" : "unknown",
        "gate_status" => w202_ok["status"],
        "hallucination_counterexample" => w202_ref["status"],
        "stochastic_generalization_fail_closed" => w202_unk["status"],
        "human_understanding_evaluation" => w202_ok["human_understanding_evaluation"],
        "normative_approved" => w202_ok["normative_approved"],
        "account_id_redacted" => w202_ok["account_id_redacted"],
        "pii_leaks" => w202_pii
      }

      probes
    end

    def run_audit(output_dir, root: repo_root, file_overrides: {}, run_runtime: true)
      FileUtils.mkdir_p(output_dir)
      lean_audit = audit_lean_axioms(output_dir, root: root, file_overrides: file_overrides)
      runtime_probes = run_runtime ? run_runtime_probes(output_dir, root: root) : {}

      runtime_ok = !run_runtime || (runtime_probes.size == 4 &&
                                    runtime_probes.values.all? { |p| p["status"] == "verified" })
      all_ok = lean_audit["status"] == "proved" && runtime_ok

      report = {
        "schema_version" => 1,
        "audit_scope" => "cloudflare_deep_refinement_w199_w203",
        "status" => all_ok ? "verified_bounded" : "rejected",
        "account_id_redacted" => true,
        "normative_approved" => false,
        "human_understanding_evaluation" => "not_run",
        "llm_stochastic_generalization" => "unknown",
        "live_postgresql_server_execution" => "blocked_not_installed",
        "whole_program_unconditional_decision" => "unknown",
        "runtime" => RUBY_DESCRIPTION,
        "lean_axiom_audit" => lean_audit,
        "runtime_probes" => runtime_probes,
        "areas" => AREA_MODULES,
        "honest_boundaries" => HONEST_BOUNDARIES.dup
      }

      serialized = JSON.pretty_generate(report)
      # Exclude 64-hex SHA256 digests when scanning for 32-hex account IDs;
      # PII_PATTERNS already uses negative lookaround `(?<![0-9a-fA-F])...(?!...)`.
      leaks = scan_pii_leaks(serialized)
      unless leaks.empty?
        report["status"] = "rejected"
        report["pii_leak_detected"] = leaks
        serialized = JSON.pretty_generate(report)
      end

      File.binwrite(File.join(output_dir, "cloudflare_deep_audit.json"), serialized)
      report
    end

    def cli(argv)
      return 2 unless argv.length == 1

      output_dir = argv[0]
      report = run_audit(output_dir)
      puts JSON.generate({
        "status" => report["status"],
        "account_id_redacted" => report["account_id_redacted"],
        "normative_approved" => report["normative_approved"],
        "human_understanding_evaluation" => report["human_understanding_evaluation"],
        "llm_stochastic_generalization" => report["llm_stochastic_generalization"],
        "live_postgresql_server_execution" => report["live_postgresql_server_execution"],
        "whole_program_unconditional_decision" => report["whole_program_unconditional_decision"],
        "lean_modules" => report.dig("lean_axiom_audit", "module_count"),
        "lean_theorems" => report.dig("lean_axiom_audit", "verified_theorems"),
        "areas_verified" => report.fetch("runtime_probes").values.count { |p| p["status"] == "verified" },
        "areas_total" => report.fetch("runtime_probes").size
      })
      report["status"] == "verified_bounded" ? 0 : 1
    end
  end
end
