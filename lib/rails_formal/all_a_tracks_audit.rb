# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "tmpdir"
require_relative "cap_tail_total_e2e"
require_relative "cruby_insns_def_extended"
require_relative "cloudflare_do_queues"
require_relative "postgresql_live_mvcc"
require_relative "oss_rails_benchmark"
require_relative "worktree_hygiene_audit"

module RailsFormal
  # W210: Unified All A-Tracks Verification Auditor (W204-W210).
  # Audits:
  #   1. Zero `partial` and zero forbidden tokens in BOTH production `LeanRuby/Emit/Expr.lean`
  #      AND `LeanRuby/Emit/Tail.lean`, plus all 5 new Lean proof modules (W204-W208)
  #   2. Batched `lake env lean` `#print axioms` audit across all 30 core theorems
  #      (6 W204 + 6 W205 + 6 W206 + 6 W207 + 6 W208), standard axioms only
  #   3. Live runtime probes across all 6 A-tracks:
  #      - W204 (A1): Totalized `Tail.lean` + owned accumulator & Core->Printer->Tail E2E on Prism + CRuby 3.4.13
  #      - W205 (A2): 12-instruction direct `DEFINE_INSN` (`insns.def`) parser on CRuby 3.4.13 VM
  #      - W206 (A3): Cloudflare Durable Objects SQLite actor & Queues retry/DLQ on live `wrangler.cmd dev --local`
  #      - W207 (A4): Live PostgreSQL 18.7 MVCC (`REPEATABLE READ` write skew vs `SERIALIZABLE` SSI `SQLSTATE 40001`)
  #      - W208 (A5): Cleanroom OSS-architecture Rails 8 extraction & ActiveRecord WAL replay benchmark
  #      - W209 (A6): Non-destructive Git worktree hygiene inventory with user-home path redaction
  #   4. Zero PII/Account-ID/token/worker-URL/user-path leakage and strict honest boundaries.
  module AllATracksAudit
    module_function

    ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    FORBIDDEN_LEAN_PATTERN = /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    PII_PATTERNS = {
      "email" => /[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/,
      "uuid" => /[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}/,
      "account_id_32hex" => /(?<![0-9a-fA-F])[0-9a-fA-F]{32}(?![0-9a-fA-F])/,
      "workers_dev" => /workers\.dev/i,
      "bearer_token" => /Bearer\s+[A-Za-z0-9._-]+/i,
      "win_user_path" => %r{[A-Za-z]:[/\\]Users[/\\][^/\\\s]+}
    }.freeze

    AREA_MODULES = [
      {
        "area_id" => "W204",
        "title" => "Complete LeanRuby.Emit.Tail Totalization (0 partial) & Accumulator/E2E Proofs",
        "lean_module" => "LeanRuby.Emit.TailAnalysisProofs",
        "lean_file" => "LeanRuby/Emit/TailAnalysisProofs.lean",
        "theorems" => %w[
          LeanRuby.Emit.TailAnalysis.hasAnySelfCall_false_implies_isTailOnlySelfRec
          LeanRuby.Emit.TailAnalysis.isTailOnlySelfRec_send_self_tail
          LeanRuby.Emit.TailAnalysis.onlyReversed_arrayReverse_safe
          LeanRuby.Emit.TailAnalysis.countVar_lit_zero_and_var_exact
          LeanRuby.Emit.TailAnalysis.ownedAccumulatorParams_detects_safe_cons_loop
          LeanRuby.Emit.TailAnalysis.e2e_core_compile_to_ruby_printer_tail_exact
        ]
      },
      {
        "area_id" => "W205",
        "title" => "12-Instruction Direct CRuby insns.def DEFINE_INSN Parser & Semantics",
        "lean_module" => "Rails.CrubyInsnsDefExtended",
        "lean_file" => "Rails/CrubyInsnsDefExtended.lean",
        "theorems" => %w[
          CrubyInsnsDefExtended.extended_define_insn_stack_delta_exact
          CrubyInsnsDefExtended.parsed_opt_minus_mult_lt_sound
          CrubyInsnsDefExtended.parsed_setlocal_updates_frame_slot
          CrubyInsnsDefExtended.parsed_newarray_collects_n_elements
          CrubyInsnsDefExtended.parsed_send_and_invokeblock_frame_sound
          CrubyInsnsDefExtended.unmodeled_c_insn_or_bad_arity_fails_closed
        ]
      },
      {
        "area_id" => "W206",
        "title" => "Cloudflare Durable Objects SQLite Actor & Queues Retry/DLQ Semantics",
        "lean_module" => "Rails.CloudflareDoQueues",
        "lean_file" => "Rails/CloudflareDoQueues.lean",
        "theorems" => %w[
          CloudflareDoQueues.do_single_actor_linearizable_no_lost_update
          CloudflareDoQueues.do_idempotent_key_dedup_at_most_once
          CloudflareDoQueues.do_memory_only_state_eviction_loss_counterexample
          CloudflareDoQueues.queue_retry_and_dlq_message_conservation
          CloudflareDoQueues.queue_duplicate_delivery_requires_do_idempotency
          CloudflareDoQueues.do_cross_object_distributed_tx_or_global_partition_unknown
        ]
      },
      {
        "area_id" => "W207",
        "title" => "Live PostgreSQL 18.7 MVCC & SERIALIZABLE SSI (SQLSTATE 40001) Verification",
        "lean_module" => "Rails.PostgresqlLiveMvcc",
        "lean_file" => "Rails/PostgresqlLiveMvcc.lean",
        "theorems" => %w[
          PostgresqlLiveMvcc.pg_repeatable_read_write_skew_counterexample
          PostgresqlLiveMvcc.pg_serializable_ssi_blocks_write_skew
          PostgresqlLiveMvcc.pg_select_for_update_row_lock_prevents_lost_update
          PostgresqlLiveMvcc.pg_savepoint_rollback_preserves_outer_tx
          PostgresqlLiveMvcc.pg_check_constraint_and_trigger_enforces_nonneg
          PostgresqlLiveMvcc.uninstalled_mysql_redis_kafka_remains_blocked_or_unknown
        ]
      },
      {
        "area_id" => "W208",
        "title" => "Cleanroom OSS-Architecture Rails 8 Extraction & ActiveRecord Replay Benchmark",
        "lean_module" => "Rails.OssRailsBenchmark",
        "lean_file" => "Rails/OssRailsBenchmark.lean",
        "theorems" => %w[
          OssRailsBenchmark.oss_trust_level_monotonic_promotion_sound
          OssRailsBenchmark.oss_status_visibility_access_control_sound
          OssRailsBenchmark.oss_issue_workflow_transition_guard_sound
          OssRailsBenchmark.oss_extracted_spec_ambiguity_witness
          OssRailsBenchmark.oss_policy_regression_counterexample
          OssRailsBenchmark.unseen_oss_rails_app_without_spec_remains_unknown
        ]
      }
    ].freeze

    HONEST_BOUNDARIES = {
      "full_arbitrary_ruby_tail_equivalence" => "unknown",
      "unbounded_recursion_termination" => "unknown",
      "full_cruby_c_macro_preprocessor" => "unknown",
      "c_compiler_tcb_gcc_clang" => "unknown",
      "unmodeled_vm_c_helper_calls" => "unknown",
      "cloudflare_global_edge_network_partitions" => "unknown",
      "cross_do_distributed_tx_without_2pc" => "unknown",
      "queue_exactly_once_without_idempotent_consumer" => "unknown",
      "live_postgresql_server_execution" => "executed_live_postgresql_18",
      "live_mysql_server_execution" => "blocked_not_installed",
      "live_redis_kafka_server_execution" => "blocked_not_installed",
      "arbitrary_unseen_oss_rails_app_without_spec" => "unknown",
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

      # BOTH Expr.lean and Tail.lean must now have ZERO `partial` keywords and ZERO forbidden tokens!
      strict_files = [
        "LeanRuby/Emit/Expr.lean",
        "LeanRuby/Emit/Tail.lean"
      ] + AREA_MODULES.map { |m| m.fetch("lean_file") }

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
      audit_lean = File.join(output_dir, "all_a_tracks_axioms_audit.lean")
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

      # W204 (A1): Complete Tail.lean totalization (0 partial in Expr.lean & Tail.lean) + Prism/CRuby probes
      w204_res = CapTailTotalE2e.audit(repo_root: root, run_runtime: true)
      probes["W204_cap_tail_total_e2e"] = {
        "status" => (w204_res["status"] == "verified" &&
                     w204_res["total_partial_count"] == 0 &&
                     w204_res.dig("runtime_probes", "verified_probes").to_i >= 6 &&
                     w204_res.dig("prism_parse", "all_parsed") == true) ? "verified" : "unknown",
        "total_partial_count" => w204_res["total_partial_count"],
        "verified_probes" => w204_res.dig("runtime_probes", "verified_probes"),
        "prism_all_parsed" => w204_res.dig("prism_parse", "all_parsed")
      }

      # W205 (A2): 12-instruction direct CRuby 3.4.13 DEFINE_INSN (`insns.def`) parser
      w205_ok_dir = File.join(output_dir, "probe_w205_ok")
      w205_ref_dir = File.join(output_dir, "probe_w205_ref")
      w205_unk_dir = File.join(output_dir, "probe_w205_unk")
      [w205_ok_dir, w205_ref_dir, w205_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w205_ok = CrubyInsnsDefExtended.analyze({ "scenario" => "all_twelve_insns_def_verified" }, w205_ok_dir)
      w205_ref = CrubyInsnsDefExtended.analyze({ "scenario" => "bad_arity_or_underflow_counterexample" }, w205_ref_dir)
      w205_unk = CrubyInsnsDefExtended.analyze({ "scenario" => "unmodeled_c_helper_fail_closed" }, w205_unk_dir)
      probes["W205_cruby_insns_def_extended"] = {
        "status" => (w205_ok["status"] == "checked" &&
                     w205_ok.dig("certificate", "status") == "proved" &&
                     w205_ok["parsed_count"].to_i == 12 &&
                     w205_ref["status"] == "refuted" &&
                     w205_ref.dig("certificate", "status") == "proved" &&
                     w205_unk["status"] == "unknown" &&
                     w205_unk.dig("certificate", "status") == "proved") ? "verified" : "unknown",
        "parsed_count" => w205_ok["parsed_count"],
        "all_twelve_status" => w205_ok["status"],
        "bad_arity_counterexample" => w205_ref["status"],
        "unmodeled_helper_fail_closed" => w205_unk["status"]
      }

      # W206 (A3): Cloudflare Durable Objects SQLite actor & Queues retry/DLQ on live `wrangler.cmd dev --local`
      w206_ok_dir = File.join(output_dir, "probe_w206_ok")
      w206_ref_dir = File.join(output_dir, "probe_w206_ref")
      w206_unk_dir = File.join(output_dir, "probe_w206_unk")
      [w206_ok_dir, w206_ref_dir, w206_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w206_ok = CloudflareDoQueues.run({ "scenario" => "do_idempotent_dedup_and_queue_dlq" }, w206_ok_dir)
      w206_ref = CloudflareDoQueues.run({ "scenario" => "do_memory_eviction_loss_counterexample" }, w206_ref_dir)
      w206_unk = CloudflareDoQueues.run({ "scenario" => "do_cross_object_partition_fail_closed" }, w206_unk_dir)
      w206_pii = scan_pii_leaks([w206_ok, w206_ref, w206_unk].map { |r| JSON.generate(r) }.join("\n"))
      probes["W206_cloudflare_do_queues"] = {
        "status" => (w206_ok["status"] == "checked" &&
                     w206_ok.dig("certificate", "status") == "proved" &&
                     w206_ref["status"] == "refuted" &&
                     w206_ref.dig("certificate", "status") == "proved" &&
                     w206_unk["status"] == "unknown" &&
                     w206_unk.dig("certificate", "status") == "proved" &&
                     w206_ok["account_id_redacted"] == true &&
                     w206_pii.empty?) ? "verified" : "unknown",
        "do_queue_dlq_status" => w206_ok["status"],
        "eviction_counterexample" => w206_ref["status"],
        "cross_do_fail_closed" => w206_unk["status"],
        "account_id_redacted" => w206_ok["account_id_redacted"],
        "pii_leaks" => w206_pii
      }

      # W207 (A4): Real live PostgreSQL 18.7 MVCC & SSI (`SQLSTATE 40001`) via shared ephemeral cluster
      w207_ssi_dir = File.join(output_dir, "probe_w207_ssi")
      w207_rr_dir = File.join(output_dir, "probe_w207_rr")
      w207_ext_dir = File.join(output_dir, "probe_w207_ext")
      [w207_ssi_dir, w207_rr_dir, w207_ext_dir].each { |d| FileUtils.mkdir_p(d) }
      w207_ssi = nil
      w207_rr = nil
      w207_ext = nil
      PostgresqlLiveMvcc.with_ephemeral_pg do |cluster|
        w207_ssi = PostgresqlLiveMvcc.run({ "scenario" => "pg_serializable_ssi_prevents_write_skew" }, w207_ssi_dir, cluster: cluster)
        w207_rr = PostgresqlLiveMvcc.run({ "scenario" => "pg_repeatable_read_write_skew_witness" }, w207_rr_dir, cluster: cluster)
        w207_ext = PostgresqlLiveMvcc.run({ "scenario" => "external_mysql_redis_not_installed" }, w207_ext_dir, cluster: cluster)
      end
      probes["W207_postgresql_live_mvcc"] = {
        "status" => (w207_ssi["status"] == "checked" &&
                     w207_ssi.dig("certificate", "status") == "proved" &&
                     w207_ssi["ssi_sqlstate"] == "40001" &&
                     w207_rr["status"] == "refuted" &&
                     w207_rr.dig("certificate", "status") == "proved" &&
                     w207_rr["final_on_call_count"] == 0 &&
                     w207_ext["status"] == "unknown" &&
                     w207_ext.dig("certificate", "status") == "proved" &&
                     w207_ssi["live_postgresql_server_execution"] == "executed_live_postgresql_18" &&
                     w207_ssi["live_mysql_server_execution"] == "blocked_not_installed" &&
                     w207_ssi["live_redis_kafka_server_execution"] == "blocked_not_installed") ? "verified" : "unknown",
        "server_version" => w207_ssi["server_version"],
        "ssi_sqlstate" => w207_ssi["ssi_sqlstate"],
        "write_skew_counterexample" => w207_rr["status"],
        "live_postgresql_server_execution" => w207_ssi["live_postgresql_server_execution"],
        "live_mysql_server_execution" => w207_ssi["live_mysql_server_execution"],
        "live_redis_kafka_server_execution" => w207_ssi["live_redis_kafka_server_execution"]
      }

      # W208 (A5): Cleanroom OSS-architecture Rails 8 extraction & ActiveRecord WAL replay benchmark
      w208_ok_dir = File.join(output_dir, "probe_w208_ok")
      w208_ref_dir = File.join(output_dir, "probe_w208_ref")
      w208_unk_dir = File.join(output_dir, "probe_w208_unk")
      [w208_ok_dir, w208_ref_dir, w208_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w208_ok = OssRailsBenchmark.run({ "scenario" => "discourse_trust_level_benchmark" }, w208_ok_dir)
      w208_ref = OssRailsBenchmark.run({ "scenario" => "oss_policy_ambiguity_and_regression_witness" }, w208_ref_dir)
      w208_unk = OssRailsBenchmark.run({ "scenario" => "unseen_oss_rails_app_without_spec_fail_closed" }, w208_unk_dir)
      probes["W208_oss_rails_benchmark"] = {
        "status" => (w208_ok["status"] == "checked" &&
                     w208_ok.dig("certificate", "status") == "proved" &&
                     w208_ref["status"] == "refuted" &&
                     w208_ref.dig("certificate", "status") == "proved" &&
                     w208_unk["status"] == "unknown" &&
                     w208_unk.dig("certificate", "status") == "proved" &&
                     w208_ok["human_understanding_evaluation"] == "not_run" &&
                     w208_ok["normative_approved"] == false) ? "verified" : "unknown",
        "discourse_benchmark_status" => w208_ok["status"],
        "regression_counterexample" => w208_ref["status"],
        "unseen_oss_fail_closed" => w208_unk["status"],
        "human_understanding_evaluation" => w208_ok["human_understanding_evaluation"],
        "normative_approved" => w208_ok["normative_approved"]
      }

      # W209 (A6): Non-destructive Git worktree hygiene inventory
      w209_res = WorktreeHygieneAudit.audit(root: root)
      w209_pii = scan_pii_leaks(JSON.generate(w209_res))
      probes["W209_worktree_hygiene_audit"] = {
        "status" => (w209_res["status"] == "audited" &&
                     w209_res["non_destructive"] == true &&
                     w209_res["destructive_actions_performed"] == 0 &&
                     w209_res["user_paths_redacted"] == true &&
                     w209_pii.empty?) ? "verified" : "unknown",
        "non_destructive" => w209_res["non_destructive"],
        "destructive_actions_performed" => w209_res["destructive_actions_performed"],
        "total_worktrees" => w209_res["total_worktrees"],
        "counts" => w209_res["counts"]
      }

      probes
    end

    def run_audit(output_dir, root: repo_root, file_overrides: {}, run_runtime: true)
      FileUtils.mkdir_p(output_dir)
      lean_audit = audit_lean_axioms(output_dir, root: root, file_overrides: file_overrides)
      runtime_probes = run_runtime ? run_runtime_probes(output_dir, root: root) : {}

      runtime_ok = !run_runtime || (runtime_probes.size == 6 &&
                                    runtime_probes.values.all? { |p| p["status"] == "verified" })
      all_ok = lean_audit["status"] == "proved" && runtime_ok

      report = {
        "schema_version" => 1,
        "audit_scope" => "all_a_tracks_w204_w210",
        "status" => all_ok ? "verified_bounded" : "rejected",
        "account_id_redacted" => true,
        "user_paths_redacted" => true,
        "normative_approved" => false,
        "human_understanding_evaluation" => "not_run",
        "live_postgresql_server_execution" => "executed_live_postgresql_18",
        "live_mysql_server_execution" => "blocked_not_installed",
        "live_redis_kafka_server_execution" => "blocked_not_installed",
        "whole_program_unconditional_decision" => "unknown",
        "runtime" => RUBY_DESCRIPTION,
        "lean_axiom_audit" => lean_audit,
        "runtime_probes" => runtime_probes,
        "areas" => AREA_MODULES,
        "honest_boundaries" => HONEST_BOUNDARIES.dup
      }

      serialized = JSON.pretty_generate(report)
      leaks = scan_pii_leaks(serialized)
      unless leaks.empty?
        report["status"] = "rejected"
        report["pii_leak_detected"] = leaks
        serialized = JSON.pretty_generate(report)
      end

      File.binwrite(File.join(output_dir, "all_a_tracks_audit.json"), serialized)
      report
    end

    def cli(argv)
      return 2 unless argv.length == 1

      output_dir = argv[0]
      report = run_audit(output_dir)
      puts JSON.generate({
        "status" => report["status"],
        "account_id_redacted" => report["account_id_redacted"],
        "user_paths_redacted" => report["user_paths_redacted"],
        "normative_approved" => report["normative_approved"],
        "human_understanding_evaluation" => report["human_understanding_evaluation"],
        "live_postgresql_server_execution" => report["live_postgresql_server_execution"],
        "live_mysql_server_execution" => report["live_mysql_server_execution"],
        "live_redis_kafka_server_execution" => report["live_redis_kafka_server_execution"],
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
