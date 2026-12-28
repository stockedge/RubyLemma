# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "tmpdir"
require_relative "cap_full_print_expr"
require_relative "native_ruby_cext"
require_relative "deep_cruby_cvm_ext"
require_relative "frontier_consensus_mvcc"
require_relative "frontier_rails_eval"

module RailsFormal
  # W198: Unified Frontier Verification Auditor (W193-W198).
  # Audits:
  #   1. Zero `partial` keywords in production `LeanRuby/Emit/Expr.lean` and zero forbidden tokens
  #      across all 5 new frontier Lean modules
  #   2. Batched `lake env lean` `#print axioms` audit across all 31 core theorems
  #      (7 W193 + 6 W194 + 6 W195 + 6 W196 + 6 W197), standard axioms only
  #   3. Live runtime probes across all 5 frontier areas (Prism + CRuby 3.4.13, real #include <ruby.h>
  #      .so build & child-process require, extended InstructionSequence traces, TCP delayed Multi-Paxos +
  #      SQLite WAL CTE/MVCC, complex Rails 8 ActiveRecord has_many :through / polymorphic / HAVING)
  #   4. Strict enforcement of honest boundaries: uninstalled external servers (`blocked_not_installed`),
  #      unrun live AI / human evaluations (`not_run`), mathematically undecidable boundaries (`unknown`),
  #      and `normative_approved: false`.
  module FrontierAudit
    module_function

    ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    FORBIDDEN_LEAN_PATTERN = /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    AREA_MODULES = [
      {
        "area_id" => "W193",
        "title" => "Full LeanRuby.Emit.printExpr Branches & Program Module Emission",
        "lean_module" => "LeanRuby.Emit.FullPrintExprProofs",
        "lean_file" => "LeanRuby/Emit/FullPrintExprProofs.lean",
        "theorems" => %w[
          LeanRuby.Emit.FullPrintExpr.printExpr_comparisons_and_logic_exact
          LeanRuby.Emit.FullPrintExpr.printExpr_string_and_option_prims_exact
          LeanRuby.Emit.FullPrintExpr.printExpr_arrayCons_owned_vs_unowned
          LeanRuby.Emit.FullPrintExpr.printExpr_dataNew_and_dataField_exact
          LeanRuby.Emit.FullPrintExpr.printExpr_send_and_general_caseIn_exact
          LeanRuby.Emit.FullPrintExpr.bindLocal_fresh_no_collision
          LeanRuby.Emit.FullPrintExpr.printProgram_emits_module_and_def
        ]
      },
      {
        "area_id" => "W194",
        "title" => "Real ruby.h Native CRuby C Extension (.so) Build & require Execution",
        "lean_module" => "Rails.NativeRubyCExt",
        "lean_file" => "Rails/NativeRubyCExt.lean",
        "theorems" => %w[
          NativeRubyCExt.init_registers_method_with_exact_arity
          NativeRubyCExt.num2long_rejects_non_integer_with_type_error
          NativeRubyCExt.rb_gc_guard_survives_forced_gc_start
          NativeRubyCExt.rb_ensure_releases_native_resource_on_rb_raise
          NativeRubyCExt.aliased_buffer_overwrite_counterexample
          NativeRubyCExt.opaque_so_binary_without_source_fails_closed
        ]
      },
      {
        "area_id" => "W195",
        "title" => "Extended CRuby C VM Refinement (Multi-Frame/Arrays/Strings/Exceptions/Blocks)",
        "lean_module" => "Rails.DeepCrubyCVmExt",
        "lean_file" => "Rails/DeepCrubyCVmExt.lean",
        "theorems" => %w[
          DeepCrubyCVmExt.multi_frame_call_leave_refines_cfp_stack
          DeepCrubyCVmExt.array_and_string_insns_refine_yarv
          DeepCrubyCVmExt.exception_table_rescue_and_ensure_unwind_refines
          DeepCrubyCVmExt.block_closure_invokeblock_refines_captured_env
          DeepCrubyCVmExt.uncaught_exception_or_frame_overflow_counterexample
          DeepCrubyCVmExt.unmodeled_cvm_ext_subsystem_fails_closed
        ]
      },
      {
        "area_id" => "W196",
        "title" => "Multi-Paxos, Raft Snapshots, Joint Consensus, MVCC Write Skew & Recursive CTEs",
        "lean_module" => "Rails.FrontierConsensusMvcc",
        "lean_file" => "Rails/FrontierConsensusMvcc.lean",
        "theorems" => %w[
          FrontierConsensusMvcc.multipaxos_slot_agreement_independent
          FrontierConsensusMvcc.raft_snapshot_compaction_preserves_state_machine
          FrontierConsensusMvcc.joint_consensus_no_split_brain_during_reconfig
          FrontierConsensusMvcc.mvcc_write_skew_counterexample_under_snapshot_isolation
          FrontierConsensusMvcc.bounded_recursive_cte_terminates
          FrontierConsensusMvcc.uninstalled_external_db_or_flp_liveness_unknown
        ]
      },
      {
        "area_id" => "W197",
        "title" => "Complex Rails 8 Evaluation Harness (has_many through/Polymorphic/Scopes/HAVING)",
        "lean_module" => "Rails.FrontierRailsEval",
        "lean_file" => "Rails/FrontierRailsEval.lean",
        "theorems" => %w[
          FrontierRailsEval.has_many_through_join_composition_sound
          FrontierRailsEval.polymorphic_type_disjoint_no_id_collision
          FrontierRailsEval.chained_scopes_eq_conjunction
          FrontierRailsEval.group_having_threshold_sound
          FrontierRailsEval.unrun_ai_or_human_eval_cannot_claim_measured
          FrontierRailsEval.unseen_rails_app_without_spec_remains_unknown
        ]
      }
    ].freeze

    HONEST_BOUNDARIES = {
      "full_arbitrary_ruby_grammar_roundtrip" => "unknown",
      "full_cruby_c_vm_equivalence" => "unknown",
      "opaque_binary_so_without_source" => "unknown",
      "arbitrary_c_aliasing_undecidable" => "unknown",
      "os_kernel_and_compiler_tcb" => "unknown",
      "full_cruby_c_codebase_unmodeled_subsystems" => "unknown",
      "c_compiler_tcb_gcc_clang" => "unknown",
      "native_thread_gvl_and_gc_compaction" => "unknown",
      "live_postgresql_server_execution" => "blocked_not_installed",
      "live_mysql_server_execution" => "blocked_not_installed",
      "live_redis_kafka_server_execution" => "blocked_not_installed",
      "asynchronous_liveness_flp" => "unknown",
      "byzantine_fault_tolerance" => "unknown",
      "live_ai_comparison" => "not_run",
      "human_understanding_evaluation" => "not_run",
      "arbitrary_unseen_rails_app_without_spec" => "unknown",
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
      rel_files = ["LeanRuby/Emit/Expr.lean"] + AREA_MODULES.map { |m| m.fetch("lean_file") }

      rel_files.uniq.each do |rel|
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
      audit_lean = File.join(output_dir, "frontier_axioms_audit.lean")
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

    def run_runtime_probes(output_dir, root: repo_root)
      probes = {}

      # W193: Full LeanRuby.Emit.printExpr & Program module emission live Prism + CRuby 3.4.13 probes
      w193_res = CapFullPrintExpr.audit(repo_root: root, run_runtime: true)
      probes["W193_cap_full_print_expr"] = {
        "status" => (w193_res["status"] == "verified" &&
                     w193_res["partial_count_in_expr_lean"] == 0 &&
                     w193_res.dig("runtime_probes", "verified_probes").to_i >= 16 &&
                     w193_res.dig("unknown_boundaries", "full_arbitrary_ruby_grammar_roundtrip") == "unknown") ? "verified" : "unknown",
        "verified_probes" => w193_res.dig("runtime_probes", "verified_probes"),
        "partial_count_in_expr_lean" => w193_res["partial_count_in_expr_lean"]
      }

      # W194: Real #include <ruby.h> native .so extension build & isolated child-process require
      w194_ok_dir = File.join(output_dir, "probe_w194_ok")
      w194_alias_dir = File.join(output_dir, "probe_w194_alias")
      w194_unk_dir = File.join(output_dir, "probe_w194_unk")
      [w194_ok_dir, w194_alias_dir, w194_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w194_ok = NativeRubyCExt.analyze({ "scenario" => "native_init_and_type_checked_arith" }, w194_ok_dir)
      w194_alias = NativeRubyCExt.analyze({ "scenario" => "aliased_buffer_corruption_witness" }, w194_alias_dir)
      w194_unk = NativeRubyCExt.analyze({ "scenario" => "opaque_so_without_source_fail_closed", "has_c_source" => false }, w194_unk_dir)
      probes["W194_native_ruby_cext"] = {
        "status" => (w194_ok["status"] == "checked_proved" &&
                     w194_ok.dig("certificate", "status") == "proved" &&
                     w194_alias["status"] == "refuted" &&
                     w194_alias.dig("certificate", "status") == "proved" &&
                     w194_unk["status"] == "unknown" &&
                     w194_unk.dig("certificate", "status") == "proved" &&
                     w194_ok["opaque_binary_so_without_source"] == "unknown") ? "verified" : "unknown",
        "native_so_status" => w194_ok["status"],
        "aliased_corruption_counterexample" => w194_alias["status"],
        "opaque_so_fail_closed" => w194_unk["status"]
      }

      # W195: Extended CRuby C VM (multi-frame, arrays/strings, rescue/ensure, blocks, overflow, Fiber fail-closed)
      w195_frame_dir = File.join(output_dir, "probe_w195_frame")
      w195_block_dir = File.join(output_dir, "probe_w195_block")
      w195_over_dir = File.join(output_dir, "probe_w195_over")
      w195_fiber_dir = File.join(output_dir, "probe_w195_fiber")
      [w195_frame_dir, w195_block_dir, w195_over_dir, w195_fiber_dir].each { |d| FileUtils.mkdir_p(d) }
      w195_frame = DeepCrubyCVmExt.analyze({ "scenario" => "multi_frame_method_call_refinement" }, w195_frame_dir)
      w195_block = DeepCrubyCVmExt.analyze({ "scenario" => "block_yield_closure_refinement" }, w195_block_dir)
      w195_over = DeepCrubyCVmExt.analyze({ "scenario" => "stack_overflow_or_fiber_fail_closed" }, w195_over_dir)
      w195_fiber = DeepCrubyCVmExt.analyze(
        { "scenario" => "stack_overflow_or_fiber_fail_closed", "source" => DeepCrubyCVmExt::SOURCE_FIBER },
        w195_fiber_dir
      )
      probes["W195_deep_cruby_cvm_ext"] = {
        "status" => (w195_frame["status"] == "checked" &&
                     w195_frame.dig("certificate", "status") == "proved" &&
                     w195_block["status"] == "checked" &&
                     w195_block.dig("certificate", "status") == "proved" &&
                     w195_over["status"] == "refuted" &&
                     w195_over.dig("certificate", "status") == "proved" &&
                     w195_fiber["status"] == "unknown" &&
                     w195_fiber.dig("certificate", "status") == "proved") ? "verified" : "unknown",
        "multi_frame_status" => w195_frame["status"],
        "block_closure_status" => w195_block["status"],
        "stack_overflow_counterexample" => w195_over["status"],
        "fiber_fail_closed" => w195_fiber["status"]
      }

      # W196: Multi-Paxos TCP delay, SQLite WAL WITH RECURSIVE CTE, MVCC write skew, external DB blocked_not_installed
      w196_mp_dir = File.join(output_dir, "probe_w196_mp")
      w196_cte_dir = File.join(output_dir, "probe_w196_cte")
      w196_ws_dir = File.join(output_dir, "probe_w196_ws")
      w196_pg_dir = File.join(output_dir, "probe_w196_pg")
      [w196_mp_dir, w196_cte_dir, w196_ws_dir, w196_pg_dir].each { |d| FileUtils.mkdir_p(d) }
      w196_mp = FrontierConsensusMvcc.new({ "scenario" => "multipaxos_multi_slot_under_tcp_delay" }).run(w196_mp_dir)
      w196_cte = FrontierConsensusMvcc.new({ "scenario" => "bounded_recursive_cte_sqlite_wal" }).run(w196_cte_dir)
      w196_ws = FrontierConsensusMvcc.new({ "scenario" => "mvcc_snapshot_write_skew_witness" }).run(w196_ws_dir)
      w196_pg = FrontierConsensusMvcc.new({ "scenario" => "external_postgres_not_installed" }).run(w196_pg_dir)
      probes["W196_frontier_consensus_mvcc"] = {
        "status" => (w196_mp["status"] == "checked" &&
                     w196_mp.dig("certificate", "status") == "proved" &&
                     w196_cte["status"] == "checked" &&
                     w196_cte.dig("certificate", "status") == "proved" &&
                     w196_ws["status"] == "refuted" &&
                     w196_ws.dig("certificate", "status") == "proved" &&
                     w196_pg["status"] == "unknown" &&
                     w196_mp["live_postgresql_server_execution"] == "blocked_not_installed") ? "verified" : "unknown",
        "multipaxos_status" => w196_mp["status"],
        "recursive_cte_status" => w196_cte["status"],
        "mvcc_write_skew_counterexample" => w196_ws["status"],
        "external_postgres_status" => w196_pg["status"],
        "live_postgresql_server_execution" => w196_mp["live_postgresql_server_execution"]
      }

      # W197: Complex Rails 8 eval harness (has_many :through, polymorphic, honest unrun AI/human gate)
      w197_hmt_dir = File.join(output_dir, "probe_w197_hmt")
      w197_poly_dir = File.join(output_dir, "probe_w197_poly")
      w197_gate_dir = File.join(output_dir, "probe_w197_gate")
      w197_unk_dir = File.join(output_dir, "probe_w197_unk")
      [w197_hmt_dir, w197_poly_dir, w197_gate_dir, w197_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w197_hmt = FrontierRailsEval.run({ "scenario" => "has_many_through_composition_eval" }, w197_hmt_dir)
      w197_poly = FrontierRailsEval.run({ "scenario" => "polymorphic_association_disjoint_eval" }, w197_poly_dir)
      w197_gate = FrontierRailsEval.run({ "scenario" => "honest_external_eval_gate_check" }, w197_gate_dir)
      w197_unk = FrontierRailsEval.run(
        { "scenario" => "unseen_rails_app_without_spec_fail_closed", "has_explicit_spec" => false },
        w197_unk_dir
      )
      probes["W197_frontier_rails_eval"] = {
        "status" => (w197_hmt["status"] == "checked" &&
                     w197_hmt.dig("certificate", "status") == "proved" &&
                     w197_poly["status"] == "checked" &&
                     w197_poly.dig("certificate", "status") == "proved" &&
                     w197_gate["status"] == "checked" &&
                     w197_gate["live_ai_comparison"] == "not_run" &&
                     w197_gate["human_understanding_evaluation"] == "not_run" &&
                     w197_gate["normative_approved"] == false &&
                     w197_unk["status"] == "unknown") ? "verified" : "unknown",
        "has_many_through_status" => w197_hmt["status"],
        "polymorphic_status" => w197_poly["status"],
        "live_ai_comparison" => w197_gate["live_ai_comparison"],
        "human_understanding_evaluation" => w197_gate["human_understanding_evaluation"],
        "unseen_app_fail_closed" => w197_unk["status"],
        "normative_approved" => w197_gate["normative_approved"]
      }

      probes
    end

    def run_audit(output_dir, root: repo_root, file_overrides: {}, run_runtime: true)
      FileUtils.mkdir_p(output_dir)
      lean_audit = audit_lean_axioms(output_dir, root: root, file_overrides: file_overrides)
      runtime_probes = run_runtime ? run_runtime_probes(output_dir, root: root) : {}

      runtime_ok = !run_runtime || (runtime_probes.size == 5 &&
                                    runtime_probes.values.all? { |p| p["status"] == "verified" })
      all_ok = lean_audit["status"] == "proved" && runtime_ok

      report = {
        "schema_version" => 1,
        "audit_scope" => "frontier_verification_expansion_w193_w198",
        "status" => all_ok ? "verified_bounded" : "rejected",
        "normative_approved" => false,
        "live_ai_comparison" => "not_run",
        "human_understanding_evaluation" => "not_run",
        "live_postgresql_server_execution" => "blocked_not_installed",
        "whole_program_unconditional_decision" => "unknown",
        "runtime" => RUBY_DESCRIPTION,
        "lean_axiom_audit" => lean_audit,
        "runtime_probes" => runtime_probes,
        "areas" => AREA_MODULES,
        "honest_boundaries" => HONEST_BOUNDARIES.dup
      }
      File.binwrite(File.join(output_dir, "frontier_audit.json"), JSON.pretty_generate(report))
      report
    end

    def cli(argv)
      return 2 unless argv.length == 1

      output_dir = argv[0]
      report = run_audit(output_dir)
      puts JSON.generate({
        "status" => report["status"],
        "normative_approved" => report["normative_approved"],
        "live_ai_comparison" => report["live_ai_comparison"],
        "human_understanding_evaluation" => report["human_understanding_evaluation"],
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
