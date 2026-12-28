# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "tmpdir"
require_relative "cap_emit_zero_partial"
require_relative "external_broker_mysql_probe"
require_relative "real_oss_rails_extraction"
require_relative "worktree_hygiene_audit"
require_relative "cruby_insns_def_30"

module RailsFormal
  # W216: Unified Optional Track 1 Verification Auditor (W211-W216).
  # Audits:
  #   1. Zero `partial` and zero forbidden tokens across ALL `.lean` files in `LeanRuby/Emit/`
  #      (all 15 files!) plus all 4 new Lean proof modules (W211, W212, W213, W215)
  #   2. Batched `lake env lean` `#print axioms` audit across all 24 new core theorems
  #      (6 W211 + 6 W212 + 6 W213 + 6 W215), standard axioms only
  #   3. Live runtime probes across all 5 tracks:
  #      - W211 (1.1): 0 `partial` across `LeanRuby/Emit/` + 5 live Prism/CRuby guard & ADT probes
  #      - W212 (1.2): TCP RESP2 loopback probe + honest `blocked_not_installed` for MySQL/Redis/Kafka
  #      - W213 (1.3): Direct Prism extraction on pinned MIT upstream Rails repo `ankane/blazer`
  #      - W214 (1.4): Clean worktree hygiene + verified legacy integrations (`Gen02`, `IR`, `ML50`, `ML50IR`)
  #      - W215 (1.5): 30-instruction direct CRuby 3.4.13 `DEFINE_INSN` parser & VM verification
  #   4. Zero PII/Account-ID/token/user-home-path leaks and strict honest boundaries.
  module OptTrack1Audit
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

    LEGACY_INTEGRATED_FILES = %w[
      Rails/Gen02.lean
      LeanRuby/IR/Cfg.lean
      LeanRuby/IR/Numeric.lean
      Rails/ML50/Concurrency.lean
      Rails/ML50/EffectState.lean
      Rails/ML50/Relational.lean
      ML50IR.lean
    ].freeze

    AREA_MODULES = [
      {
        "area_id" => "W211",
        "title" => "100% Partial-Free LeanRuby/Emit (Adt/Program Totalization & Direct Proofs)",
        "lean_module" => "LeanRuby.Emit.EmitterTotalProofs",
        "lean_file" => "LeanRuby/Emit/EmitterTotalProofs.lean",
        "theorems" => %w[
          LeanRuby.Emit.EmitterTotal.printTypeGuard_scalars_exact
          LeanRuby.Emit.EmitterTotal.printTypeGuard_list_option_prod_exact
          LeanRuby.Emit.EmitterTotal.adtsReachableFrom_zero_fuel_and_empty_exact
          LeanRuby.Emit.EmitterTotal.findDefect_unbound_var_rejected
          LeanRuby.Emit.EmitterTotal.findDefect_prim_arity_mismatch_rejected
          LeanRuby.Emit.EmitterTotal.printProgram_valid_ok_and_invalid_error
        ]
      },
      {
        "area_id" => "W212",
        "title" => "External MySQL InnoDB, Redis RESP2 & Kafka Semantics with Honest Environment Probe",
        "lean_module" => "Rails.ExternalBrokerMysqlSemantics",
        "lean_file" => "Rails/ExternalBrokerMysqlSemantics.lean",
        "theorems" => %w[
          ExternalBrokerMysqlSemantics.mysql_read_committed_nonrepeatable_read_counterexample
          ExternalBrokerMysqlSemantics.mysql_innodb_gap_lock_prevents_phantom
          ExternalBrokerMysqlSemantics.redis_atomic_incrby_conserves_vs_get_set_lost_update
          ExternalBrokerMysqlSemantics.redis_set_nx_ex_mutual_exclusion_until_ttl
          ExternalBrokerMysqlSemantics.kafka_partition_offset_monotonic_and_rebalance_requires_idempotency
          ExternalBrokerMysqlSemantics.uninstalled_mysql_redis_kafka_remains_blocked_not_installed
        ]
      },
      {
        "area_id" => "W213",
        "title" => "Direct Prism Extraction & Lean Verification on Pinned MIT Rails Repo ankane/blazer",
        "lean_module" => "Rails.RealOssRailsExtraction",
        "lean_file" => "Rails/RealOssRailsExtraction.lean",
        "theorems" => %w[
          RealOssRailsExtraction.extracted_ar_validations_and_associations_sound
          RealOssRailsExtraction.extracted_controller_before_action_guard_sound
          RealOssRailsExtraction.extracted_missing_auth_guard_counterexample
          RealOssRailsExtraction.extracted_read_only_query_policy_preserves_db
          RealOssRailsExtraction.dynamic_metaprogramming_in_real_oss_fails_closed
          RealOssRailsExtraction.unverified_real_oss_repo_remains_non_normative
        ]
      },
      {
        "area_id" => "W215",
        "title" => "30-Instruction Direct CRuby 3.4.13 DEFINE_INSN (insns.def) Parser & Semantics",
        "lean_module" => "Rails.CrubyInsnsDef30",
        "lean_file" => "Rails/CrubyInsnsDef30.lean",
        "theorems" => %w[
          CrubyInsnsDef30.thirty_define_insns_stack_delta_exact
          CrubyInsnsDef30.parsed_div_mod_and_zero_div_fault_sound
          CrubyInsnsDef30.parsed_comparisons_and_predicates_sound
          CrubyInsnsDef30.parsed_array_ops_and_stack_shuffles_sound
          CrubyInsnsDef30.parsed_branchif_and_jump_control_sound
          CrubyInsnsDef30.unmodeled_insn_or_div_zero_fails_closed
        ]
      }
    ].freeze

    HONEST_BOUNDARIES = {
      "full_arbitrary_ruby_grammar_roundtrip" => "unknown",
      "unbounded_recursion_termination" => "unknown",
      "live_mysql_server_execution" => "blocked_not_installed",
      "live_redis_server_execution" => "blocked_not_installed",
      "live_kafka_server_execution" => "blocked_not_installed",
      "arbitrary_unseen_oss_rails_app_without_spec" => "unknown",
      "full_cruby_c_macro_preprocessor" => "unknown",
      "c_compiler_tcb_gcc_clang" => "unknown",
      "unmodeled_vm_c_helper_calls" => "unknown",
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

      emit_dir = File.join(root, "LeanRuby/Emit")
      emit_rel_files = Dir.glob(File.join(emit_dir, "*.lean")).sort.map do |p|
        "LeanRuby/Emit/#{File.basename(p)}"
      end
      strict_files = (emit_rel_files + AREA_MODULES.map { |m| m.fetch("lean_file") }).uniq

      strict_files.each do |rel|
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
        "emit_files_scanned" => emit_rel_files.size,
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
      audit_lean = File.join(output_dir, "opt_track1_axioms_audit.lean")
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
        "emit_files_scanned" => static["emit_files_scanned"],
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

      # W211 (1.1): 0 partial across ALL LeanRuby/Emit/*.lean + 5 live Prism/CRuby guard/ADT probes
      w211_res = CapEmitZeroPartial.audit(repo_root: root, run_runtime: true)
      probes["W211_cap_emit_zero_partial"] = {
        "status" => (w211_res["status"] == "verified" &&
                     w211_res["total_partial_count"] == 0 &&
                     w211_res["emit_file_count"].to_i >= 15 &&
                     w211_res.dig("runtime_probes", "verified_probes").to_i >= 5 &&
                     w211_res.dig("prism_parse", "all_parsed") == true) ? "verified" : "unknown",
        "emit_file_count" => w211_res["emit_file_count"],
        "total_partial_count" => w211_res["total_partial_count"],
        "verified_probes" => w211_res.dig("runtime_probes", "verified_probes")
      }

      # W212 (1.2): External MySQL/Redis/Kafka semantics + TCP RESP2 loopback + honest blocked_not_installed
      w212_ok_dir = File.join(output_dir, "probe_w212_ok")
      w212_ref_dir = File.join(output_dir, "probe_w212_ref")
      w212_unk_dir = File.join(output_dir, "probe_w212_unk")
      [w212_ok_dir, w212_ref_dir, w212_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w212_ok = ExternalBrokerMysqlProbe.new("scenario" => "resp2_atomic_incrby_and_set_nx_protocol_probe").run(w212_ok_dir)
      w212_ref = ExternalBrokerMysqlProbe.new("scenario" => "mysql_read_committed_and_redis_get_set_counterexamples").run(w212_ref_dir)
      w212_unk = ExternalBrokerMysqlProbe.new("scenario" => "external_mysql_redis_kafka_live_server_check").run(w212_unk_dir)
      probes["W212_external_broker_mysql_probe"] = {
        "status" => (w212_ok["status"] == "checked" &&
                     w212_ok.dig("certificate", "status") == "proved" &&
                     w212_ref["status"] == "refuted" &&
                     w212_ref.dig("certificate", "status") == "proved" &&
                     w212_unk["status"] == "unknown" &&
                     w212_unk.dig("certificate", "status") == "proved" &&
                     w212_ok["live_mysql_server_execution"] == "blocked_not_installed" &&
                     w212_ok["live_redis_server_execution"] == "blocked_not_installed" &&
                     w212_ok["live_kafka_server_execution"] == "blocked_not_installed") ? "verified" : "unknown",
        "resp2_loopback_status" => w212_ok["status"],
        "counterexample_status" => w212_ref["status"],
        "live_server_check_status" => w212_unk["status"],
        "live_mysql_server_execution" => w212_ok["live_mysql_server_execution"],
        "live_redis_server_execution" => w212_ok["live_redis_server_execution"],
        "live_kafka_server_execution" => w212_ok["live_kafka_server_execution"]
      }

      # W213 (1.3): Direct Prism extraction on pinned MIT upstream Rails repo `ankane/blazer`
      w213_mod_dir = File.join(output_dir, "probe_w213_mod")
      w213_ref_dir = File.join(output_dir, "probe_w213_ref")
      w213_unk_dir = File.join(output_dir, "probe_w213_unk")
      [w213_mod_dir, w213_ref_dir, w213_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w213_mod = nil
      w213_ref = nil
      w213_unk = nil
      RealOssRailsExtraction.with_ephemeral_blazer_clone do |repo_dir|
        w213_mod = RealOssRailsExtraction.run({ "scenario" => "real_blazer_models_prism_extraction", "repo_dir" => repo_dir }, w213_mod_dir)
        w213_ref = RealOssRailsExtraction.run({ "scenario" => "real_oss_missing_auth_guard_counterexample", "repo_dir" => repo_dir }, w213_ref_dir)
        w213_unk = RealOssRailsExtraction.run({ "scenario" => "real_oss_dynamic_metaprogramming_fail_closed", "repo_dir" => repo_dir }, w213_unk_dir)
      end
      probes["W213_real_oss_rails_extraction"] = {
        "status" => (w213_mod["status"] == "checked" &&
                     w213_mod.dig("certificate", "status") == "proved" &&
                     w213_mod["verified_commit_sha"] == RealOssRailsExtraction::PINNED_SHA &&
                     w213_mod.dig("extraction_summary", "model_files") == 9 &&
                     w213_mod.dig("extraction_summary", "controller_files") == 5 &&
                     w213_ref["status"] == "refuted" &&
                     w213_ref.dig("certificate", "status") == "proved" &&
                     w213_unk["status"] == "unknown" &&
                     w213_unk.dig("certificate", "status") == "proved" &&
                     w213_mod["human_understanding_evaluation"] == "not_run" &&
                     w213_mod["normative_approved"] == false) ? "verified" : "unknown",
        "upstream_repo" => w213_mod["upstream_repo"],
        "upstream_spdx_license" => w213_mod["upstream_spdx_license"],
        "model_files" => w213_mod.dig("extraction_summary", "model_files"),
        "controller_files" => w213_mod.dig("extraction_summary", "controller_files"),
        "missing_auth_counterexample" => w213_ref["status"],
        "dynamic_metaprog_fail_closed" => w213_unk["status"]
      }

      # W214 (1.4): Clean worktree hygiene + verified legacy worktree integrations
      w214_res = WorktreeHygieneAudit.audit(root: root, exclude_label_prefix: "opt1-")
      legacy_present = LEGACY_INTEGRATED_FILES.all? { |rel| File.file?(File.join(root, rel)) }
      w214_pii = scan_pii_leaks(JSON.generate(w214_res))
      probes["W214_worktree_hygiene_and_legacy_integration"] = {
        "status" => (w214_res["status"] == "audited" &&
                     w214_res["non_destructive"] == true &&
                     w214_res["user_paths_redacted"] == true &&
                     w214_res.dig("counts", "dirty_wip_preserve") == 0 &&
                     w214_res.dig("counts", "unmerged_ahead_preserve") == 0 &&
                     legacy_present &&
                     w214_pii.empty?) ? "verified" : "unknown",
        "total_worktrees" => w214_res["total_worktrees"],
        "legacy_files_present" => legacy_present,
        "counts" => w214_res["counts"]
      }

      # W215 (1.5): 30-instruction direct CRuby 3.4.13 DEFINE_INSN (`insns.def`) parser
      w215_ok_dir = File.join(output_dir, "probe_w215_ok")
      w215_ref_dir = File.join(output_dir, "probe_w215_ref")
      w215_unk_dir = File.join(output_dir, "probe_w215_unk")
      [w215_ok_dir, w215_ref_dir, w215_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w215_ok = CrubyInsnsDef30.analyze({ "scenario" => "all_thirty_insns_def_verified" }, w215_ok_dir)
      w215_ref = CrubyInsnsDef30.analyze({ "scenario" => "zero_division_or_underflow_counterexample" }, w215_ref_dir)
      w215_unk = CrubyInsnsDef30.analyze({ "scenario" => "unmodeled_c_macro_or_opcode_fail_closed" }, w215_unk_dir)
      probes["W215_cruby_insns_def_30"] = {
        "status" => (w215_ok["status"] == "checked" &&
                     w215_ok.dig("certificate", "status") == "proved" &&
                     w215_ok["parsed_count"].to_i == 30 &&
                     w215_ref["status"] == "refuted" &&
                     w215_ref.dig("certificate", "status") == "proved" &&
                     w215_unk["status"] == "unknown" &&
                     w215_unk.dig("certificate", "status") == "proved") ? "verified" : "unknown",
        "parsed_count" => w215_ok["parsed_count"],
        "all_thirty_status" => w215_ok["status"],
        "zero_div_counterexample" => w215_ref["status"],
        "unmodeled_fail_closed" => w215_unk["status"]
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
        "audit_scope" => "opt_track1_w211_w216",
        "status" => all_ok ? "verified_bounded" : "rejected",
        "account_id_redacted" => true,
        "user_paths_redacted" => true,
        "normative_approved" => false,
        "human_understanding_evaluation" => "not_run",
        "live_mysql_server_execution" => "blocked_not_installed",
        "live_redis_server_execution" => "blocked_not_installed",
        "live_kafka_server_execution" => "blocked_not_installed",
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

      File.binwrite(File.join(output_dir, "opt_track1_audit.json"), serialized)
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
        "live_mysql_server_execution" => report["live_mysql_server_execution"],
        "live_redis_server_execution" => report["live_redis_server_execution"],
        "live_kafka_server_execution" => report["live_kafka_server_execution"],
        "whole_program_unconditional_decision" => report["whole_program_unconditional_decision"],
        "emit_files_scanned" => report.dig("lean_axiom_audit", "emit_files_scanned"),
        "lean_modules" => report.dig("lean_axiom_audit", "module_count"),
        "lean_theorems" => report.dig("lean_axiom_audit", "verified_theorems"),
        "areas_verified" => report.fetch("runtime_probes").values.count { |p| p["status"] == "verified" },
        "areas_total" => report.fetch("runtime_probes").size
      })
      report["status"] == "verified_bounded" ? 0 : 1
    end
  end
end
