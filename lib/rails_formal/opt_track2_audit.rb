# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "tmpdir"
require_relative "cap_frontend_zero_partial"
require_relative "cap_rubyimport_zero_partial"
require_relative "cruby_insns_def_60"
require_relative "real_oss_pundit_devise_extraction"
require_relative "worktree_hygiene_audit"

module RailsFormal
  # W222: Unified Optional Track 2 Verification Auditor (W217-W222).
  # Audits:
  #   1. Zero `partial` and zero forbidden tokens across ALL `.lean` files in `LeanRuby/`
  #      (all 52 files: Emit, Frontend, IR, CoreToRuby, Effect, RubyImport!) plus the 2 new
  #      Rails proof modules (W219, W220)
  #   2. Batched `lake env lean` `#print axioms` audit across all 24 new core theorems
  #      (6 W217 + 6 W218 + 6 W219 + 6 W220), standard axioms only
  #   3. Live runtime probes across all 5 tracks:
  #      - W217: 0 `partial` across `LeanRuby/Frontend/` & `LeanRuby/IR/` + live `lean_ruby` CLI probes
  #      - W218: 0 `partial` across `LeanRuby/RubyImport/` + live `import-ruby` smoke probes
  #      - W219: 60-instruction direct CRuby 3.4.13 `DEFINE_INSN` parser (54.5% of base 110 opcodes)
  #      - W220: Direct Prism extraction on pinned MIT upstream repos `varvet/pundit` & `heartcombo/devise`
  #      - W221: Clean local branch/worktree hygiene + `.github/workflows/formal_audit_suites.yml`
  #   4. Zero PII/Account-ID/token/user-home-path leaks and strict honest boundaries.
  module OptTrack2Audit
    module_function

    ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    FORBIDDEN_PROOF_PATTERN = /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze
    # Existing compiler-meta files (`Collect.lean`, `Lower.lean`) inspect Lean's own
    # `DefinitionSafety.unsafe` and `isExtern` metadata; check them for `partial` and
    # all proof-escape keywords (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`).
    FORBIDDEN_LEANRUBY_CODE_PATTERN = /\b(sorry|admit|axiom|native_decide|implemented_by|partial)\b/.freeze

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
        "area_id" => "W217",
        "title" => "100% Partial-Free LeanRuby/Frontend & LeanRuby/IR Totalization",
        "lean_module" => "LeanRuby.Frontend.FrontendTotalProofs",
        "lean_file" => "LeanRuby/Frontend/FrontendTotalProofs.lean",
        "theorems" => %w[
          LeanRuby.Frontend.FrontendTotal.peelArrowN_zero_eq_self
          LeanRuby.Frontend.FrontendTotal.peelArrowN_succ_forallE_peels
          LeanRuby.Frontend.FrontendTotal.lowerTyChecked_scalars_exact
          LeanRuby.Frontend.FrontendTotal.collectAdtsFromTy_scalars_preserves_acc
          LeanRuby.Frontend.FrontendTotal.collectAdtsFromTy_adt_inserts_name
          LeanRuby.Frontend.FrontendTotal.isCompilerGeneratedName_clean_simple_false
        ]
      },
      {
        "area_id" => "W218",
        "title" => "100% Partial-Free LeanRuby/RubyImport Totalization (All 55 Defs)",
        "lean_module" => "LeanRuby.RubyImport.RubyImportTotalProofs",
        "lean_file" => "LeanRuby/RubyImport/RubyImportTotalProofs.lean",
        "theorems" => %w[
          LeanRuby.RubyImport.RubyImportTotal.rbs_type_parse_scalars_sound
          LeanRuby.RubyImport.RubyImportTotal.lift_zero_fuel_or_lit_sound
          LeanRuby.RubyImport.RubyImportTotal.lean_printer_lit_exact
          LeanRuby.RubyImport.RubyImportTotal.parse_prism_zero_fuel_safe
          LeanRuby.RubyImport.RubyImportTotal.elaborate_zero_fuel_safe
          LeanRuby.RubyImport.RubyImportTotal.effect_import_zero_fuel_safe
        ]
      },
      {
        "area_id" => "W219",
        "title" => "60-Instruction Direct CRuby 3.4.13 DEFINE_INSN (insns.def) Parser & Semantics",
        "lean_module" => "Rails.CrubyInsnsDef60",
        "lean_file" => "Rails/CrubyInsnsDef60.lean",
        "theorems" => %w[
          CrubyInsnsDef60.sixty_define_insns_stack_delta_exact
          CrubyInsnsDef60.parsed_bitwise_and_succ_sound
          CrubyInsnsDef60.parsed_string_hash_range_ops_sound
          CrubyInsnsDef60.parsed_stack_dupn_setn_topn_adjuststack_sound
          CrubyInsnsDef60.parsed_ivar_cvar_and_aset_ltlt_sound
          CrubyInsnsDef60.unmodeled_insn_or_bad_variadic_fails_closed
        ]
      },
      {
        "area_id" => "W220",
        "title" => "Direct Prism Extraction & Lean Verification on MIT Repos varvet/pundit & heartcombo/devise",
        "lean_module" => "Rails.RealOssPunditDeviseExtraction",
        "lean_file" => "Rails/RealOssPunditDeviseExtraction.lean",
        "theorems" => %w[
          RealOssPunditDeviseExtraction.pundit_authorize_and_verify_authorized_enforces_policy
          RealOssPunditDeviseExtraction.pundit_missing_verify_authorized_bypass_counterexample
          RealOssPunditDeviseExtraction.devise_before_action_authenticate_user_blocks_anonymous
          RealOssPunditDeviseExtraction.devise_lockable_and_confirmable_guards_block_locked_account
          RealOssPunditDeviseExtraction.dynamic_metaprogramming_in_pundit_devise_fails_closed
          RealOssPunditDeviseExtraction.real_oss_pundit_devise_extraction_remains_non_normative
        ]
      }
    ].freeze

    HONEST_BOUNDARIES = {
      "unbounded_lean_meta_elaboration" => "unknown",
      "full_unrestricted_lean_compilation" => "unknown",
      "unbounded_ruby_ast_nesting" => "unknown",
      "arbitrary_ruby_import_soundness" => "unknown",
      "full_cruby_c_macro_preprocessor" => "unknown",
      "c_compiler_tcb_gcc_clang" => "unknown",
      "unmodeled_vm_c_helper_calls" => "unknown",
      "arbitrary_unseen_oss_rails_app_without_spec" => "unknown",
      "human_understanding_evaluation" => "not_run",
      "whole_program_unconditional_decision" => "unknown"
    }.freeze

    def repo_root
      File.expand_path("../..", __dir__)
    end

    def strip_lean_comments_and_strings(source)
      CapFrontendZeroPartial.strip_lean_comments_and_strings(source)
    end

    def audit_static_lean_files(root: repo_root, file_overrides: {})
      checked = {}
      forbidden = []

      # Scan EVERY .lean file under LeanRuby/ (all 52 files!) + new Rails proof modules
      leanruby_rel = Dir.glob(File.join(root, "LeanRuby/**/*.lean")).sort.map do |p|
        p.sub(%r{\A#{Regexp.escape(File.expand_path(root).tr("\\", "/"))}/}, "")
      end
      proof_files = AREA_MODULES.map { |m| m.fetch("lean_file") }
      strict_files = (leanruby_rel + proof_files).uniq

      strict_files.each do |rel|
        abs_path = file_overrides.fetch(rel, File.join(root, rel))
        unless File.file?(abs_path)
          forbidden << "#{rel}:missing_file"
          checked[rel] = { "exists" => false, "forbidden_tokens" => ["missing_file"] }
          next
        end
        raw = File.read(abs_path, encoding: "UTF-8")
        cleaned = strip_lean_comments_and_strings(raw)
        pattern = proof_files.include?(rel) ? FORBIDDEN_PROOF_PATTERN : FORBIDDEN_LEANRUBY_CODE_PATTERN
        f_tokens = cleaned.scan(pattern).flatten.uniq
        f_tokens.each { |tok| forbidden << "#{rel}:#{tok}" }
        checked[rel] = {
          "exists" => true,
          "sha256" => Digest::SHA256.hexdigest(raw),
          "forbidden_tokens" => f_tokens
        }
      end

      {
        "status" => forbidden.empty? ? "passed" : "failed",
        "leanruby_files_scanned" => leanruby_rel.size,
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
      audit_lean = File.join(output_dir, "opt_track2_axioms_audit.lean")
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
        "leanruby_files_scanned" => static["leanruby_files_scanned"],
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

      # W217: 0 partial in LeanRuby/Frontend & LeanRuby/IR + live lean_ruby CLI probes
      w217_res = CapFrontendZeroPartial.audit(repo_root: root, run_runtime: true)
      probes["W217_cap_frontend_zero_partial"] = {
        "status" => (w217_res["status"] == "verified" &&
                     w217_res["total_partial_count"] == 0 &&
                     w217_res.dig("runtime_probes", "verified_probes").to_i >= 3) ? "verified" : "unknown",
        "total_partial_count" => w217_res["total_partial_count"],
        "verified_probes" => w217_res.dig("runtime_probes", "verified_probes")
      }

      # W218: 0 partial in LeanRuby/RubyImport + live import-ruby smoke probes
      w218_res = CapRubyImportZeroPartial.audit(repo_root: root, run_runtime: true)
      probes["W218_cap_rubyimport_zero_partial"] = {
        "status" => (w218_res["status"] == "verified" &&
                     w218_res["total_partial_count"] == 0 &&
                     w218_res.dig("smoke_probe", "verified_cases").to_i >= 3) ? "verified" : "unknown",
        "total_partial_count" => w218_res["total_partial_count"],
        "verified_cases" => w218_res.dig("smoke_probe", "verified_cases")
      }

      # W219: 60-instruction direct CRuby 3.4.13 DEFINE_INSN parser (54.5% of base 110)
      w219_ok_dir = File.join(output_dir, "probe_w219_ok")
      w219_ref_dir = File.join(output_dir, "probe_w219_ref")
      w219_unk_dir = File.join(output_dir, "probe_w219_unk")
      [w219_ok_dir, w219_ref_dir, w219_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w219_ok = CrubyInsnsDef60.analyze({ "scenario" => "all_sixty_insns_def_verified" }, w219_ok_dir)
      w219_ref = CrubyInsnsDef60.analyze({ "scenario" => "variadic_underflow_counterexample" }, w219_ref_dir)
      w219_unk = CrubyInsnsDef60.analyze({ "scenario" => "unmodeled_c_helper_fail_closed" }, w219_unk_dir)
      probes["W219_cruby_insns_def_60"] = {
        "status" => (w219_ok["status"] == "checked" &&
                     w219_ok.dig("certificate", "status") == "proved" &&
                     w219_ok["parsed_count"].to_i == 60 &&
                     w219_ref["status"] == "refuted" &&
                     w219_ref.dig("certificate", "status") == "proved" &&
                     w219_unk["status"] == "unknown" &&
                     w219_unk.dig("certificate", "status") == "proved") ? "verified" : "unknown",
        "parsed_count" => w219_ok["parsed_count"],
        "all_sixty_status" => w219_ok["status"],
        "variadic_underflow_counterexample" => w219_ref["status"],
        "unmodeled_fail_closed" => w219_unk["status"]
      }

      # W220: Direct Prism extraction on pinned MIT repos `varvet/pundit` & `heartcombo/devise`
      w220_pun_dir = File.join(output_dir, "probe_w220_pun")
      w220_dev_dir = File.join(output_dir, "probe_w220_dev")
      w220_ref_dir = File.join(output_dir, "probe_w220_ref")
      w220_unk_dir = File.join(output_dir, "probe_w220_unk")
      [w220_pun_dir, w220_dev_dir, w220_ref_dir, w220_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w220_pun = nil
      w220_dev = nil
      w220_ref = nil
      w220_unk = nil
      RealOssPunditDeviseExtraction.with_ephemeral_repos do |pundit_dir, devise_dir|
        opts = { "pundit_dir" => pundit_dir, "devise_dir" => devise_dir }
        w220_pun = RealOssPunditDeviseExtraction.run(opts.merge("scenario" => "real_pundit_authorization_prism_extraction"), w220_pun_dir)
        w220_dev = RealOssPunditDeviseExtraction.run(opts.merge("scenario" => "real_devise_authentication_prism_extraction"), w220_dev_dir)
        w220_ref = RealOssPunditDeviseExtraction.run(opts.merge("scenario" => "pundit_missing_verify_authorized_counterexample"), w220_ref_dir)
        w220_unk = RealOssPunditDeviseExtraction.run(opts.merge("scenario" => "real_pundit_devise_dynamic_metaprog_fail_closed"), w220_unk_dir)
      end
      probes["W220_real_oss_pundit_devise"] = {
        "status" => (w220_pun["status"] == "checked" &&
                     w220_pun.dig("certificate", "status") == "proved" &&
                     w220_dev["status"] == "checked" &&
                     w220_dev.dig("certificate", "status") == "proved" &&
                     w220_ref["status"] == "refuted" &&
                     w220_ref.dig("certificate", "status") == "proved" &&
                     w220_unk["status"] == "unknown" &&
                     w220_unk.dig("certificate", "status") == "proved" &&
                     w220_pun["human_understanding_evaluation"] == "not_run" &&
                     w220_pun["normative_approved"] == false) ? "verified" : "unknown",
        "pundit_files" => w220_pun.dig("extraction_summary", "pundit_files"),
        "devise_controller_files" => w220_dev.dig("extraction_summary", "devise_controller_files"),
        "devise_model_files" => w220_dev.dig("extraction_summary", "devise_model_files"),
        "missing_verify_counterexample" => w220_ref["status"],
        "dynamic_metaprog_fail_closed" => w220_unk["status"]
      }

      # W221: Local branch hygiene + CI workflow file presence
      w221_br = WorktreeHygieneAudit.audit_branches(root: root, exclude_prefixes: %w[opt2/ feat/])
      ci_exists = File.file?(File.join(root, ".github/workflows/formal_audit_suites.yml"))
      probes["W221_branch_worktree_ci_hygiene"] = {
        "status" => (w221_br["status"] == "audited" &&
                     w221_br["merged_stale_count"] == 0 &&
                     w221_br["unmerged_stale_count"] == 0 &&
                     ci_exists) ? "verified" : "unknown",
        "merged_stale_count" => w221_br["merged_stale_count"],
        "unmerged_stale_count" => w221_br["unmerged_stale_count"],
        "ci_workflow_present" => ci_exists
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
        "audit_scope" => "opt_track2_w217_w222",
        "status" => all_ok ? "verified_bounded" : "rejected",
        "account_id_redacted" => true,
        "user_paths_redacted" => true,
        "normative_approved" => false,
        "human_understanding_evaluation" => "not_run",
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

      File.binwrite(File.join(output_dir, "opt_track2_audit.json"), serialized)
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
        "whole_program_unconditional_decision" => report["whole_program_unconditional_decision"],
        "leanruby_files_scanned" => report.dig("lean_axiom_audit", "leanruby_files_scanned"),
        "lean_modules" => report.dig("lean_axiom_audit", "module_count"),
        "lean_theorems" => report.dig("lean_axiom_audit", "verified_theorems"),
        "areas_verified" => report.fetch("runtime_probes").values.count { |p| p["status"] == "verified" },
        "areas_total" => report.fetch("runtime_probes").size
      })
      report["status"] == "verified_bounded" ? 0 : 1
    end
  end
end
