# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "tmpdir"
require_relative "gen05"
require_relative "cap_total_print_expr"
require_relative "open_broker_sync"
require_relative "open_raft_paxos"
require_relative "open_non_struct_matcher"
require_relative "open_sql_triggers"

module RailsFormal
  # W187: Unified Open-World Expansion & Total `LeanRuby.Emit.printExpr` Auditor (W182-W187).
  # Audits:
  #   1. Zero `partial` keywords in production `LeanRuby/Emit/Expr.lean` (comments stripped)
  #   2. Zero forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
  #      `implemented_by`, `extern`) across `Expr.lean` and all 5 new Lean proof modules
  #   3. Batched `lake env lean` `#print axioms` audit across all 34 theorems
  #      (10 W182 direct `printExpr`/`exprMentionsVar` theorems + 6 W183 + 6 W184 + 6 W185 + 6 W186)
  #   4. Live runtime probes across all 5 areas on CRuby 3.4.13, TCP+SQLite WAL+OS processes,
  #      Rails 8.0.5.2 ActiveRecord across 5 SQLite WAL shards, RSpec 3.13.6, and SQLite 2.6.0 WAL triggers
  #   5. Strict enforcement that all open-world & undecidable boundaries remain "unknown".
  module OpenWorldAudit
    module_function

    ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    FORBIDDEN_LEAN_PATTERN = /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b/.freeze
    PARTIAL_PATTERN = /\bpartial\b/.freeze

    AREA_MODULES = [
      {
        "area_id" => "W182",
        "title" => "Total LeanRuby.Emit.printExpr & exprMentionsVar",
        "lean_module" => "LeanRuby.Emit.TotalPrintExprProofs",
        "lean_file" => "LeanRuby/Emit/TotalPrintExprProofs.lean",
        "extra_checked_files" => ["LeanRuby/Emit/Expr.lean"],
        "theorems" => %w[
          LeanRuby.Emit.TotalPrintExpr.printExpr_litInt_nonneg_exact
          LeanRuby.Emit.TotalPrintExpr.printExpr_litBool_exact
          LeanRuby.Emit.TotalPrintExpr.printExpr_litStr_exact
          LeanRuby.Emit.TotalPrintExpr.printExpr_var_exact
          LeanRuby.Emit.TotalPrintExpr.printExpr_prim_binop_exact
          LeanRuby.Emit.TotalPrintExpr.printExpr_localAssign_identity_elim
          LeanRuby.Emit.TotalPrintExpr.printExpr_caseIn_bool_if_else
          LeanRuby.Emit.TotalPrintExpr.printExpr_agrees_printPureExpr
          LeanRuby.Emit.TotalPrintExpr.exprMentionsVar_var_iff
          LeanRuby.Emit.TotalPrintExpr.exprMentionsVar_localAssign_shadow
        ]
      },
      {
        "area_id" => "W183",
        "title" => "Real Durable TCP/SQLite WAL Broker & OS Child Processes",
        "lean_module" => "Rails.OpenBrokerSync",
        "lean_file" => "Rails/OpenBrokerSync.lean",
        "extra_checked_files" => [],
        "theorems" => %w[
          OpenBrokerSync.broker_crash_before_ack_redelivers
          OpenBrokerSync.broker_ack_idempotent_no_requeue
          OpenBrokerSync.broker_max_retries_routes_to_dlq
          OpenBrokerSync.broker_plus_inbox_effectively_once
          OpenBrokerSync.broker_message_conservation
          OpenBrokerSync.broker_crash_without_wal_loses_message
        ]
      },
      {
        "area_id" => "W184",
        "title" => "5-Shard Raft & Single-Decree Paxos Consensus on Rails 8 ActiveRecord",
        "lean_module" => "Rails.OpenRaftPaxos",
        "lean_file" => "Rails/OpenRaftPaxos.lean",
        "extra_checked_files" => [],
        "theorems" => %w[
          OpenRaftPaxos.quorum_intersection_five
          OpenRaftPaxos.raft_election_safety_one_leader_per_term
          OpenRaftPaxos.raft_log_matching_property
          OpenRaftPaxos.paxos_value_agreement_across_ballots
          OpenRaftPaxos.five_shard_tolerates_two_crashes
          OpenRaftPaxos.minority_split_brain_impossible
        ]
      },
      {
        "area_id" => "W185",
        "title" => "Restricted Non-Structural RSpec Matchers (Stateful/Satisfy/RespondTo/Regex/Negated)",
        "lean_module" => "Rails.OpenNonStructMatcher",
        "lean_file" => "Rails/OpenNonStructMatcher.lean",
        "extra_checked_files" => [],
        "theorems" => %w[
          OpenNonStructMatcher.stateful_matcher_not_idempotent_witness
          OpenNonStructMatcher.pure_satisfy_block_sound
          OpenNonStructMatcher.duck_typed_respond_to_sound
          OpenNonStructMatcher.regex_charclass_matcher_sound
          OpenNonStructMatcher.asymmetric_negated_matcher_diverges_from_not
          OpenNonStructMatcher.arbitrary_closure_or_monkeypatch_fails_closed
        ]
      },
      {
        "area_id" => "W186",
        "title" => "Restricted Raw SQL & SQLite WAL Triggers (Bypass Guard/Audit/Cascade/Cycle)",
        "lean_module" => "Rails.OpenSqlTriggers",
        "lean_file" => "Rails/OpenSqlTriggers.lean",
        "extra_checked_files" => [],
        "theorems" => %w[
          OpenSqlTriggers.before_insert_abort_trigger_enforces_invariant
          OpenSqlTriggers.raw_sql_bypass_caught_by_db_trigger
          OpenSqlTriggers.after_insert_audit_trigger_preserves_log_bijection
          OpenSqlTriggers.bounded_cascade_trigger_terminates
          OpenSqlTriggers.cyclic_trigger_graph_nontermination_witness
          OpenSqlTriggers.unmodeled_sql_extension_or_udf_fails_closed
        ]
      }
    ].freeze

    OPEN_WORLD_UNKNOWN_BOUNDARIES = {
      "full_arbitrary_ruby_printer_roundtrip" => "unknown",
      "full_cruby_vm_semantics_refinement" => "unknown",
      "arbitrary_host_ffi_effects" => "unknown",
      "third_party_broker_internals" => "unknown",
      "unbounded_network_partitions" => "unknown",
      "os_scheduler_fairness" => "unknown",
      "asynchronous_liveness_flp" => "unknown",
      "byzantine_fault_tolerance" => "unknown",
      "external_db_engine_internals" => "unknown",
      "power_loss_durability" => "unknown",
      "arbitrary_ruby_matcher_equivalence" => "unknown",
      "backtracking_regex_termination" => "unknown",
      "runtime_monkey_patching" => "unknown",
      "turing_complete_sql_triggers" => "unknown",
      "sqlite_c_engine_internals" => "unknown",
      "arbitrary_sql_equivalence" => "unknown",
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

    def audit_static_lean_files(root: repo_root, expr_path: nil)
      expr_file = expr_path || File.join(root, "LeanRuby/Emit/Expr.lean")
      checked = {}
      forbidden = []
      partial_hits = {}

      files = [expr_file] + AREA_MODULES.map { |m| File.join(root, m.fetch("lean_file")) }
      files.uniq.each do |abs_path|
        rel_key = abs_path == expr_file ? "LeanRuby/Emit/Expr.lean" : abs_path.sub(%r{\A#{Regexp.escape(root)}[/\\]?}, "")
        unless File.file?(abs_path)
          forbidden << "#{rel_key}:missing_file"
          checked[rel_key] = { "exists" => false, "partial_count" => -1, "forbidden_count" => 1 }
          next
        end
        raw = File.read(abs_path, encoding: "UTF-8")
        cleaned = strip_lean_comments(raw)
        p_count = cleaned.scan(PARTIAL_PATTERN).length
        f_tokens = cleaned.scan(FORBIDDEN_LEAN_PATTERN).flatten.uniq
        partial_hits[rel_key] = p_count
        f_tokens.each { |tok| forbidden << "#{rel_key}:#{tok}" }
        checked[rel_key] = {
          "exists" => true,
          "sha256" => Digest::SHA256.hexdigest(raw),
          "partial_count" => p_count,
          "forbidden_tokens" => f_tokens
        }
      end

      expr_partials = partial_hits.fetch("LeanRuby/Emit/Expr.lean", -1)
      total_partials = partial_hits.values.sum
      {
        "status" => (forbidden.empty? && expr_partials == 0 && total_partials == 0) ? "passed" : "failed",
        "expr_lean_partial_count" => expr_partials,
        "total_partial_count" => total_partials,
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

    def audit_lean_axioms(output_dir, root: repo_root, expr_path: nil)
      static = audit_static_lean_files(root: root, expr_path: expr_path)
      all_theorems = AREA_MODULES.flat_map { |m| m.fetch("theorems") }

      lines = AREA_MODULES.map { |m| "import #{m.fetch('lean_module')}" }
      lines << ""
      all_theorems.each { |thm| lines << "#print axioms #{thm}" }
      audit_lean = File.join(output_dir, "open_world_axioms_audit.lean")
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
        "expr_lean_partial_count" => static["expr_lean_partial_count"],
        "forbidden_tokens" => static["forbidden_tokens"],
        "missing_theorems" => missing,
        "nonstandard_axioms" => nonstandard,
        "static_files" => static["files"],
        "theorems" => theorem_results
      }
    end

    def run_runtime_probes(output_dir, root: repo_root)
      probes = {}

      # W182: Totalized LeanRuby.Emit.printExpr live CRuby 3.4.13 differential probes
      w182_res = CapTotalPrintExpr.audit(repo_root: root, run_runtime: true)
      probes["W182_total_print_expr"] = {
        "status" => (w182_res["status"] == "verified" &&
                     w182_res["partial_count_in_expr_lean"] == 0 &&
                     w182_res.dig("unknown_boundaries", "full_arbitrary_ruby_printer_roundtrip") == "unknown") ? "verified" : "unknown",
        "partial_count_in_expr_lean" => w182_res["partial_count_in_expr_lean"],
        "runtime_checks_count" => Array(w182_res["runtime_checks"]).size,
        "unknown_boundaries" => w182_res["unknown_boundaries"]
      }

      # W183: Real TCP loopback + SQLite WAL broker + OS child processes (crash redelivery + volatile loss counterexample)
      w183_ok_dir = File.join(output_dir, "probe_w183_ok")
      w183_loss_dir = File.join(output_dir, "probe_w183_loss")
      FileUtils.mkdir_p(w183_ok_dir)
      FileUtils.mkdir_p(w183_loss_dir)
      w183_ok = OpenBrokerSync.new({
        "scenario" => "broker_crash_redelivery_effectively_once",
        "message_id" => 11,
        "max_retries" => 2,
        "lease_ms" => 80
      }).run(w183_ok_dir)
      w183_loss = OpenBrokerSync.new({
        "scenario" => "volatile_broker_crash_loss",
        "message_id" => 99
      }).run(w183_loss_dir)
      probes["W183_open_broker_sync"] = {
        "status" => (w183_ok["status"] == "checked" &&
                     w183_ok.dig("certificate", "status") == "proved" &&
                     w183_ok["effects_applied"] == 1 &&
                     w183_ok["consumer1_exit_code"] == 85 &&
                     w183_loss["status"] == "refuted" &&
                     w183_loss.dig("certificate", "status") == "proved" &&
                     w183_ok["third_party_broker_internals"] == "unknown") ? "verified" : "unknown",
        "effectively_once_status" => w183_ok["status"],
        "tcp_port" => w183_ok["tcp_port"],
        "consumer1_exit_code" => w183_ok["consumer1_exit_code"],
        "volatile_loss_counterexample" => w183_loss["status"],
        "third_party_broker_internals" => w183_ok["third_party_broker_internals"]
      }

      # W184: 5-shard Raft & Paxos consensus on Rails 8 ActiveRecord across 5 independent SQLite WAL DBs
      w184_raft_dir = File.join(output_dir, "probe_w184_raft")
      w184_paxos_dir = File.join(output_dir, "probe_w184_paxos")
      w184_split_dir = File.join(output_dir, "probe_w184_split")
      [w184_raft_dir, w184_paxos_dir, w184_split_dir].each { |d| FileUtils.mkdir_p(d) }
      w184_raft = OpenRaftPaxos.new({ "scenario" => "raft_two_shard_crash_survival" }).run(w184_raft_dir)
      w184_paxos = OpenRaftPaxos.new({ "scenario" => "paxos_higher_ballot_preserves_chosen" }).run(w184_paxos_dir)
      w184_split = OpenRaftPaxos.new({ "scenario" => "unsafe_two_of_five_split_brain" }).run(w184_split_dir)
      probes["W184_open_raft_paxos"] = {
        "status" => (w184_raft["status"] == "checked" &&
                     w184_raft.dig("certificate", "status") == "proved" &&
                     w184_raft["shard_count"] == 5 &&
                     w184_raft["wal_enabled"] == true &&
                     w184_paxos["status"] == "checked" &&
                     w184_paxos.dig("certificate", "status") == "proved" &&
                     w184_split["status"] == "violated" &&
                     w184_split.dig("certificate", "status") == "proved" &&
                     w184_raft["asynchronous_liveness_flp"] == "unknown" &&
                     w184_raft["byzantine_fault_tolerance"] == "unknown") ? "verified" : "unknown",
        "raft_crash_survival" => w184_raft["status"],
        "paxos_agreement" => w184_paxos["status"],
        "unsafe_split_brain_counterexample" => w184_split["status"],
        "shard_count" => w184_raft["shard_count"],
        "asynchronous_liveness_flp" => w184_raft["asynchronous_liveness_flp"],
        "byzantine_fault_tolerance" => w184_raft["byzantine_fault_tolerance"]
      }

      # W185: Restricted non-structural RSpec matchers + fail-closed arbitrary Ruby matcher
      w185_state_dir = File.join(output_dir, "probe_w185_stateful")
      w185_asym_dir = File.join(output_dir, "probe_w185_asym")
      w185_unk_dir = File.join(output_dir, "probe_w185_unknown")
      [w185_state_dir, w185_asym_dir, w185_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w185_state = OpenNonStructMatcher.evaluate({ "scenario" => "stateful_counter_non_idempotent" }, w185_state_dir)
      w185_asym = OpenNonStructMatcher.evaluate({ "scenario" => "asymmetric_negated_matcher" }, w185_asym_dir)
      w185_unk = OpenNonStructMatcher.evaluate({ "scenario" => "unmodeled_arbitrary_ruby_matcher" }, w185_unk_dir)
      probes["W185_open_non_struct_matcher"] = {
        "status" => (w185_state["status"] == "checked" &&
                     w185_state.dig("certificate", "status") == "proved" &&
                     w185_asym["status"] == "checked" &&
                     w185_asym.dig("certificate", "status") == "proved" &&
                     w185_unk["status"] == "unknown" &&
                     w185_state["arbitrary_ruby_matcher_equivalence"] == "unknown") ? "verified" : "unknown",
        "stateful_witness" => w185_state["status"],
        "asymmetric_negated_witness" => w185_asym["status"],
        "unmodeled_arbitrary_fail_closed" => w185_unk["status"],
        "arbitrary_ruby_matcher_equivalence" => w185_state["arbitrary_ruby_matcher_equivalence"]
      }

      # W186: Restricted SQLite WAL triggers + raw-SQL bypass guard + cyclic nontermination + UDF fail-closed
      w186_guard_dir = File.join(output_dir, "probe_w186_guard")
      w186_cycle_dir = File.join(output_dir, "probe_w186_cycle")
      w186_udf_dir = File.join(output_dir, "probe_w186_udf")
      [w186_guard_dir, w186_cycle_dir, w186_udf_dir].each { |d| FileUtils.mkdir_p(d) }
      w186_guard = OpenSqlTriggers.analyze({ "scenario" => "before_insert_raw_sql_bypass_guard" }, w186_guard_dir)
      w186_cycle = OpenSqlTriggers.analyze({ "scenario" => "cyclic_recursive_trigger_refuted" }, w186_cycle_dir)
      w186_udf = OpenSqlTriggers.analyze({ "scenario" => "unmodeled_sql_udf" }, w186_udf_dir)
      probes["W186_open_sql_triggers"] = {
        "status" => (w186_guard["status"] == "checked_proved" &&
                     w186_guard.dig("certificate", "status") == "proved" &&
                     w186_guard["raw_sql_insert_rejected"] == true &&
                     w186_cycle["status"] == "refuted" &&
                     w186_cycle.dig("certificate", "status") == "proved" &&
                     w186_udf["status"] == "unknown" &&
                     w186_udf.dig("certificate", "status") == "proved" &&
                     w186_guard["turing_complete_sql_triggers"] == "unknown") ? "verified" : "unknown",
        "raw_sql_bypass_guard" => w186_guard["status"],
        "cyclic_nontermination_witness" => w186_cycle["status"],
        "unmodeled_udf_fail_closed" => w186_udf["status"],
        "turing_complete_sql_triggers" => w186_guard["turing_complete_sql_triggers"]
      }

      probes
    end

    def run_audit(output_dir, root: repo_root, expr_path: nil, run_runtime: true)
      FileUtils.mkdir_p(output_dir)
      lean_audit = audit_lean_axioms(output_dir, root: root, expr_path: expr_path)
      runtime_probes = run_runtime ? run_runtime_probes(output_dir, root: root) : {}

      runtime_ok = !run_runtime || (runtime_probes.size == 5 &&
                                    runtime_probes.values.all? { |p| p["status"] == "verified" })
      all_ok = lean_audit["status"] == "proved" && runtime_ok

      report = {
        "schema_version" => 1,
        "audit_scope" => "total_print_expr_and_open_world_expansion_w182_w187",
        "status" => all_ok ? "verified_bounded" : "rejected",
        "expr_lean_partial_count" => lean_audit["expr_lean_partial_count"],
        "whole_program_unconditional_decision" => "unknown",
        "runtime" => RUBY_DESCRIPTION,
        "lean_axiom_audit" => lean_audit,
        "runtime_probes" => runtime_probes,
        "areas" => AREA_MODULES,
        "open_world_unknown_boundaries" => OPEN_WORLD_UNKNOWN_BOUNDARIES.dup
      }
      File.binwrite(File.join(output_dir, "open_world_audit.json"), JSON.pretty_generate(report))
      report
    end

    def cli(argv)
      return 2 unless argv.length == 1

      output_dir = argv[0]
      report = run_audit(output_dir)
      puts JSON.generate({
        "status" => report["status"],
        "expr_lean_partial_count" => report["expr_lean_partial_count"],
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
