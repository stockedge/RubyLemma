# frozen_string_literal: true
require "digest"
require "fileutils"
require "json"
require "open3"
require_relative "gen_matcher_chain"
require_relative "gen_matcher_capture"
require_relative "gen_matcher_recursive"
require_relative "gen_matcher_mutual"
require_relative "gen_eval_else_ensure"
require_relative "gen_eval_nested_exception"
require_relative "gen_eval_metaprog"
require_relative "gen_eval_instance_hier"
require_relative "gen_sync"
require_relative "gen_pool_fence"
require_relative "gen_ractor_composite"
require_relative "gen_outbox_wfg"
require_relative "gen_multi_db"
require_relative "gen_three_shard_2pc"
require_relative "gen_multi_db_rails"
require_relative "gen_multi_db_quorum"
require_relative "gen_opcode_ext"
require_relative "gen_opcode_deep"
require_relative "gen_opcode_struct"
require_relative "gen_opcode_full_base"
require_relative "gen_opcode_trace_bisim"

module RailsFormal
  # W86 / W93: Unified Five-Pillar Master Auditor aggregating W71-W92 across:
  #   1. Arbitrary Ruby custom matchers
  #   2. eval and unexecuted dynamic code
  #   3. Shared memory, deadlocks, and delivery guarantees
  #   4. Multi-DB consistency
  #   5. All 220 CRuby 3.4.13 opcodes (110 base + 110 trace_* bisimulation)
  #      and source-to-bytecode correctness
  #
  # Strictly separates proved bounded/closed-world models from mathematically
  # undecidable / physically unprovable boundaries and remaining open-world gaps.
  module GenFivePillarsAudit
    module_function

    ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    FORBIDDEN_LEAN_PATTERN = /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b/.freeze

    PILLAR_MODULES = {
      "pillar_1_custom_matchers" => [
        {
          "work_id" => "W71", "lean_module" => "Rails.GenMatcherChain",
          "lean_file" => "Rails/GenMatcherChain.lean",
          "theorems" => %w[
            GenMatcherChain.lowerExpr_sound
            GenMatcherChain.lowerPred_sound
            GenMatcherChain.unset_ivar_fails_closed
            GenMatcherChain.chain_override_last_wins
            GenMatcherChain.chain_disjoint_preserves
            GenMatcherChain.matcher_pipeline_sound
          ]
        },
        {
          "work_id" => "W76", "lean_module" => "Rails.GenMatcherCapture",
          "lean_file" => "Rails/GenMatcherCapture.lean",
          "theorems" => %w[
            GenMatcherCapture.capture_ivar_disjoint_sound
            GenMatcherCapture.multi_arg_chain_order_sound
            GenMatcherCapture.conditional_init_total_sound
            GenMatcherCapture.partial_branch_init_unset_exists
            GenMatcherCapture.conjunction_matcher_sound
          ]
        },
        {
          "work_id" => "W81", "lean_module" => "Rails.GenMatcherRecursive",
          "lean_file" => "Rails/GenMatcherRecursive.lean",
          "theorems" => %w[
            GenMatcherRecursive.sumDown_closed_form
            GenMatcherRecursive.decreasing_rec_terminates
            GenMatcherRecursive.non_decreasing_rec_diverges
            GenMatcherRecursive.compound_matcher_de_morgan
            GenMatcherRecursive.pure_failure_message_noninterference
          ]
        },
        {
          "work_id" => "W87", "lean_module" => "Rails.GenMatcherMutual",
          "lean_file" => "Rails/GenMatcherMutual.lean",
          "theorems" => %w[
            GenMatcherMutual.mutual_rec_terminates
            GenMatcherMutual.non_decreasing_mutual_diverges
            GenMatcherMutual.compound_and_or_distributive
            GenMatcherMutual.compound_negation_involutive
            GenMatcherMutual.description_hook_noninterference
            GenMatcherMutual.no_total_halting_decider_for_matchers
          ]
        }
      ],
      "pillar_2_eval_dynamic_code" => [
        {
          "work_id" => "W72", "lean_module" => "Rails.GenEvalElseEnsure",
          "lean_file" => "Rails/GenEvalElseEnsure.lean",
          "theorems" => %w[
            GenEvalElseEnsure.zeroExactly
            GenEvalElseEnsure.preserve
            GenEvalElseEnsure.elseOnlyOnNormal
            GenEvalElseEnsure.elseExceptionNotRescued
            GenEvalElseEnsure.rescueSkipsElse
            GenEvalElseEnsure.ensureOverridesAll
            GenEvalElseEnsure.correspondence
          ]
        },
        {
          "work_id" => "W77", "lean_module" => "Rails.GenEvalNestedException",
          "lean_file" => "Rails/GenEvalNestedException.lean",
          "theorems" => %w[
            GenEvalNestedException.emit_preserve
            GenEvalNestedException.eval_inner_zero_caught_by_outer_rescue
            GenEvalNestedException.eval_inner_uncaught_propagates
            GenEvalNestedException.eval_outer_else_runs_only_when_eval_normal
            GenEvalNestedException.eval_outer_ensure_overrides_inner_and_rescue
            GenEvalNestedException.selected_candidate_nested_correspondence
          ]
        },
        {
          "work_id" => "W82", "lean_module" => "Rails.GenEvalMetaprog",
          "lean_file" => "Rails/GenEvalMetaprog.lean",
          "theorems" => %w[
            GenEvalMetaprog.string_class_eval_uses_target_const
            GenEvalMetaprog.string_class_eval_falls_back_to_parent
            GenEvalMetaprog.block_class_eval_uses_lexical_const
            GenEvalMetaprog.string_vs_block_scope_divergence_exists
            GenEvalMetaprog.rescue_var_message_noninterference
            GenEvalMetaprog.class_eval_method_correspondence
          ]
        },
        {
          "work_id" => "W88", "lean_module" => "Rails.GenEvalInstanceHier",
          "lean_file" => "Rails/GenEvalInstanceHier.lean",
          "theorems" => %w[
            GenEvalInstanceHier.instance_eval_string_reads_receiver_ivar
            GenEvalInstanceHier.instance_eval_block_captures_outer_local
            GenEvalInstanceHier.binding_eval_reads_captured_local
            GenEvalInstanceHier.subclass_caught_by_superclass
            GenEvalInstanceHier.specific_rescue_precedes_superclass
            GenEvalInstanceHier.shadowed_rescue_clause_unreachable
          ]
        }
      ],
      "pillar_3_shared_memory_deadlock_delivery" => [
        {
          "work_id" => "W73", "lean_module" => "Rails.GenSync",
          "lean_file" => "Rails/GenSync.lean",
          "theorems" => %w[
            GenSync.lost_wakeup_deadlock_reachable
            GenSync.guarded_condvar_no_lost_wakeup
            GenSync.rwlock_upgrade_deadlock_reachable
            GenSync.rwlock_exclusive_no_concurrent_write
            GenSync.persistent_dedup_at_most_once
            GenSync.evicted_dedup_allows_duplicate
          ]
        },
        {
          "work_id" => "W78", "lean_module" => "Rails.GenPoolFence",
          "lean_file" => "Rails/GenPoolFence.lean",
          "theorems" => %w[
            GenPoolFence.pool_exhaustion_deadlock_reachable
            GenPoolFence.pool_capacity_sufficient_no_deadlock
            GenPoolFence.pool_conservation_invariant
            GenPoolFence.unfenced_stale_worker_overwrites
            GenPoolFence.fenced_storage_rejects_stale_write
            GenPoolFence.fenced_sequence_monotonic
          ]
        },
        {
          "work_id" => "W83", "lean_module" => "Rails.GenRactorComposite",
          "lean_file" => "Rails/GenRactorComposite.lean",
          "theorems" => %w[
            GenRactorComposite.ractor_no_shared_mutable_alias
            GenRactorComposite.composite_pool_mutex_deadlock_reachable
            GenRactorComposite.composite_ordered_no_deadlock
            GenRactorComposite.dlq_message_conservation
            GenRactorComposite.dlq_exhausted_moves_to_dlq
          ]
        },
        {
          "work_id" => "W89", "lean_module" => "Rails.GenOutboxWfg",
          "lean_file" => "Rails/GenOutboxWfg.lean",
          "theorems" => %w[
            GenOutboxWfg.strict_order_acyclic_no_deadlock
            GenOutboxWfg.wfg_cycle_implies_deadlock
            GenOutboxWfg.no_outbox_crash_loses_message
            GenOutboxWfg.transactional_outbox_preserves_delivery
            GenOutboxWfg.outbox_plus_persistent_inbox_effectively_once
            GenOutboxWfg.inbox_eviction_allows_duplicate_effect
          ]
        }
      ],
      "pillar_4_multi_db_consistency" => [
        {
          "work_id" => "W74", "lean_module" => "Rails.GenMultiDb",
          "lean_file" => "Rails/GenMultiDb.lean",
          "theorems" => %w[
            GenMultiDb.naive_dual_commit_torn_state
            GenMultiDb.saga_compensation_restores_total
            GenMultiDb.saga_compensation_idempotent
            GenMultiDb.saga_intermediate_inconsistency_visible
            GenMultiDb.cross_db_write_skew_exists
            GenMultiDb.serialized_cross_db_preserves_invariant
          ]
        },
        {
          "work_id" => "W79", "lean_module" => "Rails.GenThreeShard2pc",
          "lean_file" => "Rails/GenThreeShard2pc.lean",
          "theorems" => %w[
            GenThreeShard2pc.two_pc_commit_preserves_three_shard_total
            GenThreeShard2pc.two_pc_apply_idempotent
            GenThreeShard2pc.two_pc_abort_preserves_initial_state
            GenThreeShard2pc.two_pc_prepared_uncertain_blocking
            GenThreeShard2pc.two_pc_insufficient_vote_aborts
          ]
        },
        {
          "work_id" => "W84", "lean_module" => "Rails.GenMultiDbRails",
          "lean_file" => "Rails/GenMultiDbRails.lean",
          "theorems" => %w[
            GenMultiDbRails.three_pc_no_partition_precommit_safe
            GenMultiDbRails.three_pc_no_partition_waiting_abort_safe
            GenMultiDbRails.three_pc_partition_split_brain_exists
            GenMultiDbRails.ar_rollback_restores_shard
            GenMultiDbRails.ar_balanced_dual_commit_preserves_total
          ]
        },
        {
          "work_id" => "W90", "lean_module" => "Rails.GenMultiDbQuorum",
          "lean_file" => "Rails/GenMultiDbQuorum.lean",
          "theorems" => %w[
            GenMultiDbQuorum.quorum_intersection_three
            GenMultiDbQuorum.quorum_intersection_general
            GenMultiDbQuorum.majority_quorum_read_sees_latest_write
            GenMultiDbQuorum.single_shard_crash_tolerated
            GenMultiDbQuorum.minority_partition_unavailable_no_split_brain
            GenMultiDbQuorum.non_quorum_write_loses_linearizability
          ]
        }
      ],
      "pillar_5_cruby_opcodes_translation" => [
        {
          "work_id" => "W75", "lean_module" => "Rails.GenOpcodeExt",
          "lean_file" => "Rails/GenOpcodeExt.lean",
          "theorems" => %w[
            GenOpcodeExt.safeNav_preserves
            GenOpcodeExt.optAryFreeze_preserves
            GenOpcodeExt.hashLiteral_preserves
            GenOpcodeExt.optReverse_multiAssign_preserves
            GenOpcodeExt.expandArray_preserves
            GenOpcodeExt.nop_preserves
            GenOpcodeExt.call_metadata_rejects_bad_flag
          ]
        },
        {
          "work_id" => "W80", "lean_module" => "Rails.GenOpcodeDeep",
          "lean_file" => "Rails/GenOpcodeDeep.lean",
          "theorems" => %w[
            GenOpcodeDeep.deep_local_write_preserves
            GenOpcodeDeep.wc1_write_preserves
            GenOpcodeDeep.dupn_opt_aset_compound_preserves
            GenOpcodeDeep.setn_opt_aset_preserves
            GenOpcodeDeep.opt_aset_with_preserves
            GenOpcodeDeep.checkkeyword_default_preserves
            GenOpcodeDeep.rejects_bad_flag_or_oob_level
          ]
        },
        {
          "work_id" => "W85", "lean_module" => "Rails.GenOpcodeStruct",
          "lean_file" => "Rails/GenOpcodeStruct.lean",
          "theorems" => %w[
            GenOpcodeStruct.invokeblock_preserves
            GenOpcodeStruct.blockparam_proxy_and_default_preserves
            GenOpcodeStruct.throw_break_exits_send_block
            GenOpcodeStruct.intern_and_regex_match_preserves
            GenOpcodeStruct.checkmatch_and_pattern_checktype_adjuststack_preserves
            GenOpcodeStruct.sendforward_and_kwsplat_preserves
            GenOpcodeStruct.struct_rejects_bad_flag
          ]
        },
        {
          "work_id" => "W91", "lean_module" => "Rails.GenOpcodeFullBase",
          "lean_file" => "Rails/GenOpcodeFullBase.lean",
          "theorems" => %w[
            GenOpcodeFullBase.concatarray_and_splatkw_preserves
            GenOpcodeFullBase.globals_and_special_preserves
            GenOpcodeFullBase.cvars_and_consts_preserves
            GenOpcodeFullBase.defined_and_once_preserves
            GenOpcodeFullBase.define_class_and_methods_preserves
            GenOpcodeFullBase.super_and_builtin_preserves
            GenOpcodeFullBase.closed_world_rejects_open_redefinition
          ]
        },
        {
          "work_id" => "W92", "lean_module" => "Rails.GenOpcodeTraceBisim",
          "lean_file" => "Rails/GenOpcodeTraceBisim.lean",
          "theorems" => %w[
            GenOpcodeTraceBisim.trace_bijection_110_to_110
            GenOpcodeTraceBisim.trace_nop_hook_step_bisimulation
            GenOpcodeTraceBisim.trace_program_preserves_base_semantics
            GenOpcodeTraceBisim.active_tracepoint_mutation_breaks_bisimulation
            GenOpcodeTraceBisim.active_tracepoint_raise_breaks_bisimulation
            GenOpcodeTraceBisim.trace_bisimulation_closed_under_composition
          ]
        }
      ]
    }.freeze

    UNDECIDABLE_OR_IMPOSSIBLE = {
      "whole_program_unconditional_decision" => "unknown",
      "arbitrary_ruby_halting_and_equivalence" => "unknown",
      "arbitrary_matcher_dynamic_dispatch" => "unknown",
      "external_input_eval_completeness_and_reachability" => "unknown",
      "unbounded_threads_and_os_scheduler_fairness" => "unknown",
      "unconditional_exactly_once_without_persistent_dedup_or_fairness" => "unknown",
      "non_blocking_atomic_commit_under_network_partition_and_coordinator_crash" => "unknown",
      "external_db_engine_c_implementation_and_power_loss_durability" => "unknown",
      "whole_cruby_c_compiler_and_vm_correctness" => "unknown",
      "arbitrary_tracepoint_hooks_and_open_world_c_extensions" => "unknown",
      "tcb_prism_parser_and_iseq_serializer" => "unknown"
    }.freeze

    UNSUPPORTED_OPEN_WORLD_GAPS = {
      "pillar_1_non_structural_or_dynamic_dispatch_matchers" => "unknown",
      "pillar_2_arbitrary_dynamic_eval_strings_and_opaque_exception_messages" => "unknown",
      "pillar_3_unbounded_dynamic_ractor_and_external_broker_topologies" => "unknown",
      "pillar_4_arbitrary_raw_sql_triggers_and_byzantine_fault_tolerance" => "unknown",
      "pillar_5_open_world_monkey_patching_and_c_extension_builtins" => "unknown"
    }.freeze

    def repo_root
      File.expand_path("../..", __dir__)
    end

    def all_modules
      PILLAR_MODULES.values.flatten
    end

    def audit_lean_axioms(output_dir, root: repo_root)
      forbidden_hits = []
      imports = []
      theorems = []
      all_modules.each do |entry|
        full_path = File.join(root, entry.fetch("lean_file"))
        return {"status" => "blocked", "reason" => "missing_lean_file:#{entry['lean_file']}"} unless File.file?(full_path)
        src = File.read(full_path, encoding: "UTF-8")
        src.each_line.with_index(1) do |line, lineno|
          next if line.lstrip.start_with?("--")
          if line.match?(FORBIDDEN_LEAN_PATTERN)
            forbidden_hits << "#{entry['lean_file']}:#{lineno}:#{line.strip}"
          end
        end
        imports << "import #{entry.fetch('lean_module')}"
        theorems.concat(entry.fetch("theorems"))
      end

      return {"status" => "refuted", "reason" => "forbidden_lean_token", "hits" => forbidden_hits} unless forbidden_hits.empty?

      audit_source = (imports + [""] + theorems.map { |t| "#print axioms #{t}" } + [""]).join("\n")
      audit_file = File.join(output_dir, "five_pillars_axioms.lean")
      File.binwrite(audit_file, audit_source)

      stdout, stderr, status = Open3.capture3("lake", "env", "lean", audit_file, chdir: root)
      return {"status" => "unknown", "reason" => "lean_axiom_check_failed", "stderr" => stderr[0, 1500]} unless status.success?

      axioms_by_theorem = {}
      missing = []
      unapproved = {}
      theorems.each do |name|
        parsed = Gen05.parse_axioms(stdout, name)
        if parsed.nil?
          missing << name
        else
          axioms_by_theorem[name] = parsed
          bad = parsed - ALLOWED_AXIOMS
          unapproved[name] = bad unless bad.empty?
        end
      end

      ok = missing.empty? && unapproved.empty? && axioms_by_theorem.size == theorems.size
      {
        "status" => ok ? "proved" : "unknown",
        "module_count" => all_modules.size,
        "theorem_count" => theorems.size,
        "verified_theorems" => axioms_by_theorem.size,
        "forbidden_hits" => forbidden_hits,
        "missing_theorems" => missing,
        "unapproved_axioms" => unapproved,
        "allowed_axioms" => ALLOWED_AXIOMS,
        "audit_file" => File.basename(audit_file),
        "audit_sha256" => Digest::SHA256.hexdigest(audit_source)
      }
    rescue Errno::ENOENT => e
      {"status" => "blocked", "reason" => e.message}
    end

    def run_runtime_probes(output_dir)
      probes = {}

      # Pillar 1: mutual recursion matcher + pure description + fail-closed non-decreasing negative
      p1_dir = File.join(output_dir, "probe_p1")
      FileUtils.mkdir_p(p1_dir)
      p1_pos = GenMatcherMutual.analyze(<<~'RUBY', path: "p1_pos.rb", dir: File.join(p1_dir, "pos"))
        class EvenOddProbe
          def initialize(limit)
            @limit = limit
          end
          def even_m(n)
            return true if n <= 0
            odd_m(n - 1)
          end
          def odd_m(n)
            return false if n <= 0
            even_m(n - 1)
          end
          def matches?(actual)
            even_m(actual)
          end
          def description
            "even parity with limit #{@limit}"
          end
        end
      RUBY
      p1_neg = GenMatcherMutual.analyze(<<~'RUBY', path: "p1_neg.rb", dir: File.join(p1_dir, "neg"))
        class BadMutualProbe
          def initialize(limit)
            @limit = limit
          end
          def even_m(n)
            return true if n <= 0
            odd_m(n + 1)
          end
          def odd_m(n)
            return false if n <= 0
            even_m(n - 1)
          end
          def matches?(actual)
            even_m(actual)
          end
        end
      RUBY
      p1_pos_status = p1_pos.dig("matchers", 0, "status")
      p1_neg_status = p1_neg.dig("matchers", 0, "status")
      probes["pillar_1_custom_matchers"] = {
        "status" => (p1_pos_status == "proved" && p1_neg_status == "unknown" &&
                     p1_pos["whole_program"] == "unknown" && p1_pos["dispatch"] == "unknown" &&
                     p1_pos["arbitrary_matcher_equivalence"] == "unknown") ? "verified" : "unknown",
        "positive" => p1_pos_status,
        "negative_fail_closed" => p1_neg_status,
        "whole_program" => p1_pos["whole_program"],
        "dispatch" => p1_pos["dispatch"]
      }

      # Pillar 2: instance_eval + multi-level rescue hierarchy + shadowed rescue inside unexecuted eval
      p2_dir = File.join(output_dir, "probe_p2")
      FileUtils.mkdir_p(p2_dir)
      p2_sites = GenEvalInstanceHier.audit(<<~'RUBY', "p2.rb", p2_dir)
        class BoxP2
          K = 100
          def initialize
            @v = 7
          end
          def run_eval
            instance_eval("@v + K")
          end
          def dead_shadow
            if false
              eval("begin; raise ZeroDivisionError; rescue StandardError; 1; rescue ZeroDivisionError; 2; end")
            end
          end
        end
      RUBY
      p2_shadow = p2_sites.find { |s| s["unexecuted_branch"] == true && s["shadowed_clauses"] == [1] }
      p2_whole = p2_sites.all? { |s| s["whole_program"] == "unknown" } ? "unknown" : "inconsistent"
      p2_unexec = p2_sites.all? { |s| s["unexecuted_branch_reachability"] == "unknown" } ? "unknown" : "inconsistent"
      probes["pillar_2_eval_dynamic_code"] = {
        "status" => (p2_sites.size >= 2 && p2_sites.all? { |s| s["status"] == "proved" } &&
                     !p2_shadow.nil? && p2_whole == "unknown" && p2_unexec == "unknown") ? "verified" : "unknown",
        "sites_proved" => p2_sites.count { |s| s["status"] == "proved" },
        "shadowed_unexecuted_detected" => !p2_shadow.nil?,
        "whole_program" => p2_whole,
        "unexecuted_branch_reachability" => p2_unexec
      }

      # Pillar 3: isolated CRuby Ractor + WFG deadlock + SQLite WAL Transactional Outbox/Inbox
      p3_ractor = GenRactorComposite.new({"kind" => "ractor_isolation"}).run(File.join(output_dir, "probe_p3_ractor"))
      p3_wfg = GenOutboxWfg.new({"kind" => "wfg_cyclic"}).run(File.join(output_dir, "probe_p3_wfg"))
      p3_outbox = GenOutboxWfg.new({"kind" => "outbox_inbox_effectively_once"}).run(File.join(output_dir, "probe_p3_outbox"))
      probes["pillar_3_shared_memory_deadlock_delivery"] = {
        "status" => (p3_ractor["status"] == "checked" && p3_ractor.dig("certificate", "status") == "proved" &&
                     p3_wfg["status"] == "refuted" && p3_wfg.dig("certificate", "status") == "proved" &&
                     p3_outbox["status"] == "checked" && p3_outbox.dig("certificate", "status") == "proved" &&
                     p3_outbox["unbounded_threads"] == "unknown") ? "verified" : "unknown",
        "ractor_isolation" => p3_ractor["status"],
        "wfg_deadlock_counterexample" => p3_wfg["status"],
        "outbox_inbox_effectively_once" => p3_outbox["status"],
        "unbounded_threads" => p3_outbox["unbounded_threads"]
      }

      # Pillar 4: real Rails 8 ActiveRecord 3-DB Quorum consensus + non-quorum stale read counterexample
      p4_quorum = GenMultiDbQuorum.new({"scenario" => "quorum_commit_and_read"}).run(File.join(output_dir, "probe_p4_quorum"))
      p4_stale = GenMultiDbQuorum.new({"scenario" => "non_quorum_stale_read"}).run(File.join(output_dir, "probe_p4_stale"))
      probes["pillar_4_multi_db_consistency"] = {
        "status" => (p4_quorum["status"] == "checked" && p4_quorum.dig("certificate", "status") == "proved" &&
                     p4_stale["status"] == "violated" && p4_stale.dig("certificate", "status") == "proved" &&
                     p4_quorum["partition_tolerant_strong_consistency"] == "unknown") ? "verified" : "unknown",
        "activerecord_3db_quorum" => p4_quorum["status"],
        "non_quorum_stale_read_counterexample" => p4_stale["status"],
        "partition_tolerant_strong_consistency" => p4_quorum["partition_tolerant_strong_consistency"]
      }

      # Pillar 5: 110/110 base opcodes + 110/110 trace_* bisimulation = 220/220 opcodes + live TracePoint probe
      tax = GenOpcodeFullBase.opcode_taxonomy
      trace_res = GenOpcodeTraceBisim.verify(File.join(output_dir, "probe_p5_trace"))
      probes["pillar_5_cruby_opcodes_translation"] = {
        "status" => (tax["status"] == "checked" && tax["verified_base_count"] == 110 &&
                     tax["expandable_pure_or_structured_unmodeled"].empty? &&
                     tax["dynamic_vm_or_runtime_unmodeled"].empty? &&
                     tax["unclassified"].empty? && tax["duplicates"].empty? &&
                     trace_res["status"] == "proved" && trace_res["covered_count"] == 220 &&
                     trace_res["whole_cruby_compiler_correctness"] == "unknown" &&
                     trace_res["arbitrary_tracepoint_hooks"] == "unknown") ? "verified" : "unknown",
        "base_opcodes_verified" => tax["verified_base_count"],
        "trace_opcodes_bisimulated" => trace_res["trace_count"],
        "total_opcodes_covered" => trace_res["covered_count"],
        "opcode_total_count" => tax["total_count"],
        "tracepoint_counterexample_observed" => trace_res.dig("tracepoint_runtime", "counterexample", "observed"),
        "whole_cruby_compiler_correctness" => trace_res["whole_cruby_compiler_correctness"],
        "arbitrary_tracepoint_hooks" => trace_res["arbitrary_tracepoint_hooks"]
      }

      probes
    end

    def run_audit(output_dir, root: repo_root)
      FileUtils.mkdir_p(output_dir)
      lean_audit = audit_lean_axioms(output_dir, root: root)
      taxonomy = GenOpcodeFullBase.opcode_taxonomy
      trace_bijection = GenOpcodeTraceBisim.opcode_bijection
      runtime_probes = run_runtime_probes(output_dir)

      all_ok = lean_audit["status"] == "proved" &&
               taxonomy["status"] == "checked" &&
               trace_bijection["status"] == "checked" &&
               runtime_probes.values.all? { |p| p["status"] == "verified" }

      report = {
        "schema_version" => 2,
        "audit_scope" => "bounded_closed_world_five_pillars_w71_w93",
        "status" => all_ok ? "verified_bounded" : "unknown",
        "whole_program_unconditional_decision" => "unknown",
        "runtime" => RUBY_DESCRIPTION,
        "lean_axiom_audit" => lean_audit,
        "cruby_opcode_taxonomy" => {
          "status" => (taxonomy["status"] == "checked" && trace_bijection["status"] == "checked") ? "checked" : "unknown",
          "total_count" => taxonomy["total_count"],
          "base_count" => taxonomy["base_count"],
          "trace_count" => taxonomy["trace_count"],
          "verified_base_count" => taxonomy["verified_base_count"],
          "bisimulated_trace_count" => trace_bijection["trace_count"],
          "verified_total_count" => trace_bijection["covered_count"],
          "expandable_unmodeled_count" => taxonomy["expandable_pure_or_structured_unmodeled"].size,
          "dynamic_vm_unmodeled_count" => taxonomy["dynamic_vm_or_runtime_unmodeled"].size,
          "unclassified" => taxonomy["unclassified"],
          "duplicates" => taxonomy["duplicates"],
          "preconditions" => [
            "closed_world_bounded_vm_state",
            "pure_or_inactive_tracepoint_hooks",
            "tcb_prism_parser_and_iseq_serializer"
          ]
        },
        "runtime_probes" => runtime_probes,
        "pillars" => PILLAR_MODULES,
        "undecidable_or_impossible_boundaries" => UNDECIDABLE_OR_IMPOSSIBLE.dup,
        "unsupported_open_world_gaps" => UNSUPPORTED_OPEN_WORLD_GAPS.dup
      }
      File.binwrite(File.join(output_dir, "five_pillars_audit.json"), JSON.pretty_generate(report))
      report
    end

    def cli(argv)
      return 2 unless argv.length == 1
      output_dir = argv[0]
      report = run_audit(output_dir)
      puts JSON.generate({
        "status" => report["status"],
        "whole_program_unconditional_decision" => report["whole_program_unconditional_decision"],
        "lean_modules" => report.dig("lean_axiom_audit", "module_count"),
        "lean_theorems" => report.dig("lean_axiom_audit", "verified_theorems"),
        "opcodes_base_verified" => report.dig("cruby_opcode_taxonomy", "verified_base_count"),
        "opcodes_trace_bisimulated" => report.dig("cruby_opcode_taxonomy", "bisimulated_trace_count"),
        "opcodes_verified_total" => report.dig("cruby_opcode_taxonomy", "verified_total_count"),
        "opcodes_total" => report.dig("cruby_opcode_taxonomy", "total_count")
      })
      report["status"] == "verified_bounded" ? 0 : 1
    end
  end
end
