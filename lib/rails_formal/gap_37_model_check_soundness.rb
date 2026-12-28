# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  # Issue #37 (GAP.37.1 / GAP.37.2): soundness of finite state-space reductions,
  # spurious vs real counterexample separation, and liveness under weak/strong
  # fairness with unfair-schedule separation.
  #
  # All models are explicit neutral finite models.  No claim is made about
  # arbitrary Rails applications or unbounded state spaces.
  module Gap37ModelCheckSoundness
    SCHEMA_VERSION = 1
    ISSUE_ID = 37
    WORK_IDS = %w[GAP.37.1 GAP.37.2].freeze
    REPORT_KIND = "rails_formal_gap_37_model_check_soundness"
    EVIDENCE_KIND = "rails_formal_gap_37_evidence"
    DEFAULT_SEED = 37
    FAIRNESS_MODES = %w[none weak strong].freeze

    module_function

    # ---- Shared canonicalization helpers -------------------------------------------

    def canonicalize(value)
      case value
      when Hash
        value.each_with_object({}) do |(key, item), memo|
          memo[key.to_s] = canonicalize(item)
        end.sort.to_h
      when Array
        value.map { |item| canonicalize(item) }
      else
        value
      end
    end

    def canonical_key(value)
      JSON.generate(canonicalize(value))
    end

    def deep_copy(value)
      Marshal.load(Marshal.dump(value))
    end

    def stringify_keys(value)
      case value
      when Hash
        value.each_with_object({}) { |(key, item), memo| memo[key.to_s] = stringify_keys(item) }
      when Array
        value.map { |item| stringify_keys(item) }
      else
        value
      end
    end

    # ---- Explicit neutral finite models --------------------------------------------

    def double_approval_model
      {
        "name" => "double_approval_conflict",
        "kind" => "safety",
        "property" => "no_double_approval",
        "initial" => { "a" => "pending", "b" => "pending" },
        "violation" => lambda do |state|
          state["a"] == "approved" && state["b"] == "approved"
        end,
        "transitions" => lambda do |state|
          list = []
          if state["a"] == "pending"
            list << { "action" => "approve_a", "to" => state.merge("a" => "approved") }
            list << { "action" => "deny_a", "to" => state.merge("a" => "denied") }
          end
          if state["b"] == "pending"
            list << { "action" => "approve_b", "to" => state.merge("b" => "approved") }
            list << { "action" => "deny_b", "to" => state.merge("b" => "denied") }
          end
          list << { "action" => "noop", "to" => state.merge }
          list
        end
      }
    end

    def asymmetric_approval_model
      double_approval_model.merge(
        "name" => "asymmetric_approval_conflict",
        "property" => "only_b_approved_while_a_pending",
        "violation" => lambda do |state|
          state["b"] == "approved" && state["a"] == "pending"
        end
      )
    end

    def single_approval_abstract_model
      {
        "name" => "single_approval_abstract_overapprox",
        "kind" => "safety",
        "property" => "no_duplicate_approval",
        "initial" => { "approvals" => 0 },
        "violation" => lambda do |state|
          state["approvals"].to_i >= 2
        end,
        "transitions" => lambda do |state|
          count = state["approvals"].to_i
          list = []
          list << { "action" => "approve", "to" => { "approvals" => count + 1 } } if count < 2
          list
        end
      }
    end

    def single_approval_concrete_model
      {
        "name" => "single_approval_concrete",
        "kind" => "safety",
        "property" => "no_duplicate_approval",
        "initial" => { "request" => "pending", "approvals" => 0 },
        "violation" => lambda do |state|
          state["approvals"].to_i >= 2
        end,
        "transitions" => lambda do |state|
          list = []
          if state["request"] == "pending"
            list << {
              "action" => "approve",
              "to" => { "request" => "approved", "approvals" => state["approvals"].to_i + 1 }
            }
          end
          list << { "action" => "noop", "to" => state.merge }
          list
        end
      }
    end

    def non_commutative_update_model
      {
        "name" => "non_commutative_concurrent_update",
        "kind" => "safety",
        "property" => "value_below_two",
        "initial" => { "value" => 0 },
        "violation" => lambda do |state|
          state["value"].to_i >= 2
        end,
        "transitions" => lambda do |state|
          value = state["value"].to_i
          list = []
          if value < 2
            list << { "action" => "increment", "to" => { "value" => value + 1 } }
            list << { "action" => "double", "to" => { "value" => value * 2 } }
          end
          list
        end
      }
    end

    def continuous_starvation_model
      {
        "name" => "continuous_starvation_scheduler",
        "kind" => "liveness",
        "property" => "eventually_served",
        "liveness_property" => "eventually pending becomes false",
        "initial" => { "pending" => true, "high_ready" => true },
        "goal" => lambda do |state|
          state["pending"] == false
        end,
        "transitions" => lambda do |state|
          list = []
          if state["pending"] == true
            list << { "action" => "serve", "to" => state.merge("pending" => false) }
            list << { "action" => "high_step", "to" => state.merge("high_ready" => true) }
          end
          list
        end
      }
    end

    def intermittent_starvation_model
      {
        "name" => "intermittent_starvation_scheduler",
        "kind" => "liveness",
        "property" => "eventually_served",
        "liveness_property" => "eventually pending becomes false",
        "initial" => { "pending" => true, "phase" => 0 },
        "goal" => lambda do |state|
          state["pending"] == false
        end,
        "transitions" => lambda do |state|
          list = []
          if state["pending"] == true
            next_phase = state["phase"].to_i == 0 ? 1 : 0
            list << { "action" => "tick", "to" => state.merge("phase" => next_phase) }
            if state["phase"].to_i == 1
              list << { "action" => "serve", "to" => state.merge("pending" => false) }
            end
          end
          list
        end
      }
    end

    # ---- Finite exploration with optional symmetry / partial-order reductions -----

    def symmetry_canonicalizer
      lambda do |state|
        swapped = { "a" => state["b"], "b" => state["a"] }
        original_key = "a=#{state['a']};b=#{state['b']}"
        swapped_key = "a=#{swapped['a']};b=#{swapped['b']}"
        swapped_key < original_key ? swapped : state.dup
      end
    end

    def reduction_label(canonicalizer, independent_pairs)
      labels = []
      labels << "symmetry" unless canonicalizer.nil?
      labels << "partial_order" unless independent_pairs.empty?
      labels.empty? ? "none" : labels.join("+")
    end

    def apply_partial_order_pruning(outgoing, independent_pairs, violation_proc, canonicalizer)
      return outgoing if independent_pairs.empty?

      actions_present = outgoing.map { |edge| edge.fetch("action").to_s }
      skip_actions = []
      independent_pairs.each do |pair|
        left = pair[0]
        right = pair[1]
        next unless actions_present.include?(left) && actions_present.include?(right)

        ordered = [left, right].sort
        skip_actions << ordered.last
      end
      return outgoing if skip_actions.empty?

      kept = outgoing.reject do |edge|
        action = edge.fetch("action").to_s
        next false unless skip_actions.include?(action)

        target = deep_copy(edge.fetch("to"))
        target = canonicalizer.call(target) unless canonicalizer.nil?
        !violation_proc.call(target)
      end
      kept.empty? ? outgoing : kept
    end

    def explore_model(model, max_depth: nil, canonicalizer: nil, independent_actions: nil, initial: nil)
      initial_state = deep_copy(initial.nil? ? model.fetch("initial") : initial)
      initial_state = canonicalizer.call(initial_state) unless canonicalizer.nil?
      violation_proc = model.fetch("violation")
      transitions_proc = model.fetch("transitions")
      independent_pairs = Array(independent_actions).map { |pair| pair.map(&:to_s) }

      visited = {}
      depth_of = {}
      initial_key = canonical_key(initial_state)
      visited[initial_key] = initial_state
      depth_of[initial_key] = 0
      queue = [[initial_state, 0, [], [initial_state]]]
      transitions_out = []
      violations = []
      frontier = []
      truncated = false
      branch_actions = {}
      explored_edge_count = 0

      if violation_proc.call(initial_state)
        violations << {
          "actions" => [],
          "states" => [canonicalize(initial_state)],
          "length" => 0,
          "final_state" => canonicalize(initial_state)
        }
      end

      until queue.empty?
        state, depth, trace_actions, trace_states = queue.shift
        if !max_depth.nil? && depth >= max_depth
          outgoing_at_bound = transitions_proc.call(deep_copy(state))
          unvisited = outgoing_at_bound.select do |edge|
            target = deep_copy(edge.fetch("to"))
            target = canonicalizer.call(target) unless canonicalizer.nil?
            !visited.key?(canonical_key(target))
          end
          unless unvisited.empty?
            truncated = true
            frontier << {
              "state" => canonicalize(state),
              "depth" => depth,
              "unexplored_actions" => unvisited.map { |edge| edge.fetch("action").to_s }.uniq.sort
            }
          end
          next
        end

        outgoing = transitions_proc.call(deep_copy(state))
        unless independent_pairs.empty?
          outgoing = apply_partial_order_pruning(outgoing, independent_pairs, violation_proc, canonicalizer)
        end
        outgoing.each do |edge|
          action = edge.fetch("action").to_s
          branch_actions[action] = true
          target = deep_copy(edge.fetch("to"))
          target = canonicalizer.call(target) unless canonicalizer.nil?
          target_key = canonical_key(target)
          explored_edge_count += 1
          transitions_out << {
            "from" => canonicalize(state),
            "action" => action,
            "to" => canonicalize(target)
          }
          next if visited.key?(target_key)

          visited[target_key] = target
          depth_of[target_key] = depth + 1
          next_actions = trace_actions + [action]
          next_states = trace_states + [deep_copy(target)]
          if violation_proc.call(target)
            violations << {
              "actions" => next_actions.dup,
              "states" => next_states.map { |item| canonicalize(item) },
              "length" => next_actions.length,
              "final_state" => canonicalize(target)
            }
          end
          queue << [target, depth + 1, next_actions, next_states]
        end
      end

      action_names = branch_actions.keys.sort
      search_bound = if max_depth.nil?
                       { "kind" => "finite_state_space_no_depth_bound", "max_depth" => nil }
                     else
                       { "kind" => "depth_bound", "max_depth" => max_depth }
                     end
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_37_exploration",
        "model" => model.fetch("name"),
        "property" => model.fetch("property"),
        "reduction" => reduction_label(canonicalizer, independent_pairs),
        "status" => truncated ? "bounded_incomplete" : "exhaustive_complete",
        "exhausted" => !truncated,
        "truncated" => truncated,
        "search_bound" => search_bound,
        "termination_reason" => truncated ? "depth_bound_reached" : "frontier_empty",
        "initial_state_count" => 1,
        "counts" => {
          "states" => visited.length,
          "transitions" => explored_edge_count,
          "branches" => action_names.length,
          "action_sequences" => violations.length,
          "frontier_states" => frontier.length
        },
        "branch_actions" => action_names,
        "reachable_states" => visited.keys.sort,
        "reachable_state_count" => visited.length,
        "max_observed_depth" => depth_of.values.max || 0,
        "transitions" => transitions_out,
        "frontier" => frontier,
        "violation_found" => !violations.empty?,
        "violation_count" => violations.length,
        "violation_trace" => violations.first,
        "violations" => violations
      }
    end

    def exploration_summary(report)
      {
        "model" => report.fetch("model"),
        "property" => report.fetch("property"),
        "reduction" => report.fetch("reduction"),
        "status" => report.fetch("status"),
        "exhausted" => report.fetch("exhausted"),
        "truncated" => report.fetch("truncated"),
        "search_bound" => report.fetch("search_bound"),
        "termination_reason" => report.fetch("termination_reason"),
        "initial_state_count" => report.fetch("initial_state_count"),
        "counts" => report.fetch("counts"),
        "reachable_state_count" => report.fetch("reachable_state_count"),
        "reachable_states" => report.fetch("reachable_states"),
        "transitions" => report.fetch("transitions"),
        "violation_found" => report.fetch("violation_found"),
        "violation_trace" => report.fetch("violation_trace"),
        "frontier" => report.fetch("frontier")
      }
    end

    # ---- Reduction soundness checks ------------------------------------------------

    def symmetry_reduction_check(model, claimed_property_symmetric: true)
      canonicalizer = symmetry_canonicalizer
      full = explore_model(model)
      reduced = explore_model(model, canonicalizer: canonicalizer)

      property_symmetric = full.fetch("reachable_states").all? do |key|
        state = JSON.parse(key)
        transformed = canonicalizer.call(deep_copy(state))
        model.fetch("violation").call(state) == model.fetch("violation").call(transformed)
      end
      canonical_full_states = full.fetch("reachable_states").map do |key|
        canonical_key(canonicalizer.call(JSON.parse(key)))
      end.uniq.sort
      normalized_reachable_preserved = canonical_full_states == reduced.fetch("reachable_states").sort
      violations_preserved = full.fetch("violation_found") == reduced.fetch("violation_found")

      reasons = []
      if claimed_property_symmetric && !property_symmetric
        reasons << "property_not_symmetric"
      end
      reasons << "violations_not_preserved" unless violations_preserved
      reasons << "normalized_reachable_states_differ" unless normalized_reachable_preserved
      accepted = reasons.empty?

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_37_symmetry_reduction_check",
        "reduction" => "symmetry",
        "model" => model.fetch("name"),
        "property" => model.fetch("property"),
        "claimed_property_symmetric" => claimed_property_symmetric,
        "property_symmetric" => property_symmetric,
        "status" => accepted ? "sound" : "unsound_rejected",
        "accepted" => accepted,
        "reasons" => reasons,
        "violations_preserved" => violations_preserved,
        "normalized_reachable_preserved" => normalized_reachable_preserved,
        "full" => exploration_summary(full),
        "reduced" => exploration_summary(reduced),
        "full_violation_trace" => full.fetch("violation_trace"),
        "reduced_violation_trace" => reduced.fetch("violation_trace")
      }
    end

    def validate_independence(model, independent_actions)
      full = explore_model(model)
      pairs = Array(independent_actions).map { |pair| pair.map(&:to_s) }
      issues = []
      full.fetch("reachable_states").each do |key|
        state = JSON.parse(key)
        outgoing = model.fetch("transitions").call(deep_copy(state))
        pairs.each do |pair|
          left = pair[0]
          right = pair[1]
          left_edges = outgoing.select { |edge| edge.fetch("action").to_s == left }
          right_edges = outgoing.select { |edge| edge.fetch("action").to_s == right }
          next if left_edges.empty? || right_edges.empty?

          left_edges.each do |left_edge|
            right_edges.each do |right_edge|
              left_target = left_edge.fetch("to")
              right_target = right_edge.fetch("to")
              after_left = model.fetch("transitions").call(deep_copy(left_target)).select do |edge|
                edge.fetch("action").to_s == right
              end
              after_right = model.fetch("transitions").call(deep_copy(right_target)).select do |edge|
                edge.fetch("action").to_s == left
              end
              results_left_right = after_left.map { |edge| canonical_key(edge.fetch("to")) }.sort
              results_right_left = after_right.map { |edge| canonical_key(edge.fetch("to")) }.sort
              next if !results_left_right.empty? && results_left_right == results_right_left

              reason = if results_left_right.empty? || results_right_left.empty?
                         "action_disabled_after_independent_step"
                       else
                         "non_commutative_independence"
                       end
              issues << {
                "pair" => [left, right],
                "state" => canonicalize(state),
                "left_then_right" => results_left_right,
                "right_then_left" => results_right_left,
                "reason" => reason
              }
            end
          end
        end
      end
      issues
    end

    def partial_order_reduction_check(model, independent_actions:)
      pairs = Array(independent_actions).map { |pair| pair.map(&:to_s) }
      full = explore_model(model)
      reduced = explore_model(model, independent_actions: pairs)
      independence_issues = validate_independence(model, pairs)
      violations_preserved = full.fetch("violation_found") == reduced.fetch("violation_found")

      reasons = []
      unless independence_issues.empty?
        reasons << "non_commutative_independence"
        independence_issues.map { |issue| issue.fetch("reason") }.uniq.each do |reason|
          reasons << reason unless reasons.include?(reason)
        end
      end
      reasons << "violations_not_preserved" unless violations_preserved
      reasons = reasons.uniq
      accepted = reasons.empty?

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_37_partial_order_reduction_check",
        "reduction" => "partial_order",
        "model" => model.fetch("name"),
        "property" => model.fetch("property"),
        "independent_actions" => pairs,
        "status" => accepted ? "sound" : "unsound_rejected",
        "accepted" => accepted,
        "reasons" => reasons,
        "independence_valid" => independence_issues.empty?,
        "independence_issues" => independence_issues,
        "violations_preserved" => violations_preserved,
        "state_count_reduced" => reduced.fetch("reachable_state_count") < full.fetch("reachable_state_count"),
        "full" => exploration_summary(full),
        "reduced" => exploration_summary(reduced)
      }
    end

    def boundary_truncation_check(model, max_depth:, claimed_complete: true)
      full = explore_model(model)
      bounded = explore_model(model, max_depth: max_depth)
      reasons = []
      if bounded.fetch("truncated")
        reasons << "truncated_exploration"
        reasons << "unexplored_frontier" unless bounded.fetch("frontier").empty?
        reasons << "claimed_complete_without_exhaustion" if claimed_complete
      end
      if full.fetch("violation_found") && !bounded.fetch("violation_found")
        reasons << "violation_missed_by_truncation"
      end
      status = if reasons.empty?
                 "sound"
               elsif bounded.fetch("truncated") && !claimed_complete
                 "bounded_incomplete"
               else
                 "unsound_rejected"
               end
      accepted = status == "sound"
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_37_boundary_truncation_check",
        "reduction" => "boundary_truncation",
        "model" => model.fetch("name"),
        "property" => model.fetch("property"),
        "max_depth" => max_depth,
        "claimed_complete" => claimed_complete,
        "status" => status,
        "accepted" => accepted,
        "reasons" => reasons,
        "all_state_guarantee_supported" => accepted && bounded.fetch("exhausted"),
        "violations_preserved" => full.fetch("violation_found") == bounded.fetch("violation_found"),
        "full" => exploration_summary(full),
        "bounded" => exploration_summary(bounded)
      }
    end

    # ---- Counterexample replay, classification, minimization, oracle binding ------

    def replay_trace(model, actions, initial: nil)
      action_list = Array(actions).map(&:to_s)
      state = deep_copy(initial.nil? ? model.fetch("initial") : initial)
      states = [canonicalize(state)]
      actions_taken = []
      action_list.each_with_index do |action, index|
        outgoing = begin
          model.fetch("transitions").call(deep_copy(state))
        rescue StandardError => error
          return {
            "status" => "undetermined",
            "reason" => "model_exception",
            "error" => "#{error.class}: #{error.message}",
            "failed_index" => index,
            "failed_action" => action,
            "states" => states,
            "actions_taken" => actions_taken
          }
        end
        matching = outgoing.select { |edge| edge.fetch("action").to_s == action }
        if matching.empty?
          return {
            "status" => "blocked",
            "reason" => "action_not_enabled",
            "failed_index" => index,
            "failed_action" => action,
            "blocked_state" => canonicalize(state),
            "states" => states,
            "actions_taken" => actions_taken,
            "enabled_actions" => outgoing.map { |edge| edge.fetch("action").to_s }.sort
          }
        end
        state = deep_copy(matching.first.fetch("to"))
        actions_taken << action
        states << canonicalize(state)
      end
      violated = begin
        model.fetch("violation").call(state)
      rescue StandardError => error
        return {
          "status" => "undetermined",
          "reason" => "property_exception",
          "error" => "#{error.class}: #{error.message}",
          "states" => states,
          "actions_taken" => actions_taken
        }
      end
      {
        "status" => "complete",
        "reason" => violated == true ? "property_violated" : "property_holds",
        "states" => states,
        "actions_taken" => actions_taken,
        "final_state" => canonicalize(state),
        "violated" => violated == true
      }
    end

    def classify_counterexample(abstract_trace:, concrete_model:, initial: nil)
      actions = if abstract_trace.is_a?(Hash)
                  abstract_trace.fetch("actions", [])
                else
                  abstract_trace
                end
      replay = replay_trace(concrete_model, actions, initial: initial)
      classification = case replay.fetch("status")
                       when "complete"
                         replay.fetch("violated") == true ? "real_counterexample" : "spurious_counterexample"
                       when "blocked"
                         "spurious_counterexample"
                       else
                         "undetermined"
                       end
      reason = if classification == "spurious_counterexample" && replay.fetch("status") == "complete"
                 "property_not_violated_in_concrete"
               else
                 replay.fetch("reason")
               end
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_37_counterexample_classification",
        "concrete_model" => concrete_model.fetch("name"),
        "concrete_property" => concrete_model.fetch("property"),
        "abstract_actions" => actions,
        "classification" => classification,
        "reason" => reason,
        "real_counterexample" => classification == "real_counterexample",
        "spurious_counterexample" => classification == "spurious_counterexample",
        "undetermined" => classification == "undetermined",
        "replay" => replay
      }
    end

    def minimize_counterexample(actions, concrete_model:, initial: nil)
      original = Array(actions).map(&:to_s)
      current = original.dup
      steps = []
      loop do
        removed = false
        current.each_index do |index|
          candidate = current.dup
          removed_action = candidate.delete_at(index)
          outcome = classify_counterexample(
            abstract_trace: candidate, concrete_model: concrete_model, initial: initial
          )
          next unless outcome.fetch("classification") == "real_counterexample"

          steps << {
            "removed_index" => index,
            "removed_action" => removed_action,
            "before" => current.dup,
            "after" => candidate.dup,
            "classification_after" => outcome.fetch("classification")
          }
          current = candidate
          removed = true
          break
        end
        break unless removed
      end
      final = classify_counterexample(
        abstract_trace: current, concrete_model: concrete_model, initial: initial
      )
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_37_counterexample_minimization",
        "concrete_model" => concrete_model.fetch("name"),
        "original_actions" => original,
        "minimized_actions" => current,
        "steps" => steps,
        "removed_count" => original.length - current.length,
        "revalidated_classification" => final.fetch("classification"),
        "revalidated_real_counterexample" => final.fetch("real_counterexample"),
        "revalidation" => final
      }
    end

    def oracle_descriptor(model:, target_code:, command:, input_spec:, environment: {})
      payload = {
        "oracle_name" => model.fetch("name"),
        "model_property" => model.fetch("property"),
        "target_code" => target_code,
        "command" => command,
        "input_spec" => input_spec,
        "environment" => environment
      }
      payload.merge(
        "digest" => Digest::SHA256.hexdigest(JSON.generate(canonicalize(payload))),
        "registered" => true
      )
    end

    def verify_oracle_descriptor(descriptor, expected_digest:, current_target_code: nil,
                                 current_command: nil, current_input_spec: nil,
                                 current_environment: nil)
      reasons = []
      reasons << "digest_mismatch" unless descriptor["digest"] == expected_digest
      if !current_target_code.nil? && descriptor["target_code"] != current_target_code
        reasons << "target_code_changed"
      end
      if !current_command.nil? && descriptor["command"] != current_command
        reasons << "command_changed"
      end
      if !current_input_spec.nil? && descriptor["input_spec"] != current_input_spec
        reasons << "input_spec_changed"
      end
      if !current_environment.nil? && descriptor["environment"] != current_environment
        reasons << "environment_changed"
      end
      {
        "status" => reasons.empty? ? "registered_oracle_verified" : "unregistered_or_changed_oracle",
        "verified" => reasons.empty?,
        "reasons" => reasons,
        "digest" => descriptor["digest"],
        "expected_digest" => expected_digest
      }
    end

    # ---- Liveness under weak / strong fairness ------------------------------------

    def build_liveness_graph(model)
      initial = deep_copy(model.fetch("initial"))
      initial_key = canonical_key(initial)
      graph = { "states" => { initial_key => initial }, "edges" => {}, "order" => [initial_key] }
      queue = [initial]
      until queue.empty?
        state = queue.shift
        key = canonical_key(state)
        edges = []
        model.fetch("transitions").call(deep_copy(state)).each do |edge|
          target = deep_copy(edge.fetch("to"))
          target_key = canonical_key(target)
          edges << {
            "action" => edge.fetch("action").to_s,
            "to_key" => target_key,
            "to_state" => canonicalize(target)
          }
          next if graph.fetch("states").key?(target_key)

          graph.fetch("states")[target_key] = target
          graph.fetch("order") << target_key
          queue << target
        end
        graph.fetch("edges")[key] = edges
      end
      graph
    end

    def cycle_signature(keys, actions)
      count = keys.length
      rotations = count.times.map do |index|
        rotated_keys = keys.rotate(index)
        rotated_actions = actions.rotate(index)
        count.times.map do |position|
          "#{rotated_keys[position]}--#{rotated_actions[position]}-->"
        end.join("|")
      end
      rotations.min
    end

    def build_cycle_record(cycle_keys, cycle_actions, graph, model)
      states = cycle_keys.map { |key| graph.fetch("states").fetch(key) }
      enabled_per_state = cycle_keys.map do |key|
        graph.fetch("edges").fetch(key, []).map { |edge| edge.fetch("action") }.uniq.sort
      end
      all_enabled = enabled_per_state.flatten.uniq.sort
      common_enabled = enabled_per_state.reduce { |memo, list| memo & list } || []
      common_enabled = common_enabled.sort
      taken = cycle_actions.uniq.sort
      weak_violations = common_enabled - taken
      strong_violations = all_enabled - taken
      {
        "states" => states.map { |state| canonicalize(state) },
        "actions" => cycle_actions.dup,
        "trace" => {
          "states" => states.map { |state| canonicalize(state) },
          "actions" => cycle_actions.dup
        },
        "length" => cycle_keys.length,
        "enabled_per_state" => enabled_per_state,
        "enabled_continuously" => common_enabled,
        "enabled_infinitely_often" => all_enabled,
        "taken_actions" => taken,
        "weak_fairness_violations" => weak_violations,
        "strong_fairness_violations" => strong_violations,
        "weakly_fair" => weak_violations.empty?,
        "strongly_fair" => strong_violations.empty?,
        "goal_avoided" => model.fetch("goal").call(states.first) == false
      }
    end

    def find_liveness_cycles(model)
      graph = build_liveness_graph(model)
      goal_proc = model.fetch("goal")
      initial_key = canonical_key(model.fetch("initial"))
      bad_keys = graph.fetch("order").select do |key|
        !goal_proc.call(graph.fetch("states").fetch(key))
      end
      unless bad_keys.include?(initial_key)
        return { "graph" => graph, "cycles" => [], "bad_states" => [] }
      end

      reachable = []
      queue = [initial_key]
      seen = { initial_key => true }
      until queue.empty?
        current = queue.shift
        reachable << current
        graph.fetch("edges").fetch(current, []).each do |edge|
          nxt = edge.fetch("to_key")
          next unless bad_keys.include?(nxt)
          next if seen[nxt]

          seen[nxt] = true
          queue << nxt
        end
      end
      allowed = reachable.each_with_object({}) { |key, memo| memo[key] = true }
      index_of = reachable.each_with_index.each_with_object({}) do |(key, index), memo|
        memo[key] = index
      end

      cycles = []
      cycle_signatures = {}
      reachable.each do |start_key|
        start_index = index_of.fetch(start_key)
        stack = [[start_key, [start_key], []]]
        until stack.empty?
          current_key, path_keys, path_actions = stack.pop
          graph.fetch("edges").fetch(current_key, []).each do |edge|
            nxt = edge.fetch("to_key")
            next unless allowed.key?(nxt)

            action = edge.fetch("action")
            if nxt == start_key
              next if path_keys.any? { |key| index_of.fetch(key) < start_index }

              cycle_actions = path_actions + [action]
              signature = cycle_signature(path_keys, cycle_actions)
              next if cycle_signatures.key?(signature)

              cycle_signatures[signature] = true
              cycles << build_cycle_record(path_keys, cycle_actions, graph, model)
            elsif !path_keys.include?(nxt)
              next if index_of.fetch(nxt) < start_index

              stack << [nxt, path_keys + [nxt], path_actions + [action]]
            end
          end
        end
      end
      {
        "graph" => graph,
        "cycles" => cycles,
        "bad_states" => reachable.map { |key| canonicalize(graph.fetch("states").fetch(key)) }
      }
    end

    def check_liveness(model, fairness: "none")
      mode = fairness.to_s
      unless FAIRNESS_MODES.include?(mode)
        raise ArgumentError, "unknown fairness mode #{fairness.inspect}"
      end

      search = find_liveness_cycles(model)
      cycles = search.fetch("cycles")
      fair_cycles = []
      unfair_cycles = []
      cycles.each do |cycle|
        case mode
        when "none"
          fair_cycles << cycle
        when "weak"
          if cycle.fetch("weakly_fair")
            fair_cycles << cycle
          else
            unfair_cycles << cycle.merge(
              "classification" => "unfair_schedule",
              "fairness" => "weak",
              "violation_reason" => cycle.fetch("weak_fairness_violations").map do |action|
                "weak_fairness_violation:#{action}"
              end
            )
          end
        when "strong"
          if cycle.fetch("strongly_fair")
            fair_cycles << cycle
          else
            unfair_cycles << cycle.merge(
              "classification" => "unfair_schedule",
              "fairness" => "strong",
              "violation_reason" => cycle.fetch("strong_fairness_violations").map do |action|
                "strong_fairness_violation:#{action}"
              end
            )
          end
        end
      end

      counterexample_cycle = fair_cycles.min_by do |cycle|
        [cycle.fetch("length"), cycle.fetch("actions").join(",")]
      end
      status = if counterexample_cycle
                 "starvation_counterexample"
               elsif cycles.any?
                 "unfair_schedule_only"
               else
                 "no_bad_cycle"
               end
      classification = if counterexample_cycle
                         "starvation_counterexample"
                       elsif cycles.any?
                         "unfair_schedule"
                       else
                         "no_counterexample"
                       end
      graph = search.fetch("graph")
      goal_entered = graph.fetch("order").any? do |key|
        model.fetch("goal").call(graph.fetch("states").fetch(key))
      end
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_37_liveness_check",
        "model" => model.fetch("name"),
        "property" => model.fetch("property"),
        "liveness_property" => model.fetch("liveness_property"),
        "fairness" => mode,
        "status" => status,
        "classification" => classification,
        "fairness_satisfied_counterexample_found" => !counterexample_cycle.nil?,
        "counterexample_cycles_count" => fair_cycles.length,
        "unfair_schedules_count" => unfair_cycles.length,
        "counterexample" => counterexample_cycle,
        "unfair_schedules" => unfair_cycles,
        "all_bad_cycles" => cycles,
        "reachable_bad_states" => search.fetch("bad_states"),
        "goal_state_entered" => goal_entered
      }
    end

    # ---- Verification suites -------------------------------------------------------

    def soundness_suite
      model = double_approval_model
      full = explore_model(model)
      symmetry = symmetry_reduction_check(model)
      symmetry_unsound = symmetry_reduction_check(asymmetric_approval_model)
      partial_order = partial_order_reduction_check(model, independent_actions: [["approve_a", "approve_b"]])
      partial_order_unsound = partial_order_reduction_check(
        non_commutative_update_model, independent_actions: [["increment", "double"]]
      )
      boundary_incomplete = boundary_truncation_check(model, max_depth: 1, claimed_complete: true)
      boundary_complete = boundary_truncation_check(model, max_depth: 4, claimed_complete: true)

      checks = {
        "full_exploration_reaches_violation" =>
          full.fetch("violation_found") && full.fetch("exhausted"),
        "symmetry_reduction_sound" =>
          symmetry.fetch("accepted") && symmetry.fetch("violations_preserved") &&
            symmetry.fetch("normalized_reachable_preserved"),
        "symmetry_unsound_asymmetric_property_rejected" =>
          !symmetry_unsound.fetch("accepted") &&
            symmetry_unsound.fetch("reasons").include?("property_not_symmetric") &&
            !symmetry_unsound.fetch("violations_preserved"),
        "partial_order_reduction_sound" =>
          partial_order.fetch("accepted") && partial_order.fetch("independence_valid") &&
            partial_order.fetch("violations_preserved"),
        "partial_order_non_commutative_rejected" =>
          !partial_order_unsound.fetch("accepted") &&
            partial_order_unsound.fetch("reasons").include?("non_commutative_independence"),
        "boundary_truncation_missed_violation_rejected" =>
          !boundary_incomplete.fetch("accepted") && boundary_incomplete.dig("bounded", "truncated") &&
            !boundary_incomplete.fetch("bounded").fetch("violation_found") &&
            boundary_incomplete.fetch("reasons").include?("violation_missed_by_truncation"),
        "boundary_complete_exploration_sound" =>
          boundary_complete.fetch("accepted") && boundary_complete.fetch("all_state_guarantee_supported") &&
            boundary_complete.fetch("bounded").fetch("violation_found")
      }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_37_soundness_suite",
        "issue_id" => ISSUE_ID,
        "criterion_id" => "GAP.37.1",
        "status" => checks.values.all? ? "verified" : "rejected",
        "checks" => checks,
        "full_exploration" => exploration_summary(full),
        "symmetry_reduction" => symmetry,
        "symmetry_unsound_negative" => symmetry_unsound,
        "partial_order_reduction" => partial_order,
        "partial_order_unsound_negative" => partial_order_unsound,
        "boundary_truncation_negative" => boundary_incomplete,
        "boundary_complete_positive" => boundary_complete
      }
    end

    def counterexample_classification_suite
      spurious_abstract = explore_model(single_approval_abstract_model)
      spurious = classify_counterexample(
        abstract_trace: spurious_abstract.fetch("violation_trace"),
        concrete_model: single_approval_concrete_model
      )
      real_abstract = explore_model(double_approval_model)
      real = classify_counterexample(
        abstract_trace: real_abstract.fetch("violation_trace"),
        concrete_model: double_approval_model
      )
      error_model = {
        "name" => "erroring_concrete_oracle",
        "property" => "no_double_approval",
        "initial" => { "a" => "pending", "b" => "pending" },
        "violation" => lambda do |state|
          state["a"] == "approved" && state["b"] == "approved"
        end,
        "transitions" => lambda do |_state|
          raise RuntimeError, "oracle unavailable"
        end
      }
      undetermined = classify_counterexample(
        abstract_trace: { "actions" => ["approve_a"] },
        concrete_model: error_model
      )
      minimized = minimize_counterexample(
        ["noop", "approve_a", "noop", "approve_b"],
        concrete_model: double_approval_model
      )
      oracle = oracle_descriptor(
        model: double_approval_model,
        target_code: "neutral_approval_oracle_v1",
        command: "ruby tools/gap_37_model_check_soundness.rb counterexample",
        input_spec: {
          "fields" => %w[a b],
          "domain" => {
            "a" => %w[pending approved denied],
            "b" => %w[pending approved denied]
          }
        },
        environment: { "ruby" => RUBY_VERSION }
      )
      oracle_ok = verify_oracle_descriptor(oracle, expected_digest: oracle.fetch("digest"))
      oracle_changed = verify_oracle_descriptor(
        oracle,
        expected_digest: oracle.fetch("digest"),
        current_target_code: "modified_approval_oracle_v2"
      )
      checks = {
        "spurious_counterexample_detected" =>
          spurious.fetch("classification") == "spurious_counterexample" &&
            spurious.fetch("reason") == "action_not_enabled",
        "spurious_not_real" => !spurious.fetch("real_counterexample"),
        "real_counterexample_detected" =>
          real.fetch("classification") == "real_counterexample" &&
            real.fetch("replay").fetch("violated") == true,
        "real_not_spurious" => !real.fetch("spurious_counterexample"),
        "undetermined_separated" => undetermined.fetch("classification") == "undetermined",
        "minimization_preserves_real_violation" =>
          minimized.fetch("revalidated_classification") == "real_counterexample" &&
            minimized.fetch("minimized_actions") == ["approve_a", "approve_b"],
        "oracle_registered_verified" => oracle_ok.fetch("verified"),
        "oracle_changed_rejected" =>
          !oracle_changed.fetch("verified") && oracle_changed.fetch("reasons").include?("target_code_changed")
      }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_37_counterexample_suite",
        "issue_id" => ISSUE_ID,
        "criterion_id" => "GAP.37.2",
        "status" => checks.values.all? ? "verified" : "rejected",
        "checks" => checks,
        "abstract_violation_trace" => spurious_abstract.fetch("violation_trace"),
        "real_violation_trace" => real_abstract.fetch("violation_trace"),
        "spurious_counterexample" => spurious,
        "real_counterexample" => real,
        "undetermined" => undetermined,
        "minimization" => minimized,
        "oracle_registration" => {
          "descriptor" => oracle,
          "verified" => oracle_ok,
          "changed_oracle_negative" => oracle_changed
        }
      }
    end

    def fairness_suite
      continuous = continuous_starvation_model
      intermittent = intermittent_starvation_model
      continuous_none = check_liveness(continuous, fairness: "none")
      continuous_weak = check_liveness(continuous, fairness: "weak")
      continuous_strong = check_liveness(continuous, fairness: "strong")
      intermittent_none = check_liveness(intermittent, fairness: "none")
      intermittent_weak = check_liveness(intermittent, fairness: "weak")
      intermittent_strong = check_liveness(intermittent, fairness: "strong")

      continuous_weak_unfair = continuous_weak.fetch("unfair_schedules").any? do |entry|
        entry.fetch("classification") == "unfair_schedule" &&
          entry.fetch("violation_reason").include?("weak_fairness_violation:serve")
      end
      continuous_strong_unfair = continuous_strong.fetch("unfair_schedules").any? do |entry|
        entry.fetch("violation_reason").include?("strong_fairness_violation:serve")
      end
      intermittent_strong_unfair = intermittent_strong.fetch("unfair_schedules").any? do |entry|
        entry.fetch("violation_reason").include?("strong_fairness_violation:serve")
      end

      checks = {
        "continuous_no_fairness_starvation_detected" =>
          continuous_none.fetch("status") == "starvation_counterexample" &&
            !continuous_none.fetch("counterexample").nil?,
        "continuous_weak_fairness_rejects_unfair_schedule" =>
          continuous_weak.fetch("status") == "unfair_schedule_only" &&
            continuous_weak.fetch("counterexample").nil? && continuous_weak_unfair,
        "continuous_strong_fairness_rejects_unfair_schedule" =>
          continuous_strong.fetch("status") == "unfair_schedule_only" &&
            continuous_strong.fetch("counterexample").nil? && continuous_strong_unfair,
        "intermittent_no_fairness_starvation_detected" =>
          intermittent_none.fetch("status") == "starvation_counterexample",
        "intermittent_weak_fairness_has_starvation" =>
          intermittent_weak.fetch("status") == "starvation_counterexample" &&
            !intermittent_weak.fetch("counterexample").nil? &&
            intermittent_weak.dig("counterexample", "weakly_fair") == true,
        "intermittent_strong_fairness_rejects_unfair_schedule" =>
          intermittent_strong.fetch("status") == "unfair_schedule_only" &&
            intermittent_strong.fetch("counterexample").nil? && intermittent_strong_unfair
      }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_37_fairness_suite",
        "issue_id" => ISSUE_ID,
        "criterion_id" => "GAP.37.2",
        "status" => checks.values.all? ? "verified" : "rejected",
        "checks" => checks,
        "models" => {
          "continuous" => {
            "no_fairness" => continuous_none,
            "weak_fairness" => continuous_weak,
            "strong_fairness" => continuous_strong
          },
          "intermittent" => {
            "no_fairness" => intermittent_none,
            "weak_fairness" => intermittent_weak,
            "strong_fairness" => intermittent_strong
          }
        }
      }
    end

    def verify(seed: DEFAULT_SEED)
      soundness = soundness_suite
      counterexample = counterexample_classification_suite
      fairness = fairness_suite
      checks = {
        "soundness" => soundness.fetch("status") == "verified",
        "counterexample" => counterexample.fetch("status") == "verified",
        "fairness" => fairness.fetch("status") == "verified"
      }
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REPORT_KIND,
        "issue_id" => ISSUE_ID,
        "work_ids" => WORK_IDS.dup,
        "seed" => seed,
        "status" => checks.values.all? ? "verified" : "rejected",
        "checks" => checks,
        "soundness_suite" => soundness,
        "counterexample_suite" => counterexample,
        "fairness_suite" => fairness,
        "finite_scope_note" =>
          "All guarantees are limited to the explicit neutral finite models and bounded explorations in this report; no unbounded liveness, arbitrary Rails application, or production oracle claim is made."
      }
    end
  end
end
