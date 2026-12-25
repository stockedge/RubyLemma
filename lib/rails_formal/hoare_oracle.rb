# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "timeout"
require "tmpdir"
require_relative "semantic_diff"

module RailsFormal
  # Independent finite-state oracle for HoareObligations. Two implementations
  # are provided:
  #
  # 1. A real Z3 run over an SMT-LIB encoding of the canonical transition
  #    relation. Reachability is decided by bounded unrolling up to the number
  #    of declared states; this is complete for a finite state space because any
  #    reachable state has a simple path of at most |S|-1 transitions.
  # 2. An independent Ruby fixed-point enumerator that recomposes source, pre,
  #    and outcome guards into one predicate instead of reusing the production
  #    BFS.
  #
  # Neither oracle proves that the Ruby implementation refines the model. They
  # are independent checks of the finite model and the generated state set.
  module HoareOracle
    class UnsupportedModel < ArgumentError; end

    module_function

    def z3_bin
      ENV["Z3_BIN"].to_s.empty? ? "z3" : ENV["Z3_BIN"]
    end

    # Returns a JSON-shaped report. `status` is complete only when every
    # target-state query returned sat or unsat and every requested transition
    # query did too. Timeout, unknown, unsupported, and solver errors stay
    # incomplete instead of becoming a positive reachability claim.
    def reachable_states(model, z3_bin: self.z3_bin, timeout_seconds: 30, include_transitions: false)
      context = oracle_context(model)
      all_states = enumerate_states(context)
      max_steps = [all_states.length - 1, 0].max
      queries = []
      reachable = []
      unresolved = []
      all_states.each do |target|
        script = reachability_script(context, target, max_steps)
        query = run_z3(script, z3_bin: z3_bin, timeout_seconds: timeout_seconds)
        queries << query.merge("target" => target)
        case query.fetch("status")
        when "sat"
          reachable << target
        when "unsat"
          # unreachable in this finite model
        else
          unresolved << target
        end
      end

      transitions = []
      transition_queries = []
      if include_transitions
        all_states.each do |from|
          all_states.each do |to|
            script = transition_script(context, from, to)
            query = run_z3(script, z3_bin: z3_bin, timeout_seconds: timeout_seconds)
            transition_queries << query.merge("from" => from, "to" => to)
            case query.fetch("status")
            when "sat"
              transitions << { "from" => from, "to" => to }
            when "unsat"
              # relation absent
            else
              unresolved << from
            end
          end
        end
      end

      complete = unresolved.empty? && queries.all? { |row| %w[sat unsat].include?(row.fetch("status")) }
      {
        "kind" => "rails_formal_hoare_z3_oracle",
        "status" => complete ? "complete" : "incomplete",
        "complete" => complete,
        "tool" => "z3",
        "tool_version" => tool_version(z3_bin),
        "command" => [z3_bin, "-smt2", "<generated>.smt2"],
        "state_space_size" => all_states.length,
        "max_steps" => max_steps,
        "certified_search_proof" => {
          "lean_module" => "Rails.FiniteExplorer",
          "theorems" => %w[
            Rails.FiniteExplorer.explore_sound
            Rails.FiniteExplorer.explore_complete
            Rails.FiniteExplorer.partial_fuel_incomplete_witness
          ],
          "guarantee" => "Termination and completeness of finite-state reachability at fuel = |S| (and simple-path bound |S|-1) are Lean-kernel proved."
        },
        "reachable" => reachable,
        "unreachable" => all_states - reachable,
        "unresolved" => unresolved.uniq,
        "transitions" => include_transitions ? transitions : nil,
        "queries" => queries.map { |row| row.reject { |key, _value| key == "stdout" } },
        "transition_queries" => include_transitions ? transition_queries.map { |row| row.reject { |key, _value| key == "stdout" } } : nil
      }
    rescue UnsupportedModel => error
      {
        "kind" => "rails_formal_hoare_z3_oracle",
        "status" => "unsupported",
        "complete" => false,
        "tool" => "z3",
        "reason" => error.message,
        "reachable" => [],
        "unreachable" => [],
        "unresolved" => []
      }
    end

    # Rechecks the state-set report against the original model. Every claimed
    # reachable state must have a path whose first state is initial and whose
    # edges independently satisfy source, pre, guard, and updates. A passed
    # reachability or postcondition obligation with no checked transition is
    # rejected, so a self-declared pass cannot substitute for evidence.
    def verify_report(model, report)
      context = oracle_context(model)
      problems = []
      fields = %w[initial_states reachable_states reachability_witnesses transitions obligations]
      unless report.is_a?(Hash) && report["kind"] == "rails_formal_hoare_obligations" &&
             %w[passed invalid].include?(report["status"]) &&
             fields.all? { |key| report[key].is_a?(Array) && report[key].all? { |item| item.is_a?(Hash) } }
        raise UnsupportedModel, "missing or malformed Hoare evidence"
      end
      witnesses = report.fetch("reachability_witnesses")
      states = report.fetch("reachable_states")
      initial = context.fetch("initial")
      oracle = fixed_point_reachable(model)
      raise UnsupportedModel, "cannot reconstruct state space" unless oracle["reachable"] && oracle["transitions"]

      reachable = oracle.fetch("reachable")
      edges = oracle.fetch("transitions")
      edge_keys = %w[from to operation outcome]
      relation = edges.tally
      problems << "initial states differ from model" unless report["initial_states"].tally == initial.tally
      problems << "reachable states differ from fixed point" unless states.tally == reachable.tally &&
        report["reachable_state_count"].eql?(reachable.size)
      problems << "witnesses must cover each reachable state exactly once" unless
        witnesses.map { |w| w["state"] }.tally == reachable.tally
      problems << "transition evidence differs from model" unless report["transitions_truncated"] == false &&
        report["transition_count"].eql?(edges.size) && report["transitions"].map { |edge| edge.slice(*edge_keys) }.tally == relation
      check_obligation_coverage(context, report, oracle, problems)
      if report["status"] == "passed"
        audit = HoareObligations.evidence_audit(model.fetch("evidence", []), model.fetch("arguments", []),
                                                report.fetch("obligations"), domains: context.fetch("domains"))
        problems << "invalid or stale evidence audit" unless audit["status"] == "valid" && audit.eql?(report["evidence_audit"])
      end
      witnesses.each do |witness|
        state = witness["state"]
        path = witness["path"]
        raise UnsupportedModel, "invalid witness state or path" unless state.is_a?(Hash) && path.is_a?(Array)
        cursor = state
        path.reverse_each do |edge|
          unless edge.is_a?(Hash) && relation.key?(edge.slice(*edge_keys))
            problems << "witness edge is not a model transition"
            next
          end
          from = edge.fetch("from").transform_keys(&:to_s).sort.to_h
          to = edge.fetch("to").transform_keys(&:to_s).sort.to_h
          problems << "witness for #{state.inspect} has a discontinuous edge" unless to == cursor
          operation = context.fetch("operations").find { |row| row["id"] == edge["operation"] }
          if operation.nil?
            problems << "witness references unknown operation #{edge['operation'].inspect}"
            next
          end
          outcome = operation.fetch("outcomes").find { |row| row["id"] == edge["outcome"] }
          if outcome.nil?
            problems << "witness references unknown outcome #{edge['outcome'].inspect}"
            next
          end
          problems << "witness source is not satisfied for #{operation['id']}" unless independent_condition(operation["source_expression"], from, context)
          problems << "witness pre is not satisfied for #{operation['id']}" unless independent_condition(operation["pre"], from, context)
          problems << "witness guard is not satisfied for #{operation['id']}/#{outcome['id']}" unless independent_condition(outcome["guard"], from, context)
          expected = independent_update(from, outcome.fetch("updates"), context)
          problems << "witness update does not produce #{to.inspect} for #{operation['id']}/#{outcome['id']}" unless expected == to
          cursor = from
        end
        problems << "witness for #{state.inspect} does not start at an initial state" unless initial.include?(cursor)
      end
      report.fetch("obligations").each do |obligation|
        next unless obligation["status"] == "passed"

        if obligation["kind"] == "postcondition" && !positive_count?(obligation["checked_states"])
          problems << "postcondition #{obligation['id']} is passed without a checked transition"
        end
        if obligation["kind"] == "reachability" && !positive_count?(obligation["reachable_source_states"])
          problems << "reachability #{obligation['id']} is passed without a reachable source state"
        end
        if obligation["kind"] == "contradiction" && !positive_count?(obligation["reachable_satisfying_states"])
          problems << "non-vacuity #{obligation['id']} is passed without a reachable satisfying state"
        end
      end
      {
        "kind" => "rails_formal_hoare_witness_audit",
        "status" => problems.empty? ? "passed" : "failed",
        "checked_witnesses" => witnesses.length,
        "checked_transitions" => witnesses.sum { |witness| Array(witness["path"]).length },
        "problems" => problems.uniq
      }
    rescue UnsupportedModel, SpecExpression::ParseError, SpecExpression::EvaluationError => error
      { "kind" => "rails_formal_hoare_witness_audit", "status" => "unsupported", "problems" => [error.message] }
    end

    def positive_count?(value)
      value.is_a?(Integer) && value.positive?
    end

    def check_obligation_coverage(context, report, oracle, problems)
      rows = report.fetch("obligations")
      expected = context.fetch("operations").flat_map do |op|
        id = op.fetch("id")
        [[id, "enabledness", "#{id}/enabledness", nil],
         [id, "reachability", "#{id}/reachability", nil],
         [id, "contradiction", "#{id}/precondition-satisfiability", nil],
         [id, "nondeterminism", "#{id}/outcome-coverage", nil]] +
          op.fetch("outcomes").map { |outcome| [id, "postcondition", "#{outcome['id']}/post", outcome["id"]] }
      end
      actual = rows.map { |row| row.values_at("operation", "kind", "id", "outcome") }
      problems << "obligations do not cover the model" unless !expected.empty? && actual.tally == expected.tally
      if report["status"] == "passed"
        problems << "passed report has incomplete evidence" unless report["complete"] == true &&
          oracle["complete"] == true && rows.all? { |row| row["status"] == "passed" }
        check_enabledness(context, rows, oracle, problems)
      end
      transitions = oracle.fetch("transitions").group_by { |edge| edge.values_at("operation", "outcome") }
      rows.each do |row|
        next unless row["kind"] == "postcondition" && row["status"] == "passed"

        edges = transitions.fetch(row.values_at("operation", "outcome"), [])
        op = context.fetch("operations").find { |item| item["id"] == row["operation"] }
        unless op && !op["post"].to_s.strip.empty? && row["checked_states"].eql?(edges.size) &&
               edges.all? { |edge| independent_condition(op["post"], edge.fetch("to"), context) }
          problems << "postcondition #{row['id']} disagrees with model transitions"
        end
      end
    end

    def check_enabledness(context, rows, oracle, problems)
      states = oracle.fetch("reachable") + oracle.fetch("unreachable")
      reachable = oracle.fetch("reachable").tally
      edges = oracle.fetch("transitions").group_by { |edge| edge.fetch("operation") }
      context.fetch("operations").each do |op|
        id = op.fetch("id")
        sources = states.select { |s| independent_condition(op["source_expression"], s, context) }
        targets = sources.select { |s| independent_condition(op["pre"], s, context) }
        enabled = edges.fetch(id, []).map { |edge| edge.fetch("from") }.uniq
        source_count = sources.count { |s| reachable.key?(s) }
        pre_count = targets.count { |s| reachable.key?(s) }
        unless pre_count.positive? && enabled.tally == targets.tally
          problems << "#{id} lacks reachable pre-states or enabled outcomes"
        end
        rows.select { |row| row["operation"] == id }.each do |row|
          counts = case row["kind"]
                   when "enabledness"
                     { "target_source_states" => sources.size, "target_pre_states" => targets.size,
                       "reachable_source_states" => source_count, "reachable_enabled_states" => pre_count }
                   when "reachability" then { "reachable_source_states" => source_count }
                   when "contradiction" then { "reachable_satisfying_states" => pre_count }
                   when "nondeterminism" then { "covered_states" => targets.size, "reachable_covered_states" => pre_count }
                   else {}
                   end
          problems << "#{id} #{row['kind']} counts disagree with model" unless row.slice(*counts.keys).eql?(counts)
        end
      end
    end

    # Independent fixed-point implementation. It does not call the production
    # reachable_states/build_relation helpers and it composes the antecedent as a
    # single predicate, so source/pre omission mutations cannot be hidden by the
    # oracle sharing the same code path.
    def fixed_point_reachable(model)
      context = oracle_context(model)
      all_states = enumerate_states(context)
      relation = []
      problems = []
      all_states.each do |from|
        context.fetch("operations").each do |operation|
          next unless oracle_condition(operation.fetch("source_expression"), from, context, problems, "#{operation['id']}.source")
          next unless oracle_condition(operation.fetch("pre"), from, context, problems, "#{operation['id']}.pre")

          operation.fetch("outcomes").each do |outcome|
            next unless oracle_condition(outcome.fetch("guard"), from, context, problems, "#{operation['id']}/#{outcome['id']}.guard")

            begin
              to = independent_update(from, outcome.fetch("updates"), context)
            rescue StandardError => error
              problems << "#{operation['id']}/#{outcome['id']}: #{error.class}: #{error.message}"
              next
            end
            unless in_domain?(to, context)
              problems << "#{operation['id']}/#{outcome['id']}: out of domain from #{from.inspect}"
              next
            end
            raise UnsupportedModel, "oracle transition limit exceeded" if relation.size >= 250_000
            relation << {
              "from" => from,
              "to" => to,
              "operation" => operation.fetch("id"),
              "outcome" => outcome.fetch("id")
            }
          end
        end
      end
      pending = context.fetch("initial").uniq
      seen = pending.tally
      outgoing = relation.group_by { |edge| edge.fetch("from") }
      until pending.empty?
        outgoing.fetch(pending.pop, []).each do |edge|
          target = edge.fetch("to")
          next if seen.key?(target)

          seen[target] = true
          pending << target
        end
      end
      reachable = seen.keys
      {
        "kind" => "rails_formal_hoare_fixed_point_oracle",
        "status" => problems.empty? ? "complete" : "incomplete",
        "complete" => problems.empty?,
        "certified_search_proof" => {
          "lean_module" => "Rails.FiniteExplorer",
          "theorems" => %w[
            Rails.FiniteExplorer.explore_sound
            Rails.FiniteExplorer.explore_complete
          ]
        },
        "reachable" => reachable,
        "unreachable" => all_states.reject { |state| seen.key?(state) },
        "transitions" => relation,
        "problems" => problems.uniq
      }
    rescue UnsupportedModel => error
      {
        "kind" => "rails_formal_hoare_fixed_point_oracle",
        "status" => "unsupported",
        "complete" => false,
        "reason" => error.message,
        "reachable" => [],
        "transitions" => [],
        "problems" => [error.message]
      }
    end

    def oracle_context(model)
      raise UnsupportedModel, "model must be an object" unless model.is_a?(Hash)

      variables = model["variables"]
      domains = model["domains"]
      raise UnsupportedModel, "variables and domains must be objects" unless variables.is_a?(Hash) && domains.is_a?(Hash)

      variables.each do |name, type|
        type = type.to_s
        raise UnsupportedModel, "Z3 oracle supports int/bool variables only, got #{name}=#{type}" unless %w[int bool].include?(type)

        values = domains[name]
        raise UnsupportedModel, "missing domain for #{name}" unless values.is_a?(Array) && !values.empty?

        values.each do |value|
          valid = type == "int" ? value.is_a?(Integer) : [true, false].include?(value)
          raise UnsupportedModel, "domain #{name} has an unsupported value #{value.inspect}" unless valid
        end
      end
      constants = model["constants"] || {}
      constants.each_value do |value|
        raise UnsupportedModel, "unsupported constant #{value.inspect}" unless value.is_a?(Integer) || [true, false].include?(value)
      end
      predicates = model["state_predicates"] || {}
      operations = Array(model["operations"]).map do |operation|
        outcomes = Array(operation["outcomes"] || operation["transitions"])
        if outcomes.empty?
          outcomes = [{ "id" => "default", "guard" => operation["pre"] || operation["guard"] || "true", "updates" => operation["updates"] || {} }]
        end
        {
          "id" => operation.fetch("id"),
          "source" => operation["source"],
          "post" => operation["post"],
          "source_expression" => operation["source"].nil? || predicates[operation["source"]].nil? ? operation["source"] : predicates[operation["source"]],
          "pre" => operation["pre"] || operation["guard"],
          "outcomes" => outcomes.map.with_index do |outcome, index|
            { "id" => outcome["id"] || "#{operation.fetch('id')}/outcome-#{index}",
              "guard" => outcome["guard"] || "true", "updates" => outcome["updates"] || {} }
          end
        }
      end
      initial = Array(model["initial"]).map { |state| state.transform_keys(&:to_s).sort.to_h }
      raise UnsupportedModel, "initial states are required" if initial.empty?

      initial.each do |state|
        missing = variables.keys.map(&:to_s) - state.keys
        extra = state.keys - variables.keys.map(&:to_s)
        raise UnsupportedModel, "initial state is missing variables: #{missing.join(', ')}" unless missing.empty?
        raise UnsupportedModel, "initial state has unknown variables: #{extra.join(', ')}" unless extra.empty?

        state.each do |name, value|
          raise UnsupportedModel, "initial #{name}=#{value.inspect} is outside its domain" unless domains[name.to_s].include?(value)
        end
      end

      {
        "variables" => variables.transform_keys(&:to_s),
        "domains" => domains.transform_keys(&:to_s),
        "constants" => constants.transform_keys(&:to_s),
        "initial" => initial,
        "operations" => operations
      }
    end

    def enumerate_states(context)
      names = context.fetch("variables").keys.sort
      domains = context.fetch("domains")
      size = names.reduce(1) { |count, name| count * domains.fetch(name).size }
      raise UnsupportedModel, "oracle state space exceeds 50000 states" if size > 50_000
      names.reduce([{}]) do |rows, name|
        rows.flat_map do |row|
          domains.fetch(name).map { |value| row.merge(name => value) }
        end
      end
    end

    def independent_condition(expression, state, context)
      return true if expression.nil? || expression.to_s.strip.empty?

      SpecExpression.truthy?(SpecExpression.evaluate(expression, context.fetch("constants").merge(state)))
    end

    def oracle_condition(expression, state, context, problems, label)
      independent_condition(expression, state, context)
    rescue SpecExpression::ParseError, SpecExpression::EvaluationError => error
      problems << "#{label}: #{error.class}: #{error.message} at #{state.inspect}"
      false
    end

    def independent_update(state, updates, context)
      environment = context.fetch("constants").merge(state)
      evaluated = updates.to_h do |name, expression|
        value = expression.is_a?(String) ? SpecExpression.evaluate(expression, environment) : expression
        [name.to_s, value]
      end
      state.merge(evaluated).sort.to_h
    end

    def in_domain?(state, context)
      context.fetch("domains").all? { |name, values| values.include?(state[name]) }
    end

    def reachability_script(context, target, max_steps)
      lines = ["(set-logic ALL)"]
      names = context.fetch("variables").keys.sort
      (0..max_steps).each do |index|
        names.each { |name| lines << "(declare-fun #{state_variable(index, name)} () #{sort_for(context.fetch('variables').fetch(name))})" }
      end
      lines << "(assert #{initial_formula(context, 0)})"
      (0..max_steps).each { |index| lines << "(assert #{domain_formula(context, index)})" }
      (0...max_steps).each { |index| lines << "(assert #{transition_formula(context, index, index + 1, allow_stutter: true)})" }
      lines << "(assert #{goal_formula(context, target, 0, max_steps)})"
      lines << "(check-sat)"
      lines << "(exit)"
      lines.join("\n") + "\n"
    end

    def transition_script(context, from, to)
      lines = ["(set-logic ALL)"]
      context.fetch("variables").keys.sort.each do |name|
        lines << "(declare-fun #{state_variable(0, name)} () #{sort_for(context.fetch('variables').fetch(name))})"
        lines << "(declare-fun #{state_variable(1, name)} () #{sort_for(context.fetch('variables').fetch(name))})"
      end
      lines << "(assert #{state_formula(context, from, 0)})"
      lines << "(assert #{state_formula(context, to, 1)})"
      lines << "(assert #{domain_formula(context, 0)})"
      lines << "(assert #{domain_formula(context, 1)})"
      lines << "(assert #{transition_formula(context, 0, 1)})"
      lines << "(check-sat)"
      lines << "(exit)"
      lines.join("\n") + "\n"
    end

    def initial_formula(context, index)
      clauses = context.fetch("initial").map { |state| state_formula(context, state, index) }
      "(or #{clauses.join(' ')})"
    end

    def state_formula(context, state, index)
      clauses = context.fetch("variables").keys.sort.map do |name|
        "(= #{state_variable(index, name)} #{literal(state.fetch(name))})"
      end
      "(and #{clauses.join(' ')})"
    end

    def domain_formula(context, index)
      clauses = context.fetch("variables").keys.sort.map do |name|
        values = context.fetch("domains").fetch(name).map { |value| "(= #{state_variable(index, name)} #{literal(value)})" }
        "(or #{values.join(' ')})"
      end
      "(and #{clauses.join(' ')})"
    end

    def transition_formula(context, from_index, to_index, allow_stutter: false)
      rows = []
      if allow_stutter
        clauses = context.fetch("variables").keys.sort.map do |name|
          "(= #{state_variable(to_index, name)} #{state_variable(from_index, name)})"
        end
        rows << "(and #{clauses.join(' ')})"
      end
      context.fetch("operations").each do |operation|
        operation.fetch("outcomes").each do |outcome|
          clauses = []
          [operation["source_expression"], operation["pre"], outcome["guard"]].each do |expression|
            next if expression.nil? || expression.to_s.strip.empty?

            clauses << encode_expression(expression, from_index, context)
          end
          context.fetch("variables").keys.sort.each do |name|
            update = outcome.fetch("updates")[name]
            value = update.nil? ? state_variable(from_index, name) : encode_update(update, from_index, context)
            clauses << "(= #{state_variable(to_index, name)} #{value})"
          end
          rows << "(and #{clauses.join(' ')})"
        end
      end
      rows.empty? ? "false" : "(or #{rows.join(' ')})"
    end

    def goal_formula(context, target, first, last)
      rows = (first..last).map { |index| state_formula(context, target, index) }
      "(or #{rows.join(' ')})"
    end

    def encode_update(value, index, context)
      value.is_a?(String) ? encode_expression(value, index, context) : literal(value)
    end

    def encode_expression(expression, index, context)
      ast = SpecExpression.parse(expression)
      encode_node(ast, index, context)
    rescue SpecExpression::ParseError => error
      raise UnsupportedModel, "cannot encode #{expression.inspect}: #{error.message}"
    end

    def encode_node(node, index, context)
      case node
      in SpecExpression::Variable(name)
        if context.fetch("constants").key?(name)
          literal(context.fetch("constants").fetch(name))
        else
          raise UnsupportedModel, "unknown variable #{name}" unless context.fetch("variables").key?(name)

          state_variable(index, name)
        end
      in SpecExpression::IntegerLiteral(value) then value.to_s
      in SpecExpression::BooleanLiteral(value) then value ? "true" : "false"
      in SpecExpression::StringLiteral(_value) then raise UnsupportedModel, "string literals are outside the Z3 oracle fragment"
      in SpecExpression::Unary("!", operand) then "(not #{encode_node(operand, index, context)})"
      in SpecExpression::Unary("-", operand) then "(- #{encode_node(operand, index, context)})"
      in SpecExpression::Binary(operator, left, right)
        left_smt = encode_node(left, index, context)
        right_smt = encode_node(right, index, context)
        case operator
        when "&&" then "(and #{left_smt} #{right_smt})"
        when "||" then "(or #{left_smt} #{right_smt})"
        when "==" then "(= #{left_smt} #{right_smt})"
        when "!=" then "(not (= #{left_smt} #{right_smt}))"
        when ">", ">=", "<", "<=", "+", "-", "*", "/", "%"
          "(#{operator} #{left_smt} #{right_smt})"
        else
          raise UnsupportedModel, "unsupported operator #{operator}"
        end
      else
        raise UnsupportedModel, "unsupported expression node #{node.class}"
      end
    rescue NoMatchingPatternError
      raise UnsupportedModel, "unsupported expression node #{node.class}"
    end

    def run_z3(script, z3_bin:, timeout_seconds:)
      Dir.mktmpdir("rails-formal-z3-") do |directory|
        path = File.join(directory, "query.smt2")
        File.write(path, script)
        stdout, stderr, status = Timeout.timeout(timeout_seconds) do
          Open3.capture3(z3_bin, "-smt2", path)
        end
        result = stdout.lines.map(&:strip).find { |line| %w[sat unsat unknown].include?(line) }
        {
          "status" => result || (status.success? ? "unknown" : "error"),
          "exit_status" => status.exitstatus,
          "stdout" => stdout,
          "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
          "stderr" => stderr,
          "script_sha256" => Digest::SHA256.hexdigest(script),
          "command" => [z3_bin, "-smt2", path]
        }
      end
    rescue Errno::ENOENT
      { "status" => "unavailable", "stderr" => "z3 executable not found", "stdout" => "", "script_sha256" => Digest::SHA256.hexdigest(script), "command" => [z3_bin] }
    rescue Timeout::Error
      { "status" => "timeout", "stderr" => "z3 timed out after #{timeout_seconds}s", "stdout" => "", "script_sha256" => Digest::SHA256.hexdigest(script), "command" => [z3_bin] }
    end

    def tool_version(z3_bin)
      stdout, _stderr, status = Open3.capture3(z3_bin, "-version")
      status.success? ? stdout.strip : "unavailable"
    rescue Errno::ENOENT
      "unavailable"
    end

    def sort_for(type)
      type.to_s == "int" ? "Int" : "Bool"
    end

    def state_variable(index, name)
      "s#{index}_#{name.gsub(/[^A-Za-z0-9_]/, '_')}"
    end

    def literal(value)
      case value
      when true then "true"
      when false then "false"
      when Integer then value.negative? ? "(- #{value.abs})" : value.to_s
      else
        raise UnsupportedModel, "cannot encode literal #{value.inspect}"
      end
    end
  end
end
