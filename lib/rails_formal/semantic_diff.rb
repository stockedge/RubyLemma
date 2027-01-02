# frozen_string_literal: true

require "json"
require "digest"
require "pathname"
require "open3"
require_relative "policy_expression"

module RailsFormal
  # Small, deterministic expression evaluator used by the Hoare obligation and
  # temporal model checkers. It deliberately supports only total arithmetic over
  # ints/bools/strings and comparisons; anything else is rejected instead of
  # being silently treated as false.
  module SpecExpression
    class ParseError < StandardError; end
    class EvaluationError < StandardError; end

    Variable = Struct.new(:name)
    IntegerLiteral = Struct.new(:value)
    BooleanLiteral = Struct.new(:value)
    StringLiteral = Struct.new(:value)
    Unary = Struct.new(:operator, :operand)
    Binary = Struct.new(:operator, :left, :right)

    TOKEN_PATTERN = /\s*(?:(?<string>"(?:[^"\\]|\\.)*")|(?<integer>\d+)|(?<identifier>[A-Za-z_][A-Za-z0-9_]*)|(?<operator>==|!=|>=|<=|&&|\|\||[+\-*\/%<>!()]))/

    module_function

    def parse(source)
      Parser.new(source).parse
    end

    def evaluate(source, environment)
      evaluate_node(parse(source), environment)
    end

    def evaluate_node(node, environment)
      case node
      in Variable(name)
        fetch(environment, name)
      in IntegerLiteral(value) then value
      in BooleanLiteral(value) then value
      in StringLiteral(value) then value
      in Unary("!", operand) then !truthy?(evaluate_node(operand, environment))
      in Unary("-", operand) then -integer!(evaluate_node(operand, environment), "unary -")
      in Binary("&&", left, right)
        truthy?(evaluate_node(left, environment)) ? truthy?(evaluate_node(right, environment)) : false
      in Binary("||", left, right)
        truthy?(evaluate_node(left, environment)) ? true : truthy?(evaluate_node(right, environment))
      in Binary(operator, left, right)
        binary(operator, evaluate_node(left, environment), evaluate_node(right, environment))
      end
    end

    def variables(source)
      collect_variables(parse(source))
    end

    def collect_variables(node, found = [])
      case node
      when Variable then found << node.name
      when Unary then collect_variables(node.operand, found)
      when Binary
        collect_variables(node.left, found)
        collect_variables(node.right, found)
      end
      found.uniq.sort
    end

    def truthy?(value)
      raise EvaluationError, "condition is not boolean: #{value.inspect}" unless [true, false].include?(value)

      value
    end

    def integer!(value, context)
      raise EvaluationError, "#{context} needs an integer, got #{value.inspect}" unless value.is_a?(Integer)

      value
    end

    def fetch(environment, name)
      return environment[name] if environment.key?(name)

      symbol = name.to_sym
      return environment[symbol] if environment.key?(symbol)

      raise EvaluationError, "unknown variable #{name}"
    end

    def binary(operator, left, right)
      case operator
      when "==" then left == right
      when "!=" then left != right
      when ">", ">=", "<", "<="
        raise EvaluationError, "ordering #{operator} needs integers" unless left.is_a?(Integer) && right.is_a?(Integer)

        left.public_send(operator, right)
      when "+", "-", "*", "/", "%"
        left = integer!(left, operator)
        right = integer!(right, operator)
        raise EvaluationError, "division by zero" if %w[/ %].include?(operator) && right.zero?

        left.public_send(operator, right)
      else
        raise EvaluationError, "unknown operator #{operator}"
      end
    end

    class Parser
      def initialize(source)
        @tokens = tokenize(source.to_s)
        @position = 0
      end

      def parse
        node = parse_or
        raise ParseError, "unexpected token #{peek_text.inspect}" unless @position == @tokens.length

        node
      end

      private

      def tokenize(source)
        tokens = []
        offset = 0
        until offset >= source.length
          match = TOKEN_PATTERN.match(source, offset)
          raise ParseError, "cannot tokenize near #{source[offset, 20].inspect}" unless match && match.begin(0) == offset

          kind = match.names.find { |name| match[name] }
          value = match[kind]
          tokens << [kind.to_sym, value]
          offset = match.end(0)
          offset += source[offset..][/\A\s*/].length if offset < source.length
        end
        tokens
      end

      def peek_text = @tokens[@position]&.last
      def peek_kind = @tokens[@position]&.first

      def keyword?(word)
        peek_kind == :identifier && peek_text == word
      end

      def consume(expected = nil)
        token = @tokens[@position] or raise ParseError, "unexpected end of expression"
        raise ParseError, "expected #{expected.inspect} but found #{token.last.inspect}" if expected && token.last != expected

        @position += 1
        token.last
      end

      def parse_or
        node = parse_and
        while keyword?("or") || peek_text == "||"
          consume
          node = Binary.new("||", node, parse_and)
        end
        node
      end

      def parse_and
        node = parse_not
        while keyword?("and") || peek_text == "&&"
          consume
          node = Binary.new("&&", node, parse_not)
        end
        node
      end

      def parse_not
        if keyword?("not") || peek_text == "!"
          consume
          return Unary.new("!", parse_not)
        end
        parse_comparison
      end

      def parse_comparison
        node = parse_additive
        while %w[== != >= <= > <].include?(peek_text) && peek_kind == :operator
          operator = consume
          node = Binary.new(operator, node, parse_additive)
        end
        node
      end

      def parse_additive
        node = parse_multiplicative
        while %w[+ -].include?(peek_text) && peek_kind == :operator
          operator = consume
          node = Binary.new(operator, node, parse_multiplicative)
        end
        node
      end

      def parse_multiplicative
        node = parse_unary_minus
        while %w[* / %].include?(peek_text) && peek_kind == :operator
          operator = consume
          node = Binary.new(operator, node, parse_unary_minus)
        end
        node
      end

      def parse_unary_minus
        if peek_text == "-" && peek_kind == :operator
          consume
          return Unary.new("-", parse_unary_minus)
        end
        parse_primary
      end

      def parse_primary
        if peek_text == "(" && peek_kind == :operator
          consume
          node = parse_or
          consume(")")
          return node
        end
        case peek_kind
        when :integer
          IntegerLiteral.new(Integer(consume))
        when :string
          StringLiteral.new(decode_string(consume))
        when :identifier
          token = consume
          case token
          when "true" then BooleanLiteral.new(true)
          when "false" then BooleanLiteral.new(false)
          else
            raise ParseError, "reserved word #{token.inspect} cannot be a variable" if %w[and or not].include?(token)

            Variable.new(token)
          end
        else
          raise ParseError, "expected a value, found #{peek_text.inspect}"
        end
      end

      def decode_string(text)
        JSON.parse(text)
      rescue JSON::ParserError
        raise ParseError, "invalid string literal #{text.inspect}"
      end
    end
  end

  # Only the in-process runner issues this after observing both sides.
  # Reports are snapshots, never credentials for a subsequent invocation.
  class LiveReplay
    def initialize(document)
      @json = JSON.generate(document).freeze
      freeze
    end

    def document = JSON.parse(@json)
  end
  private_constant :LiveReplay

  # Property-level semantic diff. For policy expressions it enumerates the
  # supplied finite domain and returns concrete witnesses; for model documents
  # it reports added/removed/changed transitions and invariants without
  # pretending that a structural change is a behavioral one.
  module SemanticDiff
    PE = PolicyExpression
    class InvalidDiff < ArgumentError; end

    COMPLETED_SMT_STATUSES = %w[
      distinguishable
      equivalent_over_observed_domain
      equivalent_over_allowed_domain
      equivalent_over_unbounded_scalar_theory
    ].freeze
    INCOMPLETE_STATUSES = %w[incomplete unknown unsupported timeout].freeze

    module_function

    def expressions(old_source:, new_source:, domains:, smt: false)
      left = PE.parse(old_source)
      right = PE.parse(new_source)
      variables = (PE.variables(left) + PE.variables(right)).uniq.sort
      missing = variables - domains.keys
      raise InvalidDiff, "domains are missing variables: #{missing.join(', ')}" unless missing.empty?
      rows = cartesian(variables, domains)
      if rows.empty?
        return { "schema_version" => 1, "kind" => "rails_formal_semantic_diff",
                 "old" => old_source, "new" => new_source, "variables" => variables,
                 "domain_size" => 0, "witnesses" => [], "witness_count" => 0,
                 "evaluation_error_count" => 0,
                 "row_evaluation_counts" => {
                   "domain_empty" => true, "both_sides_evaluated" => 0,
                   "one_side_error" => 0, "both_sides_error" => 0,
                   "uninspected" => 1
                 },
                 "status" => "incomplete", "failure_class" => "empty_domain",
                 "error" => "empty evaluation domain", "complete" => false,
                 "method" => "finite_enumeration", "change_counts" => {},
                 "limitations" => ["An empty domain is not evidence of equivalence."] }
      end

      errors = 0
      both_sides_errors = 0
      one_side_errors = 0
      normally_evaluated = 0
      witnesses = rows.filter_map do |env|
        left_value = evaluate(left, env)
        right_value = evaluate(right, env)
        left_error = left_value == :evaluation_error
        right_error = right_value == :evaluation_error
        if left_error || right_error
          errors += 1
          both_sides_errors += 1 if left_error && right_error
          one_side_errors += 1 unless left_error && right_error
          { "environment" => env, "old" => left_value, "new" => right_value, "change" => "evaluation_error" }
        else
          normally_evaluated += 1
          change = classify(left_value, right_value)
          next if change == "unchanged"

          { "environment" => env, "old" => left_value, "new" => right_value, "change" => change }
        end
      end
      type_mismatches = witnesses.count { |witness| witness.fetch("change") == "type_mismatch" }
      unexpected_changes = witnesses.count { |witness| witness.fetch("change") == "other" }
      status = if errors == rows.length
        "incomplete"
      elsif errors.positive? || type_mismatches.positive? || unexpected_changes.positive?
        "incomparable"
      elsif witnesses.empty?
        "no_observed_difference"
      else
        "differences_found"
      end
      failure_class = if errors == rows.length
        "evaluation_error"
      elsif errors.positive?
        "partial_evaluation_error"
      elsif type_mismatches.positive?
        "type_mismatch"
      elsif unexpected_changes.positive?
        "unexpected_value_difference"
      end
      report = {
        "schema_version" => 1,
        "kind" => "rails_formal_semantic_diff",
        "old" => old_source,
        "new" => new_source,
        "variables" => variables,
        "domain_size" => rows.length,
        "witnesses" => witnesses.first(20),
        "witness_count" => witnesses.length,
        "evaluation_error_count" => errors,
        "row_evaluation_counts" => {
          "domain_empty" => false,
          "both_sides_evaluated" => normally_evaluated,
          "one_side_error" => one_side_errors,
          "both_sides_error" => both_sides_errors,
          "uninspected" => 0
        },
        "method" => smt ? "finite_enumeration_with_smt_request" : "finite_enumeration",
        "status" => status,
        "failure_class" => failure_class,
        "complete" => %w[differences_found no_observed_difference].include?(status),
        "change_counts" => witnesses.group_by { |witness| witness.fetch("change") }.transform_values(&:length),
        "limitations" => [
          "The result is exhaustive over the supplied finite domains only.",
          "A parse/evaluation error is not treated as equivalence.",
          "The two expressions may still differ outside the domain."
        ]
      }
      if smt
        smt_report = smt_difference(old_source, new_source, domains)
        report["smt"] = smt_report
        report["smt_status"] = smt_report["status"]
        smt_complete = COMPLETED_SMT_STATUSES.include?(smt_report["status"])
        report["smt_complete"] = smt_complete
        if !smt_complete && report["status"] == "no_observed_difference"
          report["status"] = "incomplete"
          report["failure_class"] = "smt_incomplete"
          report["complete"] = false
        end
      end
      report
    rescue PE::UnsupportedSyntax, PE::EvaluationError => error
      { "schema_version" => 1, "kind" => "rails_formal_semantic_diff", "old" => old_source,
        "new" => new_source, "status" => "incomparable", "error" => "#{error.class}: #{error.message}",
        "failure_class" => error.class.name.split("::").last, "complete" => false,
        "witnesses" => [], "witness_count" => 0, "method" => "finite_enumeration",
        "limitations" => ["The expressions could not both be evaluated; no equivalence claim is made."] }
    end

    # Checks whether `left -> right` holds over the supplied finite domain.
    # `weaker_witness` means left holds and right does not; that is exactly a
    # witness that right is weaker than left. SMT is attempted only when the
    # caller asks for it; a missing solver is reported, never treated as proof.
    def implication(left_source:, right_source:, domains:, smt: false)
      left = PE.parse(left_source)
      right = PE.parse(right_source)
      variables = (PE.variables(left) + PE.variables(right)).uniq.sort
      missing = variables - domains.keys
      raise InvalidDiff, "domains are missing variables: #{missing.join(', ')}" unless missing.empty?
      rows = cartesian(variables, domains)
      if rows.empty?
        return {
          "kind" => "rails_formal_implication", "left" => left_source, "right" => right_source,
          "domain_size" => 0, "status" => "incomplete", "failure_class" => "empty_domain",
          "complete" => false, "witnesses" => [],
          "method" => "finite_enumeration",
          "limitations" => ["An empty domain is not evidence for an implication."]
        }
      end
      witnesses = rows.filter_map do |environment|
        left_value = evaluate(left, environment)
        right_value = evaluate(right, environment)
        if left_value == :evaluation_error || right_value == :evaluation_error
          { "environment" => environment, "left" => left_value, "right" => right_value, "kind" => "evaluation_error" }
        elsif left_value == true && right_value == false
          { "environment" => environment, "left" => left_value, "right" => right_value, "kind" => "weaker_witness" }
        end
      end
      errors = witnesses.count { |witness| witness.fetch("kind") == "evaluation_error" }
      smt_report = smt ? smt_implication(left_source, right_source, domains) : nil
      smt_blocking = smt_report && %w[solver_unavailable timeout unknown solver_error].include?(smt_report["status"])
      status = if errors == rows.length
        "incomplete"
      elsif smt_blocking
        "incomplete"
      elsif errors.positive? || witnesses.any? { |witness| witness.fetch("kind") == "evaluation_error" }
        "incomparable"
      elsif witnesses.empty?
        "holds_over_supplied_domain"
      else
        "does_not_hold"
      end
      {
        "kind" => "rails_formal_implication",
        "left" => left_source,
        "right" => right_source,
        "domain_size" => rows.length,
        "status" => status,
        "failure_class" => if errors.positive?
          "evaluation_error"
        elsif smt_blocking
          "smt_incomplete"
        end,
        "complete" => %w[holds_over_supplied_domain does_not_hold].include?(status),
        "witnesses" => witnesses.first(20),
        "method" => "finite_enumeration",
        "smt" => smt_report,
        "smt_status" => smt_report && smt_report["status"],
        "limitations" => [
          "This is a finite-domain observation, not a symbolic implication proof.",
          "A missing counterexample outside the supplied domain is not established.",
          "An empty domain, an evaluation error, or an unfinished SMT check is not `holds`."
        ]
      }
    rescue PE::UnsupportedSyntax, PE::EvaluationError => error
      { "kind" => "rails_formal_implication", "left" => left_source, "right" => right_source,
        "status" => "incomparable", "error" => "#{error.class}: #{error.message}", "witnesses" => [],
        "complete" => false }
    end

    def models(old_model, new_model)
      transitions = transition_diff(old_model, new_model)
      invariants = keyed_diff(old_model.fetch("invariants", []), new_model.fetch("invariants", []), "id")
      states = keyed_diff(state_rows(old_model), state_rows(new_model), "id")
      changed = [states, transitions, invariants].any? { |diff| diff_changed?(diff) }
      comparison_contract = %w[semantics observation_map].to_h do |key|
        old_value = old_model[key]
        new_value = new_model[key]
        [key, { "old" => old_value, "new" => new_value, "changed" => old_value != new_value }]
      end
      contract_changed = comparison_contract.values.any? { |entry| entry.fetch("changed") }
      {
        "schema_version" => 1,
        "kind" => "rails_formal_model_diff",
        "states" => states,
        "transitions" => transitions,
        "invariants" => invariants,
        "comparison_contract" => comparison_contract,
        "scope" => {
          "compared_sections" => %w[states transitions invariants],
          "change_kinds" => %w[added removed changed],
          "structural_change" => changed,
          "comparison_contract_changed" => contract_changed,
          "behavioral_change_evaluated" => false
        },
        "status" => if changed
          "structure_changed"
        elsif contract_changed
          "comparison_contract_changed"
        else
          "no_structural_change"
        end,
        "limitations" => [
          "The structural comparison covers only added, removed, and changed entries in states, transitions, and invariants; unchanged entries do not cause structure_changed.",
          "Semantic version and observation-map changes alter the comparison contract; behavioral change is not evaluated by this report.",
          "A structural change is not automatically a behavioral change; operation/expression diff, replay, or model checking is still required.",
          "Unmodelled behavior and implementation drift are not detected.",
          "The report lists changes, not a semantic equivalence proof."
        ]
      }
    end

    # Compares operation-level guards and state updates. The model shape is:
    # { "operations" => [{ "id", "from", "to", "pre"/"guard", "updates" => {..},
    #                      "outcomes" => [{ "id", "guard", "updates" }] }], ... }
    # Matching is by operation id in the same domain. Unmatched operations are
    # "operability" changes, not silently equated.
    def operations(old_model, new_model, domains: {}, smt: false)
      old_rows = Array(old_model["operations"] || old_model["transitions"])
      new_rows = Array(new_model["operations"] || new_model["transitions"])
      old_groups = old_rows.group_by { |row| operation_key(row) }
      new_groups = new_rows.group_by { |row| operation_key(row) }
      old_by_id = old_groups.transform_values(&:first)
      new_by_id = new_groups.transform_values(&:first)
      rows = []

      (old_by_id.keys | new_by_id.keys).sort.each do |id|
        if old_groups.fetch(id, []).size > 1 || new_groups.fetch(id, []).size > 1
          rows << { "operation" => id, "change" => "incomparable", "reason" => "duplicate operation key" }
          next
        end
        old_row = old_by_id[id]
        new_row = new_by_id[id]
        if old_row.nil?
          rows << { "operation" => id, "change" => "operability_added",
                    "action" => action_descriptor(new_row), "new" => new_row }
        elsif new_row.nil?
          rows << { "operation" => id, "change" => "operability_removed",
                    "action" => action_descriptor(old_row), "old" => old_row }
        else
          rows.concat(compare_operation(id, old_row, new_row, domains, smt: smt))
        end
      end

      evaluation_errors = rows.count { |row| row.fetch("change") == "evaluation_error" }
      update_errors = rows.count { |row| row.fetch("change") == "state_update_unverifiable" }
      incomplete_guards = rows.count { |row| row.fetch("change") == "incomplete" }
      smt_blockers = rows.filter_map do |row|
        status = row.dig("smt", "status")
        next unless %w[solver_unavailable timeout unknown solver_error].include?(status)

        { "operation" => row["operation"], "status" => status }
      end
      blocking = rows.any? do |row|
        %w[incomparable guard_unavailable evaluation_error state_update_unverifiable
           type_mismatch other].include?(row.fetch("change"))
      end
      {
        "schema_version" => 1,
        "kind" => "rails_formal_operation_diff",
        "operations_compared" => (old_by_id.keys & new_by_id.keys).length,
        "operations_only_old" => (old_by_id.keys - new_by_id.keys),
        "operations_only_new" => (new_by_id.keys - old_by_id.keys),
        "differences" => rows,
        "evaluation_error_count" => evaluation_errors,
        "smt_blockers" => smt_blockers,
        "status" => if smt_blockers.any? || evaluation_errors.positive? || update_errors.positive? || incomplete_guards.positive?
          "incomplete"
        elsif blocking
          "incomparable"
        elsif rows.all? { |row| row["change"] == "unchanged" }
          "no_observed_difference"
        else
          "differences_found"
        end,
        "complete" => smt_blockers.empty? && evaluation_errors.zero? && update_errors.zero? && incomplete_guards.zero? && !blocking,
        "change_counts" => rows.group_by { |row| row.fetch("change") }.transform_values(&:length),
        "limitations" => [
          "Guards are evaluated over the supplied finite domains only.",
          "An added or removed operation is a structural operability change; its downstream business effect still needs replay.",
          "State updates are compared syntactically and by evaluated value; unmodelled effects are not detected.",
          "A guard evaluation error or an incomplete SMT check is not a no-change result."
        ]
      }
    end

    # A document diff over named expressions, operations, and invariants. This is
    # the unit consumed by the PR report and by the descriptive/normative spec
    # registry. Unmatched or unparsable items are incomparable, never equal.
    def documents(old_document, new_document, domains: {}, smt: false)
      sections = {
        "expressions" => { "old" => old_document["expressions"], "new" => new_document["expressions"] },
        "invariants" => { "old" => old_document["invariants"], "new" => new_document["invariants"] }
      }
      results = {}
      incomparable = []
      incomplete = []
      sections.each do |name, pair|
        old_rows = Array(pair["old"]).to_h { |row| [row.fetch("id"), row] }
        new_rows = Array(pair["new"]).to_h { |row| [row.fetch("id"), row] }
        compared = (old_rows.keys & new_rows.keys).sort
        delta = compared.map do |id|
          named = domains[id]
          row_domains = named || (domains.values.any? { |value| value.is_a?(Hash) } ? flat_domains(domains) : domains)
          begin
            report = expressions(old_source: old_rows[id].fetch("source"),
                                 new_source: new_rows[id].fetch("source"),
                                 domains: row_domains, smt: smt)
            report.merge("id" => id)
          rescue InvalidDiff => error
            { "schema_version" => 1, "kind" => "rails_formal_semantic_diff", "id" => id,
              "old" => old_rows[id].fetch("source"), "new" => new_rows[id].fetch("source"),
              "status" => "incomplete", "failure_class" => "missing_domain",
              "error" => "#{error.class}: #{error.message}", "domain_size" => 0,
              "witnesses" => [], "witness_count" => 0, "complete" => false }
          end
        end
        (old_rows.keys - new_rows.keys).each do |id|
          incomparable << { "section" => name, "id" => id, "reason" => "removed", "old" => old_rows[id] }
        end
        (new_rows.keys - old_rows.keys).each do |id|
          incomparable << { "section" => name, "id" => id, "reason" => "added", "new" => new_rows[id] }
        end
        delta.each do |item|
          status = item.fetch("status")
          if status == "incomparable"
            incomparable << { "section" => name, "id" => item.fetch("id"), "reason" => "incomparable",
                              "report" => item }
          elsif %w[incomplete unknown unsupported timeout].include?(status)
            incomplete << { "section" => name, "id" => item.fetch("id"), "status" => status,
                            "reason" => item["error"] || item["failure_class"], "report" => item }
          end
          smt_status = item.dig("smt", "status")
          next if smt_status.nil? || COMPLETED_SMT_STATUSES.include?(smt_status)

          incomplete << { "section" => name, "id" => item.fetch("id"), "status" => smt_status,
                          "reason" => "SMT check did not complete", "report" => item }
        end
        results[name] = delta
      end

      op_report = operations(old_document, new_document, domains: flat_domains(domains), smt: smt)
      if op_report.fetch("status") == "incomparable"
        incomparable << { "section" => "operations", "reason" => "incomparable",
                          "report" => op_report }
      elsif %w[incomplete unknown unsupported timeout].include?(op_report.fetch("status"))
        incomplete << { "section" => "operations", "status" => op_report.fetch("status"),
                        "reason" => op_report["error"] || op_report["smt_blockers"], "report" => op_report }
      end

      layer_status = {
        "expressions" => aggregate_layer_status(results.fetch("expressions")),
        "invariants" => aggregate_layer_status(results.fetch("invariants")),
        "operations" => op_report.fetch("status")
      }
      delta_status = if incomparable.any? || layer_status.values.include?("incomparable")
        "incomparable"
      elsif incomplete.any? || layer_status.values.any? { |value| %w[incomplete unknown unsupported timeout].include?(value) }
        "incomplete"
      elsif results.values.flatten.any? { |item| item.fetch("status") == "differences_found" || item.dig("smt", "status") == "distinguishable" } ||
            op_report.fetch("status") == "differences_found"
        "differences_found"
      elsif layer_status.values.all? { |value| value == "no_observed_difference" }
        "no_observed_difference"
      else
        "incomplete"
      end
      {
        "schema_version" => 1,
        "kind" => "rails_formal_document_diff",
        "expressions" => results.fetch("expressions"),
        "invariants" => results.fetch("invariants"),
        "operations" => op_report,
        "incomparable_changes" => incomparable,
        "incomplete_changes" => incomplete,
        "layer_status" => layer_status,
        "status" => delta_status,
        "complete" => %w[differences_found no_observed_difference].include?(delta_status),
        "limitations" => [
          "Named items are matched only by id; renamed requirements are reported as removed+added rather than guessed.",
          "The finite domains supplied by the caller bound every conclusion.",
          "An incomplete item, an evaluation error, or an unfinished SMT check blocks a no-change conclusion.",
          "No-change means no observed difference; it is not a universal equivalence proof."
        ]
      }
    end

    # Compares the same relative contract path from two distinct checkouts.
    # Each document is loaded from its own checkout root; a missing file, path
    # escape, identical root, or schema mismatch blocks a no-change result
    # instead of silently comparing against the wrong checkout or fixture.
    def checkouts(base_checkout: nil, head_checkout: nil, contract_path: nil, contract: nil,
                  base_root: nil, head_root: nil, old_checkout: nil, new_checkout: nil,
                  contract_file: nil, domains: {}, smt: false, pr_report: false, report: nil,
                  dependencies: [], assumptions: { "old" => [], "new" => [] },
                  replay: nil, base: nil, head: nil, required_checks: {},
                  source_spans: nil, rails_witness: nil, allowed_spec_change: nil,
                  unverified_scope: [], **unknown_keywords)
      unless unknown_keywords.empty?
        raise ArgumentError, "unknown checkout comparison options: #{unknown_keywords.keys.join(', ')}"
      end

      requested_path = contract_path || contract || contract_file
      if base_checkout.nil? && base_root.nil? && old_checkout.nil? && base && File.directory?(base.to_s)
        base_checkout = base
        base = nil
      end
      if head_checkout.nil? && head_root.nil? && new_checkout.nil? && head && File.directory?(head.to_s)
        head_checkout = head
        head = nil
      end
      base_checkout ||= base_root || old_checkout
      head_checkout ||= head_root || new_checkout
      comparison, old_document, new_document = load_checkout_contracts(
        base_checkout, head_checkout, requested_path
      )
      effective_base = base || comparison.dig("base", "revision")
      effective_head = head || comparison.dig("head", "revision")
      diff = if comparison.fetch("status") == "compared"
        result = documents(old_document, new_document, domains: domains, smt: smt)
        result["base"] = effective_base
        result["head"] = effective_head
        result["checkout_comparison"] = comparison
        result
      else
        blocked_checkout_diff(comparison, effective_base, effective_head)
      end
      resolved_spans = if source_spans.nil?
        nil
      else
        resolve_source_spans(base_checkout, head_checkout, source_spans)
      end
      if resolved_spans
        diff["source_spans"] = resolved_spans.fetch("items")
        diff["source_spans_status"] = resolved_spans.fetch("status")
        diff["source_span_problems"] = resolved_spans.fetch("problems") unless resolved_spans.fetch("problems").empty?
      end

      wants_pr = pr_report == true || %w[pr pr_report].include?(report.to_s)
      return diff unless wants_pr

      result = self.pr_report(
        old_document || {}, new_document || {}, domains: domains, dependencies: dependencies,
        assumptions: assumptions, replay: replay, base: effective_base, head: effective_head,
        smt: smt, required_checks: required_checks, diff: diff,
        source_spans: resolved_spans, rails_witness: rails_witness,
        allowed_spec_change: allowed_spec_change, unverified_scope: unverified_scope
      )
      result["checkout_comparison"] = comparison
      result
    end

    def compare_checkouts(**options)
      checkouts(**options)
    end

    def checkout_documents(**options)
      checkouts(**options)
    end

    def load_checkout_contracts(base_checkout, head_checkout, requested_path)
      problems = []
      failure_class = nil
      base_info = checkout_root_info(base_checkout, "base", problems)
      head_info = checkout_root_info(head_checkout, "head", problems)
      separate = !base_info["realpath"].nil? && !head_info["realpath"].nil? &&
                 !same_checkout_path?(base_info["realpath"], head_info["realpath"])
      if !base_info["realpath"].nil? && !head_info["realpath"].nil? && !separate
        problems << "base and head checkouts must be different directories"
        failure_class ||= "checkout_not_separate"
      end
      relative = normalize_contract_path(requested_path, problems)
      failure_class ||= "invalid_contract_path" if relative.nil?

      old_document = nil
      new_document = nil
      if relative && base_info["exists"]
        loaded = read_checkout_contract(base_info["realpath"], relative, "base", problems)
        if loaded
          old_document, base_info["contract_sha256"] = loaded
          base_info["contract_read"] = true
          base_info["schema_version"] = old_document["schema_version"]
        end
      end
      if relative && head_info["exists"]
        loaded = read_checkout_contract(head_info["realpath"], relative, "head", problems)
        if loaded
          new_document, head_info["contract_sha256"] = loaded
          head_info["contract_read"] = true
          head_info["schema_version"] = new_document["schema_version"]
        end
      end
      if old_document && new_document &&
         old_document["schema_version"] != new_document["schema_version"]
        problems << "contract schema_version mismatch: base=#{old_document['schema_version'].inspect} " \
                    "head=#{new_document['schema_version'].inspect}"
        failure_class ||= "contract_schema_mismatch"
      end

      status = if problems.empty?
        "compared"
      elsif failure_class == "contract_schema_mismatch"
        "incomparable"
      else
        "incomplete"
      end
      base_public = base_info.reject { |key, _value| key == "realpath" }
      head_public = head_info.reject { |key, _value| key == "realpath" }
      comparison = {
        "schema_version" => 1,
        "kind" => "rails_formal_checkout_contract_comparison",
        "status" => status,
        "complete" => status == "compared",
        "failure_class" => problems.empty? ? nil : (failure_class || "checkout_contract_error"),
        "contract_path" => relative,
        "same_relative_contract" => !relative.nil?,
        "separate_checkouts" => separate,
        "same_schema_version" => if old_document && new_document
          old_document["schema_version"] == new_document["schema_version"]
        end,
        "contracts_identical" => if base_info["contract_sha256"] && head_info["contract_sha256"]
          base_info["contract_sha256"] == head_info["contract_sha256"]
        end,
        "base" => base_public,
        "head" => head_public,
        "problems" => problems.uniq,
        "limitations" => [
          "Each document is loaded from its own checkout root using the same relative contract path.",
          "Git revisions are recorded when available; an unversioned directory is not treated as proof of commit identity.",
          "Comparison remains bounded by the supplied finite domains and the contract sections supported by documents()."
        ]
      }
      [comparison, old_document, new_document]
    end

    def checkout_root_info(root, label, problems)
      raw = root.to_s
      if raw.strip.empty? || !File.directory?(raw)
        problems << "#{label} checkout directory is missing or not a directory"
        return {
          "exists" => false, "realpath" => nil, "revision" => nil, "dirty" => nil,
          "git_checkout" => false, "revision_verified" => false,
          "contract_sha256" => nil, "contract_read" => false
        }
      end
      real = File.realpath(raw)
      revision, dirty, git_ok = git_checkout_state(real)
      {
        "exists" => true, "realpath" => real, "revision" => revision, "dirty" => dirty,
        "git_checkout" => git_ok, "revision_verified" => git_ok && !revision.nil?,
        "contract_sha256" => nil, "contract_read" => false
      }
    end

    def git_checkout_state(root)
      revision_output, _error, revision_status = Open3.capture3("git", "-C", root, "rev-parse", "HEAD")
      return [nil, nil, false] unless revision_status.success?

      status_output, _status_error, status_status = Open3.capture3(
        "git", "-C", root, "status", "--porcelain", "--untracked-files=no"
      )
      dirty = status_status.success? ? !status_output.strip.empty? : nil
      [revision_output.strip, dirty, true]
    rescue SystemCallError
      [nil, nil, false]
    end

    def same_checkout_path?(left, right)
      normalize_compare_path(left) == normalize_compare_path(right)
    end

    def normalize_compare_path(path)
      key = File.expand_path(path).tr("\\", "/").sub(%r{/\z}, "")
      File::ALT_SEPARATOR ? key.downcase : key
    end

    def normalize_contract_path(path, problems)
      raw = path.to_s
      if raw.strip.empty?
        problems << "contract path is required"
        return nil
      end
      normalized = raw.tr("\\", "/")
      if Pathname.new(raw).absolute? || normalized.match?(%r{\A[A-Za-z]:/})
        problems << "contract path must be relative to each checkout: #{normalized}"
        return nil
      end
      cleaned = Pathname.new(normalized).cleanpath.to_s
      if cleaned == "." || cleaned == ".." || cleaned.start_with?("../")
        problems << "contract path escapes the checkout root: #{normalized}"
        return nil
      end
      cleaned
    end

    def read_checkout_contract(root, relative_path, label, problems)
      candidate = File.expand_path(relative_path, root)
      unless within_checkout_root?(candidate, root)
        problems << "#{label} contract path resolves outside the checkout root: #{relative_path}"
        return nil
      end
      unless File.file?(candidate)
        problems << "#{label} contract file is missing: #{relative_path}"
        return nil
      end
      real = File.realpath(candidate)
      unless within_checkout_root?(real, root)
        problems << "#{label} contract path escapes the checkout root through a symbolic link: #{relative_path}"
        return nil
      end
      bytes = File.binread(real)
      content = bytes.dup.force_encoding("UTF-8")
      content = content.delete_prefix("\uFEFF")
      document = JSON.parse(content)
      unless document.is_a?(Hash)
        problems << "#{label} contract must be a JSON object: #{relative_path}"
        return nil
      end
      [document, Digest::SHA256.hexdigest(bytes)]
    rescue SystemCallError, JSON::ParserError, EncodingError => error
      problems << "#{label} contract could not be loaded: #{relative_path} (#{error.class}: #{error.message})"
      nil
    end

    def within_checkout_root?(candidate, root)
      candidate_key = normalize_compare_path(candidate)
      root_key = normalize_compare_path(root)
      candidate_key.start_with?("#{root_key}/")
    end

    def blocked_checkout_diff(comparison, base, head)
      status = comparison.fetch("status")
      issue = {
        "section" => "checkout_contract",
        "reason" => comparison["failure_class"] || "checkout_contract_error",
        "status" => status,
        "contract_path" => comparison["contract_path"],
        "problems" => comparison["problems"]
      }
      {
        "schema_version" => 1,
        "kind" => "rails_formal_document_diff",
        "base" => base,
        "head" => head,
        "expressions" => [],
        "invariants" => [],
        "operations" => {
          "schema_version" => 1,
          "kind" => "rails_formal_operation_diff",
          "operations_compared" => 0,
          "operations_only_old" => [],
          "operations_only_new" => [],
          "differences" => [],
          "evaluation_error_count" => 0,
          "smt_blockers" => [],
          "status" => status,
          "complete" => false,
          "change_counts" => {},
          "limitations" => ["Checkout contract comparison did not produce a loadable pair of documents."]
        },
        "incomparable_changes" => status == "incomparable" ? [issue] : [],
        "incomplete_changes" => status == "incomplete" ? [issue] : [],
        "layer_status" => {
          "expressions" => status,
          "invariants" => status,
          "operations" => status
        },
        "status" => status,
        "complete" => false,
        "failure_class" => comparison["failure_class"],
        "checkout_comparison" => comparison,
        "limitations" => [
          "No semantic change conclusion is drawn when the base/head checkout contract could not be compared.",
          "Missing contract files, path escapes, identical checkout roots, and schema mismatches are blockers, not no-change results."
        ]
      }
    end

    # PR-oriented report. It separates model-only differences from differences
    # that were replayed against the implementation, and surfaces unverified
    # dependencies, changed assumptions, and incomplete lower layers instead of
    # hiding them in prose. `required_checks` can mark SMT/replay as mandatory;
    # a missing mandatory check blocks a safe-merge recommendation.
    def pr_report(old_document, new_document, domains: {}, dependencies: [], assumptions: { "old" => [], "new" => [] },
                  replay: nil, base: nil, head: nil, smt: false, required_checks: {}, diff: nil,
                  source_spans: nil, rails_witness: nil, allowed_spec_change: nil, unverified_scope: [])
      docs = [old_document, new_document]
      explicit_model = diff && diff["kind"] == "rails_formal_model_diff"
      has_structure = docs.any? do |doc|
        doc.key?("states") || doc.key?("transitions") ||
          Array(doc["invariants"]).any? { |row| !row.key?("source") }
      end
      model_diff = models(old_document, new_document) if explicit_model || has_structure
      behavioral_input = docs.any? do |doc|
        %w[operations expressions].any? { |key| Array(doc[key]).any? } ||
          Array(doc["invariants"]).any? { |row| row.key?("source") }
      end
      if explicit_model || (model_diff && !diff && !behavioral_input)
        diff = model_diff.merge("incomparable_changes" => [], "incomplete_changes" => [],
                                "layer_status" => { "structure" => model_diff.fetch("status") })
      end
      diff ||= documents(old_document, new_document, domains: domains, smt: smt)
      diff_status = diff.fetch("status")
      old_assumptions = Array(assumptions["old"]).map(&:to_s)
      new_assumptions = Array(assumptions["new"]).map(&:to_s)
      added_assumptions = new_assumptions - old_assumptions
      removed_assumptions = old_assumptions - new_assumptions
      assumption_changed = added_assumptions.any? || removed_assumptions.any?
      dependency_rows = Array(dependencies).map do |dependency|
        row = dependency.is_a?(String) ? { "id" => dependency } : dependency.dup
        row["verified"] = row["verified"] == true
        row["status"] = row["verified"] ? "verified" : "unverified"
        row
      end
      unverified = dependency_rows.reject { |row| row.fetch("verified") }
      span_report = normalize_source_spans(source_spans)
      witness_report = rails_witness.nil? ? nil : normalize_rails_witness(rails_witness)
      replay_doc = if !replay.nil?
        normalize_replay(replay)
      elsif witness_report
        witness_report
      else
        normalize_replay(nil)
      end
      replay_verified = replay_doc.fetch("status") == "performed" && replay_doc.fetch("verified") == true
      witness_verified = witness_report.nil? || witness_report.fetch("verified") == true
      spans_complete = span_report.nil? || span_report.fetch("status") == "resolved"
      spec_change = normalize_spec_change(allowed_spec_change)
      smt_required = required_checks["smt"] == true || required_checks[:smt] == true
      replay_required = required_checks["replay"] == true || required_checks[:replay] == true
      quint_required = required_checks["quint"] == true || required_checks[:quint] == true
      spans_required = required_checks["source_spans"] == true || required_checks[:source_spans] == true
      witness_required = required_checks["rails_witness"] == true || required_checks[:rails_witness] == true
      spans_complete = false if spans_required && span_report.nil?
      witness_verified = false if witness_required && witness_report.nil?
      quint_status = (required_checks["quint_status"] || required_checks[:quint_status] || "not_run").to_s
      quint_complete = !quint_required || %w[verified executed consistent].include?(quint_status)
      model_only = []
      confirmed = []
      if diff_status == "differences_found"
        attach_spans = lambda do |entry, item_id|
          spans = spans_for_item(span_report, item_id)
          spans.empty? ? entry : entry.merge("source_spans" => spans)
        end
        Array(diff.dig("operations", "differences")).each do |change|
          entry = attach_spans.call(
            { "operation" => change.fetch("operation"), "change" => change.fetch("change"),
              "action" => change["action"], "witness" => change["witness"] },
            change.fetch("operation")
          )
          entry["environment"] = change["environment"] if change.key?("environment")
          match = replay_doc.fetch("diffs").find { |item| replay_matches?(item, change) }
          if replay_verified && match
            confirmed << entry.merge("replay_verified" => true, "replay_evidence" => match)
          else
            model_only << entry.merge("replay_verified" => false)
          end
        end
        diff.fetch("expressions", []).each do |report|
          next unless report.fetch("status") == "differences_found"

          Array(report["witnesses"]).first(5).each do |witness|
            entry = attach_spans.call(
              { "expression" => report.fetch("id"), "environment" => witness.fetch("environment"),
                "old" => witness["old"], "new" => witness["new"], "change" => witness["change"] },
              report.fetch("id")
            )
            match = replay_doc.fetch("diffs").find { |item| replay_matches?(item, entry) }
            if replay_verified && match
              confirmed << entry.merge("replay_verified" => true, "replay_evidence" => match)
            else
              model_only << entry.merge("replay_verified" => false)
            end
          end
        end
        diff.fetch("expressions", []).each do |report|
          smt_report = report["smt"]
          next unless smt_report.is_a?(Hash) && smt_report["status"] == "distinguishable"

          witness = smt_report["witness"] || {}
          entry = attach_spans.call(
            { "expression" => report.fetch("id"), "environment" => witness, "old" => nil, "new" => nil,
              "change" => "distinguishable_outside_finite_domain", "method" => "smt" },
            report.fetch("id")
          )
          next if confirmed.any? { |item| item["expression"] == entry["expression"] && item["environment"] == entry["environment"] }

          match = replay_doc.fetch("diffs").find { |item| replay_matches?(item, entry) }
          if replay_verified && match
            confirmed << entry.merge("replay_verified" => true, "replay_evidence" => match)
          else
            model_only << entry.merge("replay_verified" => false)
          end
        end
      end
      unverified_smt = diff.fetch("expressions", []).filter_map do |report|
        status = report.dig("smt", "status")
        if status.nil?
          next unless smt_required

          { "expression" => report.fetch("id"), "status" => "not_requested",
            "reason" => "SMT was required but no SMT check was requested" }
        elsif COMPLETED_SMT_STATUSES.include?(status)
          next
        else
          { "expression" => report.fetch("id"), "status" => status, "reason" => report.dig("smt", "reason") }
        end
      end
      required_smt_unmet = smt_required && (unverified_smt.any? || !smt)
      required_replay_unmet = replay_required && !replay_verified
      checks = {
        "semantic_diff" => diff_status,
        "smt_requested" => smt,
        "smt_required" => smt_required,
        "smt_complete" => unverified_smt.empty?,
        "quint_required" => quint_required,
        "quint_status" => quint_status,
        "quint_complete" => quint_complete,
        "replay_required" => replay_required,
        "replay_verified" => replay_verified,
        "rails_witness_required" => witness_required,
        "rails_witness_verified" => witness_verified,
        "source_spans_required" => spans_required,
        "source_spans_complete" => spans_complete,
        "spec_change_status" => spec_change.fetch("status"),
        "spec_change_allowed" => spec_change.fetch("allowed"),
        "assumption_changes" => assumption_changed,
        "required_checks_met" => !required_smt_unmet && !required_replay_unmet && quint_complete &&
                                 spans_complete && witness_verified
      }
      scope_entries = normalize_unverified_scope(unverified_scope)
      if span_report
        span_report.fetch("problems").each do |problem|
          scope_entries << { "kind" => "source_span", "reason" => problem }
        end
        span_report.fetch("items").each do |item|
          [["old", item["old"]], ["new", item["new"]]].each do |side, span|
            next if span.is_a?(Hash) && span["status"] == "resolved"

            scope_entries << { "kind" => "source_span", "id" => item["id"], "side" => side,
                               "reason" => span.is_a?(Hash) ? span["reason"].to_s : "unresolved source span" }
          end
        end
      end
      unverified.each do |dependency|
        scope_entries << { "kind" => "dependency", "id" => dependency["id"],
                           "reason" => "dependency is not verified" }
      end
      if assumption_changed
        scope_entries << { "kind" => "assumption",
                           "reason" => "added=#{added_assumptions.join('; ')} removed=#{removed_assumptions.join('; ')}" }
      end
      if %w[incomparable incomplete unknown unsupported timeout].include?(diff_status)
        scope_entries << { "kind" => "semantic_diff", "status" => diff_status,
                           "reason" => "lower comparison layer did not establish a complete result" }
      end
      unless smt
        scope_entries << { "kind" => "smt", "status" => "not_run",
                           "reason" => "SMT check was not requested; finite enumeration only" }
      end
      unless quint_required && %w[verified executed consistent].include?(quint_status)
        scope_entries << { "kind" => "quint", "status" => quint_status,
                           "reason" => "Quint model check is not verified for this comparison" }
      end
      unless witness_verified
        scope_entries << { "kind" => "rails_witness", "status" => witness_report ? witness_report["status"] : "not_performed",
                           "reason" => witness_report ? witness_report.fetch("problems").join("; ") : "no real Rails witness was supplied" }
      end
      if model_only.any?
        scope_entries << { "kind" => "implementation_replay",
                           "reason" => "#{model_only.length} model-only difference(s) were not confirmed by a real implementation witness" }
      end
      scope_entries << { "kind" => "finite_domain",
                         "reason" => "comparison is bounded by the supplied finite domains and supported contract sections; it is not a universal proof" }
      if model_diff
        scope_entries << { "kind" => "model_structure", "status" => model_diff.fetch("status"),
                           "reason" => "Structural comparison does not establish behavioral equivalence." }
      end
      scope_entries = scope_entries.uniq

      status = if diff_status == "incomparable"
        "blocked_incomparable"
      elsif INCOMPLETE_STATUSES.include?(diff_status)
        "blocked_incomplete"
      elsif unverified.any?
        "review_required_unverified_dependencies"
      elsif required_smt_unmet || required_replay_unmet || !quint_complete || !spans_complete || !witness_verified
        "blocked_incomplete"
      elsif diff_status == "differences_found"
        confirmed.any? ? "review_required_replayed_differences" : "review_required_model_only"
      elsif assumption_changed
        "review_required_assumption_changes"
      elsif unverified_smt.any?
        "review_required_unverified_smt"
      elsif model_diff
        "review_required_model_structure"
      elsif diff_status == "no_observed_difference"
        "no_semantic_change_observed"
      else
        "blocked_incomplete"
      end
      merge = if status.start_with?("blocked")
        "blocked"
      elsif status == "review_required_unverified_dependencies"
        if model_only.any? && !replay_verified
          "inspect_and_replay_before_merge"
        else
          "human_review_required"
        end
      elsif status == "review_required_model_only"
        "inspect_and_replay_before_merge"
      elsif status.start_with?("review_required")
        "human_review_required"
      elsif status == "no_semantic_change_observed"
        "no_semantic_blocker_observed"
      else
        "blocked"
      end
      {
        "schema_version" => 1,
        "kind" => "rails_formal_semantic_diff_pr_report",
        "base" => base,
        "head" => head,
        "status" => status,
        "semantic_diff" => diff,
        "model_diff" => model_diff,
        "semantic_changes" => Array(diff.dig("operations", "differences")),
        "incomparable_changes" => diff.fetch("incomparable_changes"),
        "incomplete_changes" => diff.fetch("incomplete_changes"),
        "layer_status" => diff.fetch("layer_status"),
        "source_spans" => span_report,
        "unverified_dependencies" => unverified,
        "dependencies" => dependency_rows,
        "assumption_changes" => {
          "added" => added_assumptions,
          "removed" => removed_assumptions,
          "unchanged" => old_assumptions & new_assumptions
        },
        "assumption_impact" => {
          "review_required" => assumption_changed,
          "reason" => "An added or removed assumption changes the scope of every dependent comparison."
        },
        "spec_change" => spec_change,
        "allowed_spec_change" => spec_change.fetch("allowed"),
        "unverified_scope" => scope_entries,
        "implementation_replay" => replay_doc,
        "rails_witness" => witness_report,
        "replay_integrity" => replay_doc.fetch("integrity"),
        "checks" => checks,
        "semantic_change_observed" => diff_status == "differences_found",
        "no_change_proven" => model_diff.nil? && diff_status == "no_observed_difference" &&
                              checks.fetch("required_checks_met") && !assumption_changed && unverified.empty?,
        "smt_checks" => diff.fetch("expressions", []).to_h { |report| [report.fetch("id"), report["smt"]] }.compact,
        "unverified_smt_checks" => unverified_smt,
        "model_only_differences" => model_only,
        "implementation_confirmed_differences" => confirmed,
        "merge_recommendation" => merge,
        "safe_merge_recommended" => merge == "no_semantic_blocker_observed",
        "limitations" => [
          "This report compares the supplied model documents; it is not a whole-program equivalence proof.",
          "Model-only differences are not implementation bugs until replay confirms them.",
          "A replay without commit, trace/command, and concrete per-difference input evidence is not `performed`.",
          "Unverified dependencies and incomplete layers keep the report in review or blocked, even when no witness was found.",
          "An added or removed assumption changes comparison scope and blocks a no-change conclusion until reviewed.",
          "SMT witnesses are relative to the observed domain with boundary values and do not prove implementation reachability.",
          "Source spans bind each reported item to old and new checkout files, but do not prove reachability or whole-program equivalence.",
          "A spec-change assessment records whether a change was declared acceptable; it never replaces human review."
        ]
      }
    end

    def to_markdown(report)
      lines = ["# Semantic Diff", "", "- **Status**: `#{report.fetch('status')}`"]
      if report["checkout_comparison"].is_a?(Hash)
        comparison = report.fetch("checkout_comparison")
        base = comparison.fetch("base", {})
        head = comparison.fetch("head", {})
        lines.concat([
          "- **Contract path**: `#{comparison['contract_path']}`",
          "- **Checkout comparison**: `#{comparison['status']}`",
          "- **Base revision**: `#{base['revision'] || 'unversioned'}` (sha256 `#{base['contract_sha256'] || 'unavailable'}`)",
          "- **Head revision**: `#{head['revision'] || 'unversioned'}` (sha256 `#{head['contract_sha256'] || 'unavailable'}`)"
        ])
        Array(comparison["problems"]).each { |problem| lines << "- **Checkout problem**: #{problem}" }
      end
      if report["spec_change"].is_a?(Hash)
        spec = report.fetch("spec_change")
        lines.concat([
          "", "## Spec change assessment", "",
          "- **Status**: `#{spec['status']}`",
          "- **Allowed**: `#{spec['allowed']}`",
          "- **Reason**: #{spec['reason']}",
          "- **Approval reference**: `#{spec['approval_ref'] || 'none'}`"
        ])
      end
      if report["source_spans"].is_a?(Hash)
        spans = report.fetch("source_spans")
        lines.concat(["", "## Source spans (base/head)", "",
                      "- **Status**: `#{spans['status']}`",
                      "- **Items**: #{Array(spans['items']).length}"])
        Array(spans["problems"]).each { |problem| lines << "- **Span problem**: #{problem}" }
        unless Array(spans["items"]).empty?
          lines.concat(["", "| Item | Role | Old | New | Status |", "|---|---|---|---|---|"])
          spans.fetch("items").each do |item|
            old_span = item["old"] || {}
            new_span = item["new"] || {}
            lines << "| #{item['id']} | #{item['role']} | #{old_span['path']}:#{old_span['start_line'] || old_span['line']} (sha256 `#{old_span['sha256']}`) | #{new_span['path']}:#{new_span['start_line'] || new_span['line']} (sha256 `#{new_span['sha256']}`) | #{item['status']} |"
          end
        end
      end
      if report["rails_witness"].is_a?(Hash)
        witness = report.fetch("rails_witness")
        lines.concat(["", "## Real Rails witness", "",
                      "- **Status**: `#{witness['status']}`",
                      "- **Verified**: `#{witness['verified']}`",
                      "- **Provenance**: `#{witness.dig('integrity', 'provenance')}`",
                      "- **Implementation commit**: `#{witness.dig('integrity', 'implementation_commit')}`",
                      "- **Model commit**: `#{witness.dig('integrity', 'model_commit')}`",
                      "- **Trace sha256**: `#{witness.dig('integrity', 'trace_sha256')}`",
                      "- **Operation sequence**: `#{Array(witness['sequence']).inspect}`"])
        Array(witness["commands"]).each do |command|
          lines << "- **Command**: `#{Array(command['command']).join(' ')}` (exit `#{command['exit_status']}`, timed_out `#{command['timed_out']}`)"
        end
        Array(witness["problems"]).each { |problem| lines << "- **Witness problem**: #{problem}" }
        Array(witness["diffs"]).each do |diff|
          lines << "- **Witness diff**: `#{diff['operation'] || diff['action'] || diff['expression']}` `#{diff['change']}` input `#{diff['environment'].inspect}` expected `#{diff['expected'].inspect}` actual `#{diff['actual'].inspect}`"
        end
      end
      if report["witness_count"]
        lines.concat(["- **Domain size**: #{report['domain_size']}", "- **Witnesses**: #{report['witness_count']}", ""])
        if report.fetch("witnesses").empty?
          if report["status"] == "no_observed_difference"
            lines << "No difference was observed in the supplied domain."
          else
            lines << "No difference conclusion was reached (status: `#{report['status'] || 'unknown'}`)."
          end
        else
          lines.concat(["| Environment | Old | New | Change |", "|---|---|---|---|"])
          report.fetch("witnesses").each do |witness|
            lines << "| `#{witness.fetch('environment')}` | `#{witness['old'].inspect}` | `#{witness['new'].inspect}` | #{witness['change']} |"
          end
        end
      end
      structure = report["kind"] == "rails_formal_model_diff" ? report : report["model_diff"]
      if structure && structure["scope"].is_a?(Hash)
        scope = structure.fetch("scope")
        lines.concat(["", "## Comparison scope", "",
                      "- **Compared sections**: #{Array(scope['compared_sections']).join(', ')}",
                      "- **Change kinds**: #{Array(scope['change_kinds']).join(', ')}",
                      "- **Structural change detected**: `#{scope['structural_change']}`",
                      "- **Comparison contract changed**: `#{scope['comparison_contract_changed']}`",
                      "- **Behavioral change evaluated**: `#{scope['behavioral_change_evaluated']}`"])
      end
      if structure
        { "states" => "State changes", "transitions" => "Transition changes",
          "invariants" => "Invariant changes" }.each do |section, heading|
          lines.concat(["", "## #{heading}", "", "```json", JSON.pretty_generate(structure.fetch(section)), "```"])
        end
        if structure["comparison_contract"]
          lines.concat(["", "## Comparison contract", "", "```json",
                        JSON.pretty_generate(structure.fetch("comparison_contract")), "```"])
        end
      elsif report["transitions"]
        lines.concat(["", "## Transition changes", "", "```json", JSON.pretty_generate(report.fetch("transitions")), "```"])
      end
      if report["differences"]
        lines.concat(["", "## Operation changes", "",
                      "| Operation | Change | Action | Witness |", "|---|---|---|---|"])
        report.fetch("differences").each do |row|
          lines << "| #{row['operation']} | #{row['change']} | `#{row['action'].inspect}` | `#{row['witness'].inspect}` |"
        end
      end
      if report["merge_recommendation"]
        lines.concat(["", "## PR summary", "", "- **Merge recommendation**: `#{report['merge_recommendation']}`",
                      "- **Model-only differences**: #{report['model_only_differences'].length}",
                      "- **Implementation-confirmed differences**: #{report['implementation_confirmed_differences'].length}",
                      "- **Unverified dependencies**: #{report['unverified_dependencies'].length}"])
        if report["incomparable_changes"].any?
          lines.concat(["", "### Incomparable changes", ""])
          report.fetch("incomparable_changes").each { |item| lines << "- #{item.inspect}" }
        end
        if Array(report["incomplete_changes"]).any?
          lines.concat(["", "### Incomplete / unverified layers", ""])
          report.fetch("incomplete_changes").each { |item| lines << "- #{item.inspect}" }
        end
        if report["checks"].is_a?(Hash)
          lines.concat(["", "### Required checks", ""])
          report.fetch("checks").each { |key, value| lines << "- **#{key}**: `#{value}`" }
        end
        changes = report.fetch("assumption_changes")
        lines.concat(["", "### Assumption changes", "",
                      "- Added: #{changes.fetch('added').empty? ? 'none' : changes.fetch('added').join('; ')}",
                      "- Removed: #{changes.fetch('removed').empty? ? 'none' : changes.fetch('removed').join('; ')}"])
        scope = Array(report["unverified_scope"])
        lines.concat(["", "### Unverified scope", ""])
        if scope.empty?
          lines << "- none recorded"
        else
          scope.each do |entry|
            if entry.is_a?(Hash)
              label = [entry["kind"], entry["id"], entry["status"], entry["side"]].compact.join(":")
              lines << "- `#{label}` #{entry['reason']}"
            else
              lines << "- #{entry}"
            end
          end
        end
      end
      lines.concat(["", "## Limitations", ""])
      Array(report["limitations"]).each { |item| lines << "- #{item}" }
      lines << ""
      lines.join("\n")
    end

    def cartesian(variables, domains)
      return [{}] if variables.empty?

      head, *tail = variables
      tail_rows = cartesian(tail, domains)
      domains.fetch(head).flat_map do |value|
        tail_rows.map { |row| row.merge(head => value) }
      end
    end

    # Domains may be nested per expression/operation. Operation comparison sees
    # the union of the scalar variable domains, while a named entry still uses
    # its own nested domain first.
    def flat_domains(domains)
      scalar = domains.reject { |_key, value| value.is_a?(Hash) }
      nested = domains.values.select { |value| value.is_a?(Hash) }.reduce({}) { |acc, row| acc.merge(row) }
      scalar.merge(nested)
    end

    def evaluate(node, environment)
      PE.evaluate(node, environment)
    rescue PE::EvaluationError
      :evaluation_error
    end

    def classify(old_value, new_value)
      return "evaluation_error" if old_value == :evaluation_error || new_value == :evaluation_error

      case old_value
      when true, false
        return "type_mismatch" unless new_value == true || new_value == false
        return "unchanged" if old_value == new_value

        old_value ? "allow_to_deny" : "deny_to_allow"
      when Numeric
        return "type_mismatch" unless new_value.instance_of?(old_value.class)

        old_value == new_value ? "unchanged" : "value_changed"
      when Set
        return "type_mismatch" unless new_value.is_a?(Set)

        PE.expect_set(old_value)
        PE.expect_set(new_value)
        if !old_value.empty? && !new_value.empty? && PE.set_member_type(old_value.first) != PE.set_member_type(new_value.first)
          return "type_mismatch"
        end
        old_value == new_value ? "unchanged" : "set_changed"
      when String
        return "type_mismatch" unless new_value.is_a?(String)

        old_value == new_value ? "unchanged" : "other"
      else
        "other"
      end
    rescue PE::TypeMismatch
      "type_mismatch"
    end

    def aggregate_layer_status(reports)
      statuses = reports.map { |report| report.fetch("status") }
      return "incomparable" if statuses.include?("incomparable")
      return "incomplete" if statuses.any? { |status| INCOMPLETE_STATUSES.include?(status) }
      return "differences_found" if statuses.include?("differences_found") ||
                                    reports.any? { |report| report.dig("smt", "status") == "distinguishable" }
      return "incomplete" if reports.any? do |report|
        status = report.dig("smt", "status")
        status && !COMPLETED_SMT_STATUSES.include?(status)
      end

      "no_observed_difference"
    end

    def diff_changed?(diff)
      %w[added removed changed].any? { |key| Array(diff[key]).any? }
    end

    def state_rows(model)
      Array(model["states"]).map do |state|
        state.is_a?(Hash) && state.key?("id") ? state : { "id" => state }
      end
    end

    def transition_diff(old_model, new_model)
      old_rows = Array(old_model["transitions"])
      new_rows = Array(new_model["transitions"])
      old_counts = old_rows.tally
      new_counts = new_rows.tally
      {
        "added" => new_counts.flat_map { |row, count| [row] * [count - old_counts.fetch(row, 0), 0].max },
        "removed" => old_counts.flat_map { |row, count| [row] * [count - new_counts.fetch(row, 0), 0].max },
        "unchanged" => old_counts.flat_map { |row, count| [row] * [count, new_counts.fetch(row, 0)].min }
      }
    end

    def keyed_diff(old_rows, new_rows, key)
      old_by_key = old_rows.to_h { |row| [row.fetch(key), row] }
      new_by_key = new_rows.to_h { |row| [row.fetch(key), row] }
      if old_by_key.size != old_rows.size || new_by_key.size != new_rows.size
        raise InvalidDiff, "duplicate model #{key} prevents an unambiguous structural comparison"
      end
      {
        "added" => (new_by_key.keys - old_by_key.keys),
        "removed" => (old_by_key.keys - new_by_key.keys),
        "changed" => (old_by_key.keys & new_by_key.keys).reject { |id| old_by_key[id] == new_by_key[id] }
      }
    end

    # Optional Z3 check for the same two expressions. Kept separate so a missing
    # solver is an explicit tool status, not an implicit pass.
    def smt_difference(old_source, new_source, domains)
      return { "status" => "domain_not_supplied", "reason" => "SMT needs at least one variable domain" } if domains.empty?

      require_relative "policy_expression_distinguisher"
      facts = facts_from_domains(domains)
      PolicyExpressionDistinguisher.distinguish(facts, old_source, new_source, integer_domain: :observed_with_boundaries)
    rescue LoadError, StandardError => error
      { "status" => "solver_unavailable", "reason" => "#{error.class}: #{error.message}" }
    end

    def smt_implication(left_source, right_source, domains)
      require_relative "policy_expression_distinguisher"
      facts = facts_from_domains(domains)
      translation = PolicyExpressionDistinguisher::Translation.new(
        PolicyExpressionDistinguisher.observed_domain(facts), PE.variables(PE.parse(left_source)) | PE.variables(PE.parse(right_source))
      )
      formula = "(and #{translation.formula(PE.parse(left_source))} (not #{translation.formula(PE.parse(right_source))}))"
      script = translation.script(formula)
      output, status = Open3.capture2e(PolicyExpressionDistinguisher::Z3_EXECUTABLE, "-in", stdin_data: script)
      first = output.lines.first.to_s.strip
      return { "status" => "unsat_implies" } if first == "unsat"
      return { "status" => "sat_counterexample", "witness" => translation.decode_model(output) } if first == "sat" && status.success?

      { "status" => "solver_error", "detail" => output.lines.first(5).join }
    rescue LoadError, StandardError => error
      { "status" => "solver_unavailable", "reason" => "#{error.class}: #{error.message}" }
    end

    def facts_from_domains(domains)
      types = domains.transform_values do |values|
        value = Array(values).first
        case value
        when true, false then "bool"
        when Integer then "int"
        when String then "str"
        else "str"
        end
      end
      rows = cartesian(domains.keys.sort, domains).map do |row|
        { "values" => row.transform_values { |value| value.is_a?(String) ? JSON.generate(value) : value.to_s } }
      end
      { "variables" => types.map { |name, type| { "name" => name, "type" => type } }, "rows" => rows }
    end

    def operation_key(row)
      row["id"] || [row["operation"], row["from"], row["to"]].compact.join(":")
    end

    def action_descriptor(row)
      {
        "operation" => row["operation"] || row["id"],
        "from" => row["from"],
        "to" => row["to"],
        "guard" => row["guard"] || row["pre"],
        "updates" => row["updates"] || row["post"]
      }
    end

    def compare_operation(id, old_row, new_row, domains, smt: false)
      base = { "operation" => id, "action" => action_descriptor(old_row) }
      old_guard = old_row["guard"] || old_row["pre"]
      new_guard = new_row["guard"] || new_row["pre"]
      rows = []
      if old_row["from"] != new_row["from"]
        rows << base.merge("change" => "source_state_changed",
                           "old_from" => old_row["from"], "new_from" => new_row["from"])
      end
      if old_guard && new_guard
        variables = (PE.variables(PE.parse(old_guard)) + PE.variables(PE.parse(new_guard))).uniq
        missing = variables - domains.keys
        unless missing.empty?
          return rows << base.merge("change" => "incomparable", "reason" => "missing domains: #{missing.join(', ')}")
        end
        domain_rows = cartesian(variables, domains)
        if domain_rows.empty?
          # No guard was evaluated, so nothing about the guard is established.
          # Treating this as unchanged would silently hide the guard contract.
          rows << base.merge("change" => "incomplete", "reason" => "empty guard evaluation domain")
        else
          witnesses = domain_rows.filter_map do |environment|
            old_value = evaluate(PE.parse(old_guard), environment)
            new_value = evaluate(PE.parse(new_guard), environment)
            change = classify(old_value, new_value)
            next if change == "unchanged"

            { "environment" => environment, "old" => old_value, "new" => new_value, "change" => change }
          end
          if smt
            symbolic = smt_difference(old_guard, new_guard, domains)
            base["smt"] = symbolic
            if symbolic.fetch("status") == "distinguishable"
              environment = symbolic.fetch("witness", {})
              old_value = evaluate(PE.parse(old_guard), environment)
              new_value = evaluate(PE.parse(new_guard), environment)
              if old_value != new_value && old_value != :evaluation_error && new_value != :evaluation_error &&
                 witnesses.none? { _1.fetch("environment") == environment }
                witnesses << { "environment" => environment, "old" => old_value, "new" => new_value,
                               "change" => classify(old_value, new_value), "method" => "smt" }
              end
            elsif %w[solver_unavailable timeout unknown solver_error].include?(symbolic.fetch("status"))
              rows << base.merge("change" => "incomparable",
                                 "reason" => "SMT check did not complete: #{symbolic.fetch('status')}")
            end
          end
          witnesses.each { |witness| rows << base.merge(witness).merge("witness" => witness) }
        end
      elsif old_guard != new_guard
        rows << base.merge("change" => "guard_unavailable", "reason" => "one operation has no guard")
      end
      old_updates = old_row["updates"] || old_row["post"] || {}
      new_updates = new_row["updates"] || new_row["post"] || {}
      update_errors = update_expression_errors(old_updates, new_updates)
      if update_errors.any?
        rows << base.merge("change" => "state_update_unverifiable", "errors" => update_errors,
                           "old_updates" => old_updates, "new_updates" => new_updates)
      elsif old_updates != new_updates
        rows << base.merge("change" => "state_update_changed", "old_updates" => old_updates, "new_updates" => new_updates,
                           "environment" => update_environment(old_updates, new_updates, domains),
                           "witness" => concrete_update_witness(old_updates, new_updates, domains))
      end
      if old_row["to"] != new_row["to"]
        rows << base.merge("change" => "target_state_changed", "old_to" => old_row["to"], "new_to" => new_row["to"])
      end
      rows.concat(compare_outcomes(id, old_row, new_row, base))
      rows.empty? ? [base.merge("change" => "unchanged")] : rows
    rescue PE::UnsupportedSyntax, PE::EvaluationError => error
      [base.merge("change" => "incomparable", "reason" => "#{error.class}: #{error.message}")]
    end

    # Outcome-level transitions are compared by id (or by position when an
    # outcome has no id). A guard or update change confined to one outcome is
    # still a transition change; it must never disappear into "unchanged".
    def compare_outcomes(id, old_row, new_row, base)
      old_outcomes = old_row["outcomes"]
      new_outcomes = new_row["outcomes"]
      return [] if old_outcomes.nil? && new_outcomes.nil?

      old_by_id = outcome_rows_by_key(old_outcomes)
      new_by_id = outcome_rows_by_key(new_outcomes)
      if old_by_id.size != Array(old_outcomes).size || new_by_id.size != Array(new_outcomes).size
        return [base.merge("change" => "incomparable", "reason" => "duplicate outcome key")]
      end
      (old_by_id.keys | new_by_id.keys).sort_by(&:to_s).filter_map do |outcome_id|
        old_outcome = old_by_id[outcome_id]
        new_outcome = new_by_id[outcome_id]
        row = base.merge("operation" => id, "outcome" => outcome_id)
        if old_outcome.nil?
          row.merge("change" => "outcome_added", "new" => new_outcome)
        elsif new_outcome.nil?
          row.merge("change" => "outcome_removed", "old" => old_outcome)
        elsif old_outcome != new_outcome
          row.merge("change" => "outcome_changed", "old" => old_outcome, "new" => new_outcome)
        end
      end
    end

    def outcome_rows_by_key(rows)
      Array(rows).each_with_index.to_h do |row, index|
        [row["id"] || row["outcome"] || "index:#{index}", row]
      end
    end

    def concrete_update_witness(old_updates, new_updates, domains)
      keys = (old_updates.keys | new_updates.keys).sort
      keys.filter_map do |key|
        before = domains[key]&.first
        { "field" => key, "before" => before, "old" => old_updates[key], "new" => new_updates[key] }
      end
    end

    # A replay of an update change must match the concrete input used to
    # observe it, not only the operation and change names.
    def update_environment(old_updates, new_updates, domains)
      names = (old_updates.keys | new_updates.keys).map(&:to_s)
      variables = (old_updates.values + new_updates.values).grep(String).flat_map do |expression|
        begin
          SpecExpression.collect_variables(SpecExpression.parse(expression))
        rescue SpecExpression::ParseError
          []
        end
      end
      (names + variables).uniq.sort.each_with_object({}) do |name, environment|
        environment[name] = Array(domains[name]).first if domains.key?(name)
      end
    end

    def update_expression_errors(old_updates, new_updates)
      (old_updates.keys | new_updates.keys).sort.filter_map do |key|
        [["old", old_updates[key]], ["new", new_updates[key]]].filter_map do |side, expression|
          next unless expression.is_a?(String)
          next if expression.strip.empty?

          begin
            SpecExpression.parse(expression)
            nil
          rescue SpecExpression::ParseError => error
            { "field" => key, "side" => side, "expression" => expression, "error" => error.message }
          end
        end
      end.flatten
    end

    # W3: resolve old/new source spans from the two checkout roots using
    # caller-supplied selectors. Missing patterns, path escapes, symlinks, and
    # non-UTF-8 sources are unresolved, never silently empty or guessed.
    def resolve_source_spans(base_checkout, head_checkout, selectors)
      rows = if selectors.is_a?(Hash)
        selectors["items"] || selectors["spans"] || selectors["selectors"]
      else
        selectors
      end
      problems = []
      unless rows.is_a?(Array)
        return { "schema_version" => 1, "kind" => "rails_formal_source_spans",
                 "status" => "incomplete", "complete" => false, "items" => [],
                 "problems" => ["source span selectors must be an array"] }
      end
      roots = {
        "old" => checkout_span_root(base_checkout, "base", problems),
        "new" => checkout_span_root(head_checkout, "head", problems)
      }
      root_info = roots.transform_values do |root|
        next { "revision" => nil, "dirty" => nil, "git_checkout" => false } if root.nil?

        revision, dirty, git_ok = git_checkout_state(root)
        { "revision" => revision, "dirty" => dirty, "git_checkout" => git_ok }
      end
      items = rows.map do |selector|
        selector = selector.is_a?(Hash) ? selector : {}
        id = selector["id"].to_s
        model_id = (selector["model_id"] || selector["id"]).to_s
        problems << "source span selector is missing id" if id.empty? || model_id.empty?
        resolved = {}
        %w[old new].each do |side|
          side_config = selector[side]
          resolved[side] = resolve_one_source_span(roots[side], root_info[side], side_config, "#{id}.#{side}", problems)
        end
        {
          "id" => id, "model_id" => model_id,
          "role" => selector["role"], "symbol" => selector["symbol"],
          "old" => resolved["old"], "new" => resolved["new"],
          "status" => resolved.values.all? { |row| row["status"] == "resolved" } ? "resolved" : "unresolved"
        }
      end
      complete = problems.empty? && items.all? { |item| item["status"] == "resolved" }
      {
        "schema_version" => 1, "kind" => "rails_formal_source_spans",
        "status" => complete ? "resolved" : "incomplete",
        "complete" => complete,
        "items" => items,
        "problems" => problems.uniq
      }
    end

    def checkout_span_root(root, label, problems)
      raw = root.to_s
      if raw.strip.empty? || !File.directory?(raw)
        problems << "#{label} checkout directory is missing for source span resolution"
        return nil
      end
      if File.lstat(raw).symlink?
        problems << "#{label} checkout root is a symlink; source spans are unresolved"
        return nil
      end
      File.realpath(raw)
    rescue SystemCallError => error
      problems << "#{label} checkout root cannot be resolved: #{error.message}"
      nil
    end

    def resolve_one_source_span(root, root_info, config, label, problems)
      unresolved = lambda do |reason|
        { "status" => "unresolved", "reason" => reason }
      end
      return unresolved.call("missing checkout root") if root.nil?
      return unresolved.call("missing selector side") unless config.is_a?(Hash)

      relative = (config["file"] || config["path"]).to_s.tr("\\", "/")
      pattern = config["pattern"].to_s
      if relative.empty? || relative.start_with?("/") || relative.match?(%r{\A[A-Za-z]:/}) ||
         relative.split("/").include?("..")
        problems << "#{label}: source path must be relative and inside the checkout: #{relative.inspect}"
        return unresolved.call("invalid relative source path")
      end
      if pattern.empty?
        problems << "#{label}: source span pattern is required"
        return unresolved.call("missing pattern")
      end
      candidate = File.expand_path(relative, root)
      unless within_checkout_root?(candidate, root)
        problems << "#{label}: source path escapes checkout root: #{relative}"
        return unresolved.call("path escapes checkout")
      end
      unless File.file?(candidate)
        problems << "#{label}: source file is missing: #{relative}"
        return unresolved.call("file_missing")
      end
      if File.lstat(candidate).symlink?
        problems << "#{label}: source file is a symlink: #{relative}"
        return unresolved.call("symlink_rejected")
      end
      real = File.realpath(candidate)
      unless within_checkout_root?(real, root)
        problems << "#{label}: source path resolves outside checkout: #{relative}"
        return unresolved.call("symlink_escape")
      end
      bytes = File.binread(real)
      text = bytes.dup.force_encoding("UTF-8")
      unless text.valid_encoding?
        problems << "#{label}: source file is not valid UTF-8: #{relative}"
        return unresolved.call("non_utf8_source")
      end
      lines = text.lines
      begin
        regexp = Regexp.new(pattern)
      rescue RegexpError => error
        problems << "#{label}: invalid pattern: #{error.message}"
        return unresolved.call("invalid_pattern")
      end
      start_index = lines.index { |line| line.match?(regexp) }
      unless start_index
        problems << "#{label}: pattern not found in #{relative}"
        return unresolved.call("pattern_not_found")
      end
      end_index = start_index
      if config["end_pattern"].is_a?(String) && !config["end_pattern"].empty?
        end_regexp = begin
          Regexp.new(config["end_pattern"])
        rescue RegexpError => error
          problems << "#{label}: invalid end_pattern: #{error.message}"
          return unresolved.call("invalid_end_pattern")
        end
        found_end = lines.each_index.find { |index| index >= start_index && lines[index].match?(end_regexp) }
        unless found_end
          problems << "#{label}: end_pattern not found in #{relative}"
          return unresolved.call("end_pattern_not_found")
        end
        end_index = found_end
      end
      match = regexp.match(lines[start_index])
      {
        "status" => "resolved",
        "path" => relative,
        "sha256" => Digest::SHA256.hexdigest(bytes),
        "revision" => root_info["revision"],
        "dirty" => root_info["dirty"],
        "git_checkout" => root_info["git_checkout"],
        "line" => start_index + 1,
        "start_line" => start_index + 1,
        "end_line" => end_index + 1,
        "column" => match ? match.begin(0) + 1 : 1,
        "line_text" => lines[start_index].to_s.chomp.strip,
        "snippet" => lines[start_index..end_index].join.to_s.strip[0, 500],
        "pattern" => pattern
      }
    rescue SystemCallError, IOError => error
      problems << "#{label}: source file could not be read: #{error.message}"
      unresolved.call("unreadable_source")
    end

    def normalize_source_spans(source_spans)
      return nil if source_spans.nil?

      raw_items = if source_spans.is_a?(Hash)
        source_spans["items"]
      elsif source_spans.is_a?(Array)
        source_spans
      end
      unless raw_items.is_a?(Array)
        return { "schema_version" => 1, "kind" => "rails_formal_source_spans",
                 "status" => "incomplete", "complete" => false, "items" => [],
                 "problems" => ["source spans must be an array or an object with items"] }
      end
      problems = []
      if source_spans.is_a?(Hash)
        problems.concat(Array(source_spans["problems"]).map(&:to_s))
        if source_spans["status"] == "incomplete" && Array(source_spans["problems"]).empty?
          problems << "source span resolution was incomplete"
        end
      end
      if raw_items.empty?
        problems << "no source spans were supplied"
      end
      items = raw_items.map do |item|
        item = item.is_a?(Hash) ? item.dup : {}
        id = item["id"].to_s
        problems << "source span item is missing id" if id.empty?
        %w[old new].each do |side|
          span = item[side]
          unless span.is_a?(Hash)
            problems << "source span #{id}.#{side} is missing"
            item[side] = { "status" => "unresolved", "reason" => "missing source span" }
            next
          end
          next if span["status"] == "unresolved"

          path = span["path"].to_s
          line = span["line"]
          if path.empty? || path.start_with?("/", "\\") || path.split(/[\\\/]/).include?("..")
            problems << "source span #{id}.#{side} path must be repository relative"
            span["status"] = "unresolved"
            span["reason"] = "invalid relative path"
          elsif !line.is_a?(Integer) || line < 1
            problems << "source span #{id}.#{side} line must be a positive integer"
            span["status"] = "unresolved"
            span["reason"] = "invalid line"
          elsif !span["sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
            problems << "source span #{id}.#{side} sha256 is malformed"
            span["status"] = "unresolved"
            span["reason"] = "invalid sha256"
          end
        end
        item
      end
      complete = problems.empty? && items.all? do |item|
        %w[old new].all? { |side| item[side].is_a?(Hash) && item[side]["status"] == "resolved" }
      end
      {
        "schema_version" => 1, "kind" => "rails_formal_source_spans",
        "status" => complete ? "resolved" : "incomplete",
        "complete" => complete,
        "items" => items,
        "problems" => problems.uniq
      }
    end

    def spans_for_item(span_report, item_id)
      return [] if span_report.nil? || item_id.nil?

      Array(span_report["items"]).select do |item|
        item["model_id"].to_s == item_id.to_s || item["id"].to_s == item_id.to_s
      end
    end

    def normalize_unverified_scope(entries)
      Array(entries).map do |entry|
        case entry
        when Hash
          entry.transform_keys(&:to_s).merge("kind" => (entry["kind"] || entry[:kind] || "declared").to_s,
                                              "reason" => (entry["reason"] || entry[:reason]).to_s)
        else
          { "kind" => "declared", "reason" => entry.to_s }
        end
      end
    end

    def normalize_spec_change(value)
      if value.nil?
        return { "status" => "unassessed", "allowed" => false, "declared" => false,
                 "reason" => "no explicit allowed-spec-change decision was supplied",
                 "approval_ref" => nil, "problems" => [] }
      end
      unless value.is_a?(Hash)
        return { "status" => "unassessed", "allowed" => false, "declared" => true,
                 "reason" => "allowed-spec-change decision must be an object",
                 "approval_ref" => nil, "problems" => ["spec change decision is not an object"] }
      end
      row = value.transform_keys(&:to_s)
      allowed = row["allowed"]
      reason = row["reason"].to_s.strip
      approval_ref = row["approval_ref"] || row["approval"] || row["reference"]
      problems = []
      problems << "allowed must be a boolean" unless [true, false].include?(allowed)
      problems << "reason is required" if reason.empty?
      if problems.any?
        return { "status" => "unassessed", "allowed" => false, "declared" => true,
                 "reason" => problems.join("; "), "approval_ref" => approval_ref,
                 "problems" => problems }
      end
      {
        "status" => allowed ? "allowed" : "not_allowed",
        "allowed" => allowed,
        "declared" => true,
        "reason" => reason,
        "approval_ref" => approval_ref,
        "problems" => []
      }
    end

    # W3 real Rails witness: a caller's `performed: true` is never enough.
    # Evidence must include a completed command list, isolated copy metadata,
    # a concrete operation sequence, and per-difference input/expected/actual.
    def normalize_rails_witness(witness)
      base = normalize_replay(witness)
      witness = witness.document if witness.is_a?(LiveReplay)
      return base unless witness.is_a?(Hash)

      problems = base.fetch("problems").dup
      commands = Array(witness["commands"])
      problems << "missing witness commands" if commands.empty?
      commands.each_with_index do |command, index|
        unless command.is_a?(Hash)
          problems << "witness command #{index} is not an object"
          next
        end
        command_array = command["command"]
        problems << "witness command #{index} is empty" unless command_array.is_a?(Array) && !command_array.empty?
        problems << "witness command #{index} failed with exit status #{command['exit_status'].inspect}" unless command["exit_status"] == 0
        problems << "witness command #{index} timed out" unless command["timed_out"] == false
      end
      sequence = witness["sequence"] || witness["operation_sequence"]
      problems << "missing operation sequence" unless sequence.is_a?(Array) && !sequence.empty?
      isolation = witness["isolation"]
      if isolation.is_a?(Hash)
        problems << "witness was not run in an isolated copy" unless isolation["isolated_copy"] == true
        problems << "witness modified the original checkout" unless isolation["original_checkout_modified"] == false
        problems << "witness network isolation is not recorded as denied_by_default" unless isolation["network"] == "denied_by_default"
        probe_blocked = isolation.key?("network_probe_blocked") ? isolation["network_probe_blocked"] : isolation.dig("network_probe", "blocked")
        problems << "witness network probe was not blocked" unless probe_blocked == true
      else
        problems << "missing witness isolation evidence"
      end
      base.fetch("diffs").each_with_index do |item, index|
        problems << "witness diff #{index} is missing a concrete expected value" if item["expected"].nil?
        problems << "witness diff #{index} is missing a concrete actual value" if item["actual"].nil?
      end
      problems = problems.uniq
      verified = problems.empty?
      claimed = witness["performed"] == true || %w[passed reproduced performed].include?(witness["status"])
      base.merge(
        "status" => verified ? "performed" : (claimed ? "unverified" : "not_performed"),
        "verified" => verified,
        "problems" => problems,
        "commands" => commands,
        "isolation" => isolation,
        "sequence" => sequence,
        "integrity" => base.fetch("integrity").merge("verified" => verified, "problems" => problems)
      )
    end

    REPLAY_PROVENANCE = %w[live_execution recorded_execution implementation_replay rails_replay].freeze

    # A replay is not `performed` because a caller sets `performed: true`.
    # It must carry the implementation/model commits, an execution trace or
    # command, a live/recorded provenance marker, and a concrete input plus
    # expected/actual value for every claimed difference.
    def normalize_replay(replay)
      if replay.nil?
        return { "status" => "not_performed", "verified" => false,
                 "reason" => "no implementation replay was supplied", "diffs" => [],
                 "integrity" => { "claimed_performed" => false, "verified" => false, "problems" => [] } }
      end
      live = replay.is_a?(LiveReplay)
      replay = replay.document if live
      unless replay.is_a?(Hash)
        return { "status" => "invalid", "verified" => false, "reason" => "replay is not an object",
                 "diffs" => [], "integrity" => { "claimed_performed" => false, "verified" => false,
                                                 "problems" => ["replay is not an object"] } }
      end

      row = replay.dup
      evidence = row["evidence"].is_a?(Hash) ? row["evidence"] : {}
      provenance = row["provenance"] || evidence["provenance"]
      implementation_commit = row["implementation_commit"] || evidence["implementation_commit"]
      model_commit = row["model_commit"] || evidence["model_commit"]
      trace = row["trace_sha256"] || evidence["trace_sha256"] || row["command"] || evidence["command"]
      problems = []
      problems << "missing implementation commit" if implementation_commit.to_s.strip.empty?
      problems << "missing model commit" if model_commit.to_s.strip.empty?
      problems << "missing execution trace or command" if trace.to_s.strip.empty?
      problems << "provenance is not an execution record" unless REPLAY_PROVENANCE.include?(provenance.to_s)
      diffs = Array(row["diffs"]).map { |item| normalize_replay_item(item) }
      unless live
        problems << "missing live execution evidence"
        diffs.each { |item| item["verified"] = false }
      end
      problems << "no per-difference evidence" if diffs.empty?
      problems.concat(diffs.flat_map { |item| item.fetch("problems") })
      verified = problems.empty?
      claimed = row["performed"] == true || %w[passed reproduced].include?(row["status"])
      row.merge(
        "status" => verified ? "performed" : (claimed ? "unverified" : "not_performed"),
        "verified" => verified,
        "problems" => problems,
        "diffs" => diffs,
        "integrity" => {
          "claimed_performed" => claimed,
          "verified" => verified,
          "provenance" => provenance,
          "implementation_commit" => implementation_commit,
          "model_commit" => model_commit,
          "trace_sha256" => row["trace_sha256"] || evidence["trace_sha256"],
          "problems" => problems
        }
      )
    end

    def normalize_replay_item(item)
      item = item.is_a?(Hash) ? item.dup : {}
      environment = item["environment"] || item["input"]
      problems = []
      if item["operation"].to_s.empty? && item["action"].to_s.empty? && item["expression"].to_s.empty?
        problems << "missing operation/action/expression"
      end
      problems << "missing change" if item["change"].to_s.empty?
      problems << "missing concrete input" if environment.nil?
      problems << "missing expected value" unless item.key?("expected")
      problems << "missing actual value" unless item.key?("actual")
      item.merge("environment" => environment, "verified" => problems.empty?, "problems" => problems)
    end

    # Match a replay item only when its concrete input and change agree. A
    # matching operation name with a different input is not implementation
    # confirmation.
    def replay_matches?(replay_item, change)
      return false unless replay_item["verified"] == true

      change_environment = change["environment"]
      witness = change["witness"]
      change_environment ||= witness["environment"] if witness.is_a?(Hash)
      action = change["action"]
      if action
        operation_match = replay_item["action"] == action["operation"]
      elsif change["expression"]
        operation_match = replay_item["expression"] == change["expression"]
      else
        operation_match = replay_item["operation"] == change["operation"]
      end
      change_match = replay_item["change"] == change["change"]
      environment_match = change_environment.nil? || replay_item["environment"] == change_environment
      operation_match && change_match && environment_match
    end
  end

  # Generates universally quantified Hoare obligations from a finite transition
  # model. The executable relation is:
  #
  #   source(s) and pre(s) and outcome_guard(s) and updates(s, s')
  #
  # Reachability, enabledness, non-vacuity, outcome coverage, and the
  # postcondition obligations all use the same relation. Missing source/pre is
  # true; a missing outcome guard is true. Evaluation errors and updates outside
  # the declared finite domains are explicit evidence, never skipped or coerced
  # to false.
  module HoareObligations
    class InvalidModel < ArgumentError; end

    VARIABLE_TYPES = %w[int bool string].freeze
    DEFAULT_LIMITS = {
      "max_states" => 50_000,
      "max_transitions" => 250_000,
      "max_steps" => 50_000
    }.freeze
    FAILURE_STATUSES = %w[
      failed contradictory vacuous unsupported inconclusive incomplete unknown
      out_of_domain unconfigured parse
    ].freeze
    TRANSITION_FORMULA = "source(s) and pre(s) and outcome_guard(s) and updates(s,s')"

    module_function

    def generate(model)
      context = normalize_model(model)
      return invalid_report(context) unless context.fetch("problems").empty?

      limits = context.fetch("limits")
      all_states = bounded_states(context)
      return invalid_report(context) unless all_states

      relation = build_relation(context, all_states)
      context["problems"].concat(relation.fetch("problems"))
      initial = context.fetch("initial")
      search = explore(initial, relation.fetch("by_from"), all_states.length, limits)
      search["relation_status"] = relation.fetch("status")
      search["complete"] &&= relation.fetch("status") == "complete"
      search["status"] = "incomplete" unless search["complete"]
      context["problems"] << "transition search is incomplete" unless search["complete"]

      reachable = search.fetch("states")
      reachable_set = reachable.to_h { |state| [state_key(state), true] }
      obligations = []
      context.fetch("operations").each do |operation|
        obligations.concat(generate_operation(operation, context, all_states, relation, reachable_set, reachable, context["problems"]))
      end

      evidence = evidence_audit(context.fetch("evidence"), context.fetch("arguments"), obligations,
                                domains: context.fetch("domains"))
      status = if context["problems"].any? || evidence.fetch("status") == "invalid"
        "invalid"
      elsif obligations.any? { |row| FAILURE_STATUSES.include?(row.fetch("status")) }
        "invalid"
      elsif !search.fetch("complete")
        "invalid"
      else
        "passed"
      end
      transitions = relation.fetch("transitions")
      {
        "schema_version" => 2,
        "kind" => "rails_formal_hoare_obligations",
        "status" => status,
        "complete" => status == "passed",
        "transition_formula" => TRANSITION_FORMULA,
        "state_space_size" => all_states.length,
        "reachable_state_count" => reachable.length,
        "initial_states" => initial,
        "reachable_states" => reachable,
        "transitions" => transitions.first(5_000),
        "transition_count" => transitions.length,
        "transitions_truncated" => transitions.length > 5_000,
        "state_coverage" => {
          "declared_states" => all_states.length,
          "reachable_states" => reachable.length,
          "guarantee_scope" => "reachable_states_only",
          "all_state_checks_are_not_a_reachability_guarantee" => true
        },
        "search" => search,
        "reachability_witnesses" => search.fetch("witnesses"),
        "obligations" => obligations,
        "problems" => context["problems"].uniq,
        "evidence_audit" => evidence,
        "limitations" => [
          "Obligations are checked over the supplied finite domains only.",
          "The reachable set is generated with source, pre, outcome guards, and updates; all-state checks are reported separately and are never substituted for the reachable guarantee.",
          "A passed obligation establishes the implication for the enumerated states; it is not a symbolic proof of the Ruby implementation.",
          "Unsupported expressions, out-of-domain updates, and resource-limit truncation fail closed; none is coerced to true or false.",
          "Train/eval separation and circular-argument checks cover only the declared evidence graph.",
          "Termination is guaranteed only within the declared finite domains and explicit search limits; incompleteness is reported as invalid, not passed."
        ]
      }
    rescue InvalidModel => error
      {
        "schema_version" => 2,
        "kind" => "rails_formal_hoare_obligations",
        "status" => "invalid",
        "complete" => false,
        "transition_formula" => TRANSITION_FORMULA,
        "state_space_size" => 0,
        "reachable_state_count" => 0,
        "obligations" => [],
        "problems" => ["#{error.class}: #{error.message}"],
        "limitations" => ["The model could not be normalized into a finite transition system."]
      }
    end

    # The canonical transition relation. Exposed for the independent-oracle
    # checks; reports also derive every obligation from this same relation.
    def transition_relation(model)
      context = normalize_model(model)
      return invalid_report(context) unless context.fetch("problems").empty?

      all_states = bounded_states(context)
      return invalid_report(context) unless all_states

      relation = build_relation(context, all_states)
      search = explore(context.fetch("initial"), relation.fetch("by_from"), all_states.length, context.fetch("limits"))
      {
        "kind" => "rails_formal_hoare_transition_relation",
        "status" => relation.fetch("status") == "complete" && search.fetch("complete") ? "complete" : "incomplete",
        "transition_formula" => TRANSITION_FORMULA,
        "states" => all_states,
        "initial" => context.fetch("initial"),
        "reachable" => search.fetch("states"),
        "transitions" => relation.fetch("transitions"),
        "problems" => (context.fetch("problems") + relation.fetch("problems") + search.fetch("problems")).uniq
      }
    end

    def bounded_states(context)
      names = context.fetch("variables").keys.sort
      domains = context.fetch("domains")
      size = names.reduce(1) { |product, name| product * domains.fetch(name).size }
      limit = context.fetch("limits").fetch("max_states")
      return SemanticDiff.cartesian(names, domains) if size <= limit

      context["problems"] << "state space #{size} exceeds max_states #{limit}"
      context["search"] = {
        "status" => "incomplete", "complete" => false, "reason" => "max_states",
        "visited_states" => 0, "state_space_size" => size
      }
      nil
    end

    def invalid_report(context)
      size = context.dig("search", "state_space_size") || 0
      {
        "schema_version" => 2,
        "kind" => "rails_formal_hoare_obligations",
        "status" => "invalid",
        "complete" => false,
        "transition_formula" => TRANSITION_FORMULA,
        "state_space_size" => size,
        "reachable_state_count" => 0,
        "initial_states" => context.fetch("initial", []),
        "reachable_states" => [],
        "transitions" => [],
        "transition_count" => 0,
        "transitions_truncated" => false,
        "state_coverage" => { "declared_states" => size, "reachable_states" => 0 },
        "search" => context["search"] || { "status" => "invalid", "complete" => false },
        "obligations" => [],
        "problems" => context.fetch("problems"),
        "evidence_audit" => { "status" => "invalid", "problems" => context.fetch("problems") },
        "limitations" => [
          "The model did not pass finite-model validation, so no obligation is reported as passed.",
          "Initial values, update targets, types, unknown variables, and duplicate declarations must be valid before reachability is explored."
        ]
      }
    end

    def normalize_model(model)
      raise InvalidModel, "model must be an object" unless model.is_a?(Hash)

      problems = []
      variables = model["variables"]
      raise InvalidModel, "variables must be a nonempty object" unless variables.is_a?(Hash) && !variables.empty?

      domain_rows = model["domains"]
      raise InvalidModel, "domains must be an object" unless domain_rows.is_a?(Hash)

      missing = variables.keys - domain_rows.keys
      extra = domain_rows.keys - variables.keys
      problems << "domains are missing variables: #{missing.join(', ')}" unless missing.empty?
      problems << "domains declare unknown variables: #{extra.join(', ')}" unless extra.empty?

      domains = {}
      variables.each do |name, type|
        type = type.to_s
        unless VARIABLE_TYPES.include?(type)
          problems << "variable #{name} has unsupported type #{type.inspect}"
          next
        end
        values = domain_rows[name]
        unless values.is_a?(Array) && !values.empty?
          problems << "domain #{name} must be a nonempty array"
          next
        end
        duplicated = values.tally.select { |_value, count| count > 1 }.keys
        problems << "domain #{name} has duplicate values: #{duplicated.inspect}" unless duplicated.empty?
        values.each do |value|
          problems << "domain #{name} value #{value.inspect} does not match #{type}" unless value_matches_type?(value, type)
        end
        domains[name.to_s] = values.dup
      end

      constants = model["constants"] || {}
      problems << "constants must be an object" unless constants.is_a?(Hash)
      constants = {} unless constants.is_a?(Hash)
      constants.each do |name, value|
        problems << "constant #{name} has unsupported value #{value.inspect}" unless scalar?(value)
      end

      state_predicates = model["state_predicates"] || {}
      problems << "state_predicates must be an object" unless state_predicates.is_a?(Hash)
      state_predicates = {} unless state_predicates.is_a?(Hash)
      state_predicates.each do |name, expression|
        begin
          validate_expression!(expression, name.to_s, variables, constants)
        rescue InvalidModel => error
          problems << error.message
        end
      end

      initial = Array(model["initial"])
      problems << "initial states must be a nonempty array" if initial.empty?
      normalized_initial = []
      initial.each_with_index do |state, index|
        unless state.is_a?(Hash)
          problems << "initial[#{index}] must be an object"
          next
        end
        normalized = state.transform_keys(&:to_s)
        check_state_keys!(normalized, variables, domains, "initial[#{index}]", problems)
        normalized_initial << normalized.sort.to_h
      end
      duplicates = normalized_initial.tally.select { |_state, count| count > 1 }.keys
      problems << "initial states contain duplicates" unless duplicates.empty?

      operations = Array(model["operations"])
      problems << "operations must be a nonempty array" if operations.empty?
      normalized_operations = operations.map.with_index do |operation, index|
        normalize_operation(operation, index, variables, constants, state_predicates, problems)
      end.compact
      duplicate_operations = normalized_operations.map { |row| row["id"] }.tally.select { |_id, count| count > 1 }.keys
      problems << "operation ids are not unique: #{duplicate_operations.join(', ')}" unless duplicate_operations.empty?

      limits = DEFAULT_LIMITS.merge(model["limits"].is_a?(Hash) ? model["limits"] : {})
      limits.each do |key, value|
        problems << "limit #{key} must be a nonnegative Integer" unless value.is_a?(Integer) && value >= 0
      end
      limits["max_states"] = [limits["max_states"], 1].max
      limits["max_transitions"] = [limits["max_transitions"], 0].max
      limits["max_steps"] = [limits["max_steps"], 0].max

      {
        "variables" => variables.transform_keys(&:to_s),
        "domains" => domains,
        "constants" => constants,
        "state_predicates" => state_predicates,
        "initial" => normalized_initial.uniq,
        "operations" => normalized_operations,
        "limits" => limits,
        "evidence" => model.fetch("evidence", []),
        "arguments" => model.fetch("arguments", []),
        "problems" => problems
      }
    end

    def normalize_operation(operation, index, variables, constants, state_predicates, problems)
      unless operation.is_a?(Hash)
        problems << "operations[#{index}] must be an object"
        return nil
      end
      id = operation["id"]
      unless id.is_a?(String) && !id.strip.empty?
        problems << "operations[#{index}] needs a nonempty id"
        return nil
      end

      source = operation["source"]
      source_expression = resolve_source(source, state_predicates)
      validate_runtime_expression(source_expression, "#{id}.source", variables, constants, problems)
      pre = operation["pre"] || operation["guard"]
      validate_runtime_expression(pre, "#{id}.pre", variables, constants, problems)
      post = operation["post"]
      validate_runtime_expression(post, "#{id}.post", variables, constants, problems)

      outcomes = Array(operation["outcomes"] || operation["transitions"])
      outcomes = [{ "id" => "default", "guard" => pre || "true", "updates" => operation["updates"] || {} }] if outcomes.empty?
      normalized_outcomes = outcomes.map.with_index do |outcome, outcome_index|
        unless outcome.is_a?(Hash)
          problems << "#{id} outcome[#{outcome_index}] must be an object"
          next
        end
        outcome_id = outcome["id"] || "#{id}/outcome-#{outcome_index}"
        if outcome_id.to_s.strip.empty?
          problems << "#{id} outcome[#{outcome_index}] needs a nonempty id"
          next
        end
        guard = outcome["guard"] || "true"
        updates = outcome["updates"] || {}
        validate_runtime_expression(guard, "#{outcome_id}.guard", variables, constants, problems)
        begin
          validate_updates!(updates, outcome_id, variables, constants)
        rescue InvalidModel => error
          problems << error.message
        end
        {
          "id" => outcome_id.to_s,
          "guard" => guard,
          "updates" => updates.transform_keys(&:to_s)
        }
      end.compact
      duplicate_outcomes = normalized_outcomes.map { |row| row["id"] }.tally.select { |_outcome_id, count| count > 1 }.keys
      problems << "#{id} has duplicate outcome ids: #{duplicate_outcomes.join(', ')}" unless duplicate_outcomes.empty?
      {
        "id" => id,
        "source" => source,
        "source_expression" => source_expression,
        "pre" => pre,
        "post" => post,
        "outcomes" => normalized_outcomes
      }
    end

    def validate_runtime_expression(expression, label, variables, constants, problems)
      validate_expression!(expression, label, variables, constants)
    rescue InvalidModel => error
      # Parse errors are reported by the transition evaluation as unsupported.
      # Unknown variables and non-string values are model-shape errors.
      problems << error.message unless error.message.include?("cannot be parsed")
    end

    def validate_expression!(expression, label, variables, constants)
      return if expression.nil? || expression.to_s.strip.empty?
      raise InvalidModel, "#{label} must be a string expression" unless expression.is_a?(String)

      parsed = SpecExpression.parse(expression)
      unknown = SpecExpression.collect_variables(parsed) - variables.keys.map(&:to_s) - constants.keys.map(&:to_s)
      raise InvalidModel, "#{label} references unknown variables: #{unknown.join(', ')}" unless unknown.empty?
    rescue SpecExpression::ParseError => error
      raise InvalidModel, "#{label} cannot be parsed: #{error.message}"
    end

    def validate_updates!(updates, outcome_id, variables, constants)
      raise InvalidModel, "#{outcome_id}.updates must be an object" unless updates.is_a?(Hash)

      updates.each do |name, expression|
        name = name.to_s
        raise InvalidModel, "#{outcome_id} updates unknown variable #{name}" unless variables.key?(name)

        validate_expression!(expression, "#{outcome_id}.updates.#{name}", variables, constants) if expression.is_a?(String)
      end
    end

    def check_state_keys!(state, variables, domains, label, problems)
      missing = variables.keys.map(&:to_s) - state.keys
      extra = state.keys - variables.keys.map(&:to_s)
      problems << "#{label} is missing variables: #{missing.join(', ')}" unless missing.empty?
      problems << "#{label} has unknown variables: #{extra.join(', ')}" unless extra.empty?
      state.each do |name, value|
        next unless domains.key?(name)

        problems << "#{label}.#{name}=#{value.inspect} is outside its domain" unless domains.fetch(name).include?(value)
      end
    end

    def resolve_source(source, state_predicates)
      return nil if source.nil? || source.to_s.strip.empty?

      state_predicates.key?(source) ? state_predicates.fetch(source) : source
    end

    def build_relation(context, all_states)
      limits = context.fetch("limits")
      diagnostics = context.fetch("operations").to_h do |operation|
        [operation.fetch("id"), {
          "source_states" => [],
          "pre_states" => [],
          "outcome_states" => operation.fetch("outcomes").to_h { |outcome| [outcome.fetch("id"), []] },
          "transitions" => [],
          "errors" => [],
          "out_of_domain" => [],
          "enabled_states" => []
        }]
      end
      transitions = []
      problems = []
      evaluated = 0
      truncated = false

      all_states.each do |state|
        context.fetch("operations").each do |operation|
          info = diagnostics.fetch(operation.fetch("id"))
          evaluated += 1
          if evaluated > limits.fetch("max_transitions")
            truncated = true
            problems << "transition evaluation exceeded max_transitions #{limits['max_transitions']}"
            break
          end

          source = evaluate_condition(operation["source_expression"], state, context)
          if source.fetch("status") != "ok"
            info["errors"] << state_error(state, "source", source)
            next
          end
          next unless source.fetch("value")

          info["source_states"] << state
          pre = evaluate_condition(operation["pre"], state, context)
          if pre.fetch("status") != "ok"
            info["errors"] << state_error(state, "pre", pre)
            next
          end
          next unless pre.fetch("value")

          info["pre_states"] << state
          enabled = []
          operation.fetch("outcomes").each do |outcome|
            guard = evaluate_condition(outcome["guard"], state, context)
            if guard.fetch("status") != "ok"
              info["errors"] << state_error(state, outcome.fetch("id"), guard)
              next
            end
            next unless guard.fetch("value")

            enabled << outcome.fetch("id")
            info["outcome_states"].fetch(outcome.fetch("id")) << state
            update = apply_updates_checked(state, outcome["updates"], context)
            if update.fetch("status") != "ok"
              if update.fetch("status") == "out_of_domain"
                info["out_of_domain"] << update.fetch("witness").merge("outcome" => outcome.fetch("id"))
              else
                info["errors"] << update.fetch("witness")
              end
              next
            end
            transition = {
              "from" => state,
              "to" => update.fetch("state"),
              "operation" => operation.fetch("id"),
              "outcome" => outcome.fetch("id"),
              "guard" => outcome["guard"],
              "updates" => outcome["updates"],
              "transition_formula" => TRANSITION_FORMULA
            }
            info["transitions"] << transition
            transitions << transition
          end
          info["enabled_states"] << state unless enabled.empty?
        end
        break if truncated
      end

      status = if truncated || diagnostics.values.any? { |info| info["errors"].any? || info["out_of_domain"].any? }
        "incomplete"
      else
        "complete"
      end
      by_from = transitions.group_by { |row| state_key(row.fetch("from")) }
      {
        "status" => status,
        "transitions" => transitions,
        "by_from" => by_from,
        "diagnostics" => diagnostics,
        "problems" => problems
      }
    end

    def state_error(state, phase, result)
      {
        "state" => state,
        "phase" => phase,
        "error" => result["error"],
        "kind" => result["status"]
      }
    end

    def evaluate_condition(expression, state, context)
      return { "status" => "ok", "value" => true } if expression.nil? || expression.to_s.strip.empty?

      value = SpecExpression.truthy?(SpecExpression.evaluate(expression, context.fetch("constants").merge(state)))
      { "status" => "ok", "value" => value }
    rescue SpecExpression::ParseError, SpecExpression::EvaluationError => error
      { "status" => "unsupported", "error" => "#{error.class}: #{error.message}" }
    end

    def apply_updates_checked(state, updates, context)
      environment = context.fetch("constants").merge(state)
      evaluated = updates.to_h do |name, expression|
        value = expression.is_a?(String) ? SpecExpression.evaluate(expression, environment) : expression
        [name.to_s, value]
      end
      next_state = state.merge(evaluated).sort.to_h
      domains = context.fetch("domains")
      unknown = next_state.keys - domains.keys
      return { "status" => "unsupported", "witness" => { "environment" => state, "error" => "updates produced unknown variables: #{unknown.join(', ')}", "kind" => "unknown_variable" } } unless unknown.empty?

      outside = next_state.filter_map do |name, value|
        [name, value] unless domains.fetch(name, []).include?(value)
      end
      unless outside.empty?
        return {
          "status" => "out_of_domain",
          "witness" => {
            "environment" => state,
            "proposed" => next_state,
            "outside" => outside.to_h,
            "kind" => "out_of_domain_update"
          }
        }
      end
      { "status" => "ok", "state" => next_state }
    rescue SpecExpression::ParseError, SpecExpression::EvaluationError => error
      { "status" => "unsupported",
        "witness" => { "environment" => state, "error" => "#{error.class}: #{error.message}", "kind" => "evaluation_error" } }
    end

    def explore(initial, by_from, declared_states, limits)
      queue = initial.map { |state| state_key(state) }
      seen = queue.to_h { |state| [state, true] }
      parent = queue.to_h { |state| [state, nil] }
      transitions_explored = 0
      truncated = false
      index = 0
      while index < queue.length
        if index >= limits.fetch("max_steps")
          truncated = true
          break
        end
        key = queue.fetch(index)
        index += 1
        Array(by_from[key]).each do |transition|
          transitions_explored += 1
          if transitions_explored > limits.fetch("max_transitions")
            truncated = true
            break
          end
          next_key = state_key(transition.fetch("to"))
          next if seen[next_key]

          seen[next_key] = true
          parent[next_key] = transition
          queue << next_key
        end
        break if truncated
      end
      problems = []
      problems << "reachability search exceeded max_steps #{limits['max_steps']}" if truncated
      witnesses = queue.map do |key|
        path = []
        cursor = key
        while parent[cursor]
          transition = parent.fetch(cursor)
          path.unshift(transition)
          cursor = state_key(transition.fetch("from"))
        end
        { "state" => unsorted_state(key), "path" => path, "length" => path.length }
      end
      {
        "status" => truncated ? "incomplete" : "complete",
        "complete" => !truncated,
        "states" => queue.map { |key| unsorted_state(key) },
        "visited_states" => seen.length,
        "declared_states" => declared_states,
        "transitions_explored" => transitions_explored,
        "witnesses" => witnesses,
        "limits" => limits,
        "problems" => problems
      }
    end

    def state_key(state)
      state.sort.to_h
    end

    def unsorted_state(state)
      state.sort.to_h
    end

    def generate_operation(operation, context, all_states, relation, reachable_set, reachable, problems)
      id = operation.fetch("id")
      info = relation.fetch("diagnostics").fetch(id)
      source_states = info.fetch("source_states")
      pre_states = info.fetch("pre_states")
      reachable_source = source_states.select { |state| reachable_set.key?(state_key(state)) }
      reachable_pre = pre_states.select { |state| reachable_set.key?(state_key(state)) }
      outcomes = operation.fetch("outcomes")
      post = operation["post"]
      errors = info.fetch("errors")
      out_of_domain = info.fetch("out_of_domain")
      enabledness_problems = pre_states.reject do |state|
        outcomes.any? { |outcome| info.fetch("outcome_states").fetch(outcome.fetch("id")).include?(state) }
      end
      reachable_enabledness_problems = reachable_pre.reject do |state|
        outcomes.any? { |outcome| info.fetch("outcome_states").fetch(outcome.fetch("id")).include?(state) }
      end
      enabled_count = pre_states.count do |state|
        outcomes.any? { |outcome| info.fetch("outcome_states").fetch(outcome.fetch("id")).include?(state) }
      end
      reachable_enabled_count = reachable_pre.count do |state|
        outcomes.any? { |outcome| info.fetch("outcome_states").fetch(outcome.fetch("id")).include?(state) }
      end

      obligations = []
      enabledness_status = if errors.any? { |row| %w[source pre].include?(row["phase"]) }
        "unsupported"
      elsif source_states.empty?
        "inconclusive"
      elsif pre_states.empty?
        "contradictory"
      elsif reachable_source.empty?
        "inconclusive"
      elsif enabledness_problems.any? || reachable_enabledness_problems.any?
        "failed"
      else
        "passed"
      end
      obligations << {
        "id" => "#{id}/enabledness",
        "operation" => id,
        "kind" => "enabledness",
        "source" => operation["source"] || "all_states",
        "assumptions" => operation_assumptions(operation),
        "universal_implication" => "forall s. source(s) and pre(s) -> exists outcome o. guard_o(s)",
        "transition_formula" => TRANSITION_FORMULA,
        "target_source_states" => source_states.length,
        "target_pre_states" => pre_states.length,
        "enabled_states" => enabled_count,
        "reachable_source_states" => reachable_source.length,
        "reachable_enabled_states" => reachable_enabled_count,
        "unreachable_source_states" => source_states.length - reachable_source.length,
        "state_checks" => source_states.first(50).map do |state|
          {
            "state" => state,
            "reachable" => reachable_set.key?(state_key(state)),
            "pre_enabled" => pre_states.include?(state),
            "guarded" => outcomes.any? { |outcome| info.fetch("outcome_states").fetch(outcome.fetch("id")).include?(state) },
            "pre" => operation["pre"]
          }
        end,
        "witness" => (enabledness_problems.first || reachable_enabledness_problems.first),
        "status" => enabledness_status
      }
      obligations << {
        "id" => "#{id}/reachability",
        "operation" => id,
        "kind" => "reachability",
        "assumptions" => operation_assumptions(operation),
        "reachable_source_states" => reachable_source.length,
        "declared_source_states" => source_states.length,
        "source_coverage" => source_states.empty? ? nil : (reachable_source.length.to_f / source_states.length).round(4),
        "guarantee_scope" => "reachable_states_only",
        "status" => if errors.any? { |row| row["phase"] == "source" }
          "unsupported"
        elsif reachable_source.empty?
          "inconclusive"
        else
          "passed"
        end
      }
      obligations << {
        "id" => "#{id}/precondition-satisfiability",
        "operation" => id,
        "kind" => "contradiction",
        "assumptions" => operation_assumptions(operation),
        "satisfying_states" => pre_states.length,
        "reachable_satisfying_states" => reachable_pre.length,
        "non_vacuity" => if pre_states.empty?
          "contradictory"
        elsif reachable_pre.empty?
          "vacuous"
        else
          "satisfied"
        end,
        "status" => if errors.any? { |row| row["phase"] == "pre" }
          "unsupported"
        elsif pre_states.empty?
          "contradictory"
        elsif reachable_pre.empty?
          "vacuous"
        else
          "passed"
        end
      }

      outcomes.each do |outcome|
        outcome_id = outcome.fetch("id")
        enabled_all = info.fetch("outcome_states").fetch(outcome_id)
        reachable_enabled = enabled_all.select { |state| reachable_set.key?(state_key(state)) }
        transitions = info.fetch("transitions").select { |row| row["outcome"] == outcome_id }
        outcome_errors = errors.select { |row| row["phase"] == outcome_id }
        outcome_outside = out_of_domain.select { |row| row["outcome"] == outcome_id }
        evaluation_errors = transitions.filter_map do |transition|
          next unless post

          begin
            next if SpecExpression.truthy?(SpecExpression.evaluate(post, context.fetch("constants").merge(transition.fetch("to"))))

            { "kind" => "post_violation", "from" => transition.fetch("from"), "to" => transition.fetch("to") }
          rescue SpecExpression::ParseError, SpecExpression::EvaluationError => error
            { "kind" => "post_evaluation_error", "error" => "#{error.class}: #{error.message}", "to" => transition.fetch("to") }
          end
        end
        violations = evaluation_errors.select { |row| row["kind"] == "post_violation" }
        post_errors = evaluation_errors.select { |row| row["kind"] == "post_evaluation_error" }
        tautology = if post
          all_states.all? do |state|
            SpecExpression.truthy?(SpecExpression.evaluate(post, context.fetch("constants").merge(state)))
          rescue SpecExpression::ParseError, SpecExpression::EvaluationError
            false
          end
        else
          false
        end
        status = if post.nil? || post.to_s.strip.empty?
          "unconfigured"
        elsif outcome_errors.any? || post_errors.any?
          "unsupported"
        elsif outcome_outside.any? || outcome_errors.any?
          "failed"
        elsif enabled_all.empty?
          "vacuous"
        elsif violations.any?
          "failed"
        elsif reachable_pre.empty?
          "vacuous"
        elsif tautology
          "vacuous"
        else
          "passed"
        end
        obligations << {
          "id" => "#{outcome_id}/post",
          "operation" => id,
          "outcome" => outcome_id,
          "kind" => "postcondition",
          "assumptions" => operation_assumptions(operation).merge("outcome_guard" => outcome["guard"], "updates" => outcome["updates"]),
          "precondition" => operation["pre"],
          "postcondition" => post,
          "universal_implication" => "forall s, s'. source(s) and pre(s) and outcome_guard(s) and updates(s,s') -> post(s')",
          "transition_formula" => TRANSITION_FORMULA,
          "enabled_states" => enabled_all.length,
          "reachable_enabled_states" => reachable_enabled.length,
          "result_count" => transitions.length,
          "checked_states" => transitions.length,
          "transition_count" => transitions.length,
          "guarantee_scope" => "reachable_states_only",
          "status" => status,
          "witness" => (violations.first || outcome_outside.first || post_errors.first || outcome_errors.first || errors.first),
          "violating_states" => violations.first(5),
          "out_of_domain" => outcome_outside.first(5)
        }
      end

      covered = outcomes.flat_map { |outcome| info.fetch("outcome_states").fetch(outcome.fetch("id")) }.uniq
      uncovered = pre_states.reject { |state| covered.include?(state) }
      reachable_covered = covered.select { |state| reachable_set.key?(state_key(state)) }
      reachable_uncovered = reachable_pre.reject { |state| reachable_covered.include?(state) }
      obligations << {
        "id" => "#{id}/outcome-coverage",
        "operation" => id,
        "kind" => "nondeterminism",
        "assumptions" => operation_assumptions(operation),
        "outcomes" => outcomes.length,
        "covered_states" => covered.length,
        "reachable_covered_states" => reachable_covered.length,
        "uncovered_states" => uncovered.first(5),
        "reachable_uncovered_states" => reachable_uncovered.first(5),
        "status" => if errors.any? { |row| outcomes.any? { |outcome| row["phase"] == outcome.fetch("id") } }
          "unsupported"
        elsif uncovered.any? || reachable_uncovered.any?
          "failed"
        else
          "passed"
        end
      }

      problems << "#{id}: no reachable source state" if reachable_source.empty?
      problems << "#{id}: no reachable enabled state" if reachable_pre.empty?
      problems << "#{id}: uncovered nondeterministic states" if uncovered.any? || reachable_uncovered.any?
      problems << "#{id}: invalid update outside the declared domain" if out_of_domain.any?
      errors.each { |row| problems << "#{id}: #{row['phase']} evaluation failed at #{row['state'].inspect}: #{row['error']}" }
      obligations
    end

    def operation_assumptions(operation)
      {
        "source" => operation["source"],
        "pre" => operation["pre"],
        "post" => operation["post"],
        "transition_formula" => TRANSITION_FORMULA
      }
    end

    def value_matches_type?(value, type)
      case type
      when "int" then value.is_a?(Integer)
      when "bool" then [true, false].include?(value)
      when "string" then value.is_a?(String)
      else false
      end
    end

    def scalar?(value)
      value.is_a?(Integer) || [true, false].include?(value) || value.is_a?(String)
    end

    # Training evidence may generate a hypothesis; evaluation evidence must be
    # independent. The same digest/path in both roles invalidates the run.
    def evidence_audit(entries, arguments_graph, obligations, domains:)
      problems = []
      rows = entries.is_a?(Array) ? entries.grep(Hash) : []
      problems << "evidence must be an array of objects" unless entries == rows
      ids = {}
      observations = { "train" => {}, "eval" => {} }
      rows.each do |row|
        id = row["id"]
        role = row["role"]
        unless id.is_a?(String) && !id.strip.empty? && observations.key?(role)
          problems << "invalid evidence id or role"
          next
        end
        problems << "duplicate evidence id #{id}" if ids.key?(id)
        ids[id] = true
        begin
          observation_states(row, domains).each { |state| observations[role][state] = true }
        rescue InvalidModel, SystemCallError, ArgumentError, JSON::ParserError
          problems << "invalid or missing observation data for #{id}"
        end
      end
      if observations["eval"].any? { |state, _| observations["train"].key?(state) }
        problems << "evaluation observation is also training evidence"
      end
      train = rows.select { |row| row["role"] == "train" }
      evaluation = rows.select { |row| row["role"] == "eval" }
      train_by_digest = train.group_by { |row| row["sha256"] || row["path"] }
      evaluation.each do |row|
        key = row["sha256"] || row["path"]
        problems << "evaluation evidence #{row['id'] || key} is also training evidence" if train_by_digest.key?(key)
      end
      problems << "no independent evaluation evidence" if evaluation.empty?
      problems << "no training evidence" if train.empty?
      graph = argument_edges(arguments_graph, problems)
      cycles = argument_cycles(graph)
      problems.concat(cycles.map { |cycle| "circular argument: #{cycle.join(' -> ')}" })
      obligations.each do |obligation|
        next unless obligation["status"] == "passed"

        if obligation["kind"] == "postcondition" && !valid_observation_count?(obligation["checked_states"])
          problems << "obligation #{obligation['id']} is marked passed without any checked transitions"
        end
        if obligation["kind"] == "reachability" && !valid_observation_count?(obligation["reachable_source_states"])
          problems << "obligation #{obligation['id']} is marked passed without a reachable source state"
        end
        if obligation["kind"] == "contradiction" && !valid_observation_count?(obligation["reachable_satisfying_states"])
          problems << "obligation #{obligation['id']} is marked non-vacuous without a reachable satisfying state"
        end
      end
      {
        "status" => problems.empty? ? "valid" : "invalid",
        "problems" => problems,
        "train" => train.map { |row| row["id"] || row["path"] },
        "eval" => evaluation.map { |row| row["id"] || row["path"] },
        "distinct_observations" => observations.transform_values(&:size),
        "sources" => rows.map { |row| row.slice("id", "role", "path", "sha256") },
        "circular_arguments" => cycles
      }
    end

    def valid_observation_count?(value)
      value.is_a?(Integer) && value.positive?
    end

    class Observation < Hash
      def []=(key, value)
        raise InvalidModel, "duplicate state variable" if key?(key)

        super
      end
    end

    def observation_states(row, domains)
      path = row["path"]
      raise InvalidModel unless path.is_a?(String) && path.end_with?(".jsonl") && Pathname.new(path).relative?

      root = File.realpath(File.expand_path("../..", __dir__))
      absolute = File.realpath(path, root)
      raise InvalidModel unless absolute.start_with?("#{root}/") && File.file?(absolute)

      data = File.binread(absolute)
      raise InvalidModel unless !data.empty? && Digest::SHA256.hexdigest(data) == row["sha256"]

      data.each_line.map do |line|
        # Recent json versions collapse duplicate keys before calling []=.
        # Keep Observation for older parsers that ignore allow_duplicate_key.
        state = JSON.parse(line, object_class: Observation, allow_duplicate_key: false)
        raise InvalidModel unless state.is_a?(Hash) && state.size == domains.size &&
          domains.all? { |key, values| state.key?(key) && values.any? { |v| v.eql?(state[key]) } }

        state.transform_values { |value| value.is_a?(String) ? value.unicode_normalize : value }
      end
    end

    def argument_edges(graph, problems)
      unless graph.is_a?(Array)
        problems << "arguments must be an array"
        return []
      end
      edges = []
      graph.each do |edge|
        pairs = [%w[from to], %w[claim assumption]]
        unless edge.is_a?(Hash) && pairs.flatten.any? { |key| edge.key?(key) }
          problems << "invalid argument edge"
          next
        end
        pairs.each do |keys|
          next unless keys.any? { |key| edge.key?(key) }

          values = edge.values_at(*keys)
          unless values.all? { |value| value.is_a?(String) && !value.strip.empty? }
            problems << "incomplete argument edge"
            next
          end
          from, to = values.map { |value| normalize_text(value.unicode_normalize) }
          edges << { "from" => from, "to" => to }
        end
      end
      edges
    end

    def argument_cycles(edges)
      adjacency = edges.group_by { |edge| edge.fetch("from", "") }.transform_values { |rows| rows.map { |row| row.fetch("to", "") } }
      visiting = {}
      visited = {}
      found = []
      adjacency.each_key do |start|
        next if visited[start]

        path = []
        stack = [[start, false]]
        until stack.empty?
          node, finishing = stack.pop
          if finishing
            visited[node] = true
            visiting.delete(node)
            path.pop
          elsif visiting.key?(node)
            found << (path[visiting.fetch(node)..] + [node])
          elsif !visited[node]
            visiting[node] = path.size
            path << node
            stack << [node, true]
            adjacency.fetch(node, []).reverse_each { |child| stack << [child, false] }
          end
        end
      end
      found.uniq
    end

    def normalize_text(text)
      text.to_s.downcase.gsub(/\s+/, " ").strip
    end
  end

  # Explicit finite-state temporal model checker. It supports safety
  # invariants, eventual reachability, and simple leadsto properties under
  # declared weak/strong fairness. Anything outside that fragment is reported
  # as unsupported rather than passed.
  module TemporalModel
    class InvalidModel < ArgumentError; end

    SUPPORTED_KINDS = %w[safety ef af eventually leads_to deadlock].freeze
    DEADLOCK_SEMANTICS = %w[stutter finite_maximal].freeze
    FAIRNESS_MODES = %w[none weak strong].freeze
    UNSUPPORTED_EXAMPLES = [
      "nested until/release and full LTL",
      "real-time clocks and timed automata",
      "unbounded queues or parameterized process families",
      "probabilistic or statistical guarantees",
      "fairness over unmodelled environment actions"
    ].freeze

    module_function

    def check(machine)
      raise InvalidModel, "temporal model must be an object" unless machine.is_a?(Hash)

      raw_states = machine.fetch("states")
      raise InvalidModel, "states must be a non-empty array" unless raw_states.is_a?(Array) && !raw_states.empty?

      states = {}
      raw_states.each do |state|
        raise InvalidModel, "state entry must be an object" unless state.is_a?(Hash)
        sid = state.fetch("id")
        raise InvalidModel, "state id must be a non-empty string" unless sid.is_a?(String) && !sid.strip.empty?
        raise InvalidModel, "duplicate state id #{sid.inspect}" if states.key?(sid)

        states[sid] = state
      end

      initial = machine.fetch("initial")
      raise InvalidModel, "initial state #{initial.inspect} is not declared" unless states.key?(initial)

      deadlock_semantics = machine["deadlock_semantics"] || "stutter"
      unless DEADLOCK_SEMANTICS.include?(deadlock_semantics)
        raise InvalidModel, "unsupported deadlock_semantics #{deadlock_semantics.inspect}"
      end

      raw_transitions = machine.fetch("transitions")
      raise InvalidModel, "transitions must be an array" unless raw_transitions.is_a?(Array)

      seen_transition_ids = {}
      transitions = raw_transitions.map do |row|
        raise InvalidModel, "transition must be an object" unless row.is_a?(Hash)
        tid = row["id"]
        raise InvalidModel, "transition id must be a non-empty string" unless tid.is_a?(String) && !tid.strip.empty?
        raise InvalidModel, "duplicate transition id #{tid.inspect}" if seen_transition_ids[tid]
        seen_transition_ids[tid] = true
        raise InvalidModel, "transition #{tid} has an unknown source #{row['from'].inspect}" unless states.key?(row["from"])
        raise InvalidModel, "transition #{tid} has an unknown target #{row['to'].inspect}" unless states.key?(row["to"])

        row
      end

      raw_properties = machine.fetch("properties")
      raise InvalidModel, "properties must be an array" unless raw_properties.is_a?(Array)
      seen_property_ids = {}
      raw_properties.each do |prop|
        raise InvalidModel, "property must be an object" unless prop.is_a?(Hash)
        pid = prop["id"]
        raise InvalidModel, "property id must be a non-empty string" unless pid.is_a?(String) && !pid.strip.empty?
        raise InvalidModel, "duplicate property id #{pid.inspect}" if seen_property_ids[pid]
        seen_property_ids[pid] = true
      end

      limit = machine.dig("limits", "max_states") || [states.length * 4, 100].max
      raise InvalidModel, "max_states must be a positive integer" unless limit.is_a?(Integer) && limit > 0

      abstractions = abstraction_report(machine)
      transitions_by_from = transitions.group_by { |row| row["from"] }
      guard_eval = evaluate_transitions(states, transitions_by_from, machine.fetch("constants", {}))
      enabled_by_from = guard_eval.fetch(:enabled_by_from)
      guard_errors = guard_eval.fetch(:errors)

      results = raw_properties.map do |property|
        check_property(property, machine, states, initial, transitions, enabled_by_from, guard_errors, limit, deadlock_semantics)
      end
      unsupported = results.select { |row| row.fetch("status") == "unsupported" }
      safety = results.select { |row| row.fetch("kind") == "safety" }
      liveness = results.select { |row| %w[ef af eventually leads_to deadlock].include?(row.fetch("kind")) }

      overall_status = if abstractions.fetch("status") != "complete"
        "inconclusive"
      elsif results.empty?
        "inconclusive"
      elsif results.any? { |row| row.fetch("status") == "failed" }
        "failed"
      elsif unsupported.any? || results.any? { |row| %w[inconclusive unknown vacuous].include?(row.fetch("status")) }
        "inconclusive"
      else
        "passed_over_supplied_model"
      end

      {
        "schema_version" => 2,
        "kind" => "rails_formal_temporal_model_check",
        "status" => overall_status,
        "execution_semantics" => {
          "initial" => initial,
          "deadlock_semantics" => deadlock_semantics,
          "note" => deadlock_semantics == "stutter" ?
            "Terminal/deadlock states are completed by infinite stuttering; a non-target deadlock violates AF and leads_to." :
            "Terminal/deadlock states end maximal finite executions; a non-target terminal state violates AF and leads_to."
        },
        "guarantee_scope" => {
          "safety" => {
            "status" => aggregate(safety),
            "scope" => "Invariants over all reachable states of the supplied finite graph; unmodelled jobs, queues, clocks, and environment actions are outside this scope."
          },
          "liveness" => {
            "status" => aggregate(liveness),
            "scope" => "EF (existential reachability), AF / eventually (universal eventuality over all admissible executions), and leads_to (G(p -> F q)) over the supplied finite graph under declared weak/strong fairness; no real-time or probabilistic guarantee."
          }
        },
        "abstractions" => abstractions,
        "guard_errors" => guard_errors,
        "properties" => results,
        "unsupported_properties" => unsupported,
        "supported_fragment" => SUPPORTED_KINDS,
        "unmodelled_temporal_properties" => UNSUPPORTED_EXAMPLES,
        "finite_search" => {
          "max_states" => limit,
          "declared_states" => states.length,
          "note" => "A limit hit produces inconclusive, never passed; exhaustive search of an infinite or unbounded system is not attempted."
        },
        "limitations" => [
          "The checker explores the declared finite state graph only.",
          "Fairness is an explicit assumption; removing it can turn a passing liveness result into a counterexample.",
          "Safety and liveness have different assumptions and scope; a passing safety check does not imply liveness.",
          "EF (existential reachability) is strictly weaker than AF / eventually (universal eventuality) and is never silently substituted.",
          "Unsupported temporal operators and unevaluable guards fail closed instead of being approximated."
        ]
      }
    rescue KeyError => error
      raise InvalidModel, "temporal model is missing #{error.message}"
    end

    def abstraction_report(machine)
      required = %w[fairness time retry job_queue external_failure]
      declared = machine.fetch("abstractions", {})
      missing = required.reject { |key| declared[key].is_a?(Hash) && declared[key]["definition"].to_s.strip != "" }
      {
        "status" => missing.empty? ? "complete" : "incomplete",
        "declared" => declared,
        "missing" => missing,
        "note" => "A model without explicit fairness/time/retry/job-queue/external-failure assumptions is incomplete for liveness claims."
      }
    end

    def check_property(property, machine, states, initial, transitions, enabled_by_from, guard_errors, limit, deadlock_semantics)
      kind = property.fetch("kind")
      unless SUPPORTED_KINDS.include?(kind)
        return { "id" => property["id"], "kind" => kind, "status" => "unsupported",
                 "reason" => "unsupported temporal property kind #{kind.inspect}" }
      end

      unless guard_errors.empty?
        return {
          "id" => property["id"],
          "kind" => kind,
          "status" => "unsupported",
          "classification" => "unknown_guard",
          "reason" => "unevaluable transition guard(s) prevent sound checking (fail closed)",
          "guard_errors" => guard_errors
        }
      end

      case kind
      when "safety"
        check_safety(property, states, initial, enabled_by_from, limit)
      when "ef"
        check_ef(property, states, initial, enabled_by_from, limit)
      when "af", "eventually"
        check_af(property, machine, states, initial, transitions, enabled_by_from, limit, deadlock_semantics)
      when "leads_to"
        check_leads_to(property, machine, states, initial, transitions, enabled_by_from, limit, deadlock_semantics)
      when "deadlock"
        check_deadlock(property, states, initial, enabled_by_from, limit)
      end
    rescue SpecExpression::ParseError, SpecExpression::EvaluationError => error
      { "id" => property["id"], "kind" => kind, "status" => "unsupported",
        "reason" => "#{error.class}: #{error.message}" }
    end

    def check_safety(property, states, initial, enabled_by_from, limit)
      predicate = property["predicate"]
      predicate = property["expression"] if predicate.nil?
      return { "id" => property["id"], "kind" => "safety", "status" => "unsupported", "reason" => "safety property needs a predicate" } unless predicate

      visited = {}
      queue = [[initial, [initial], []]]
      visited_count = 0
      until queue.empty?
        state_id, state_path, edge_path = queue.shift
        next if visited[state_id]

        visited[state_id] = true
        visited_count += 1
        return inconclusive(property, "safety", limit) if visited_count > limit

        state = states.fetch(state_id)
        unless SpecExpression.truthy?(SpecExpression.evaluate(predicate, state.fetch("values", {})))
          return {
            "id" => property["id"],
            "kind" => "safety",
            "quantifier" => "universal",
            "temporal_operator" => "G",
            "status" => "failed",
            "counterexample" => {
              "states" => state_path,
              "edges" => edge_path.map { |e| edge_summary(e) },
              "edge_ids" => edge_path.map { |e| e.fetch("id") },
              "actions" => edge_path.map { |e| { "action" => e["action"] || e["id"], "id" => e["id"], "from" => e["from"], "to" => e["to"] } },
              "violated_predicate" => predicate,
              "violating_state" => state
            }
          }
        end
        enabled_by_from.fetch(state_id, []).each do |transition|
          to_state = transition.fetch("to")
          queue << [to_state, state_path + [to_state], edge_path + [transition]] unless visited[to_state]
        end
      end
      {
        "id" => property["id"],
        "kind" => "safety",
        "quantifier" => "universal",
        "temporal_operator" => "G",
        "status" => "passed",
        "states_checked" => visited_count,
        "predicate" => predicate
      }
    end

    # Existential reachability: EF target
    def check_ef(property, states, initial, enabled_by_from, limit)
      target = property["target"]
      return { "id" => property["id"], "kind" => "ef", "status" => "unsupported", "reason" => "ef needs a declared target state" } unless states.key?(target)

      result = shortest_edge_path(initial, target, enabled_by_from, limit)
      return inconclusive(property, "ef", limit) if result == :inconclusive

      if result
        {
          "id" => property["id"],
          "kind" => "ef",
          "quantifier" => "existential",
          "temporal_operator" => "EF",
          "status" => "passed",
          "target" => target,
          "witness_path" => result[:states],
          "witness_edges" => result[:edges].map { |e| edge_summary(e) },
          "witness_edge_ids" => result[:edges].map { |e| e.fetch("id") }
        }
      else
        {
          "id" => property["id"],
          "kind" => "ef",
          "quantifier" => "existential",
          "temporal_operator" => "EF",
          "status" => "failed",
          "target" => target,
          "counterexample" => { "states" => [initial], "reason" => "target state #{target} is not reachable from #{initial}" }
        }
      end
    end

    # Universal eventuality: AF target (used for both "af" and "eventually" — never weakened to EF!)
    def check_af(property, machine, states, initial, transitions, enabled_by_from, limit, deadlock_semantics)
      kind = property.fetch("kind")
      target = property["target"]
      unless states.key?(target)
        return { "id" => property["id"], "kind" => kind, "status" => "unsupported",
                 "reason" => "#{kind} needs a declared target state" }
      end

      fairness = normalize_fairness(property, transitions)
      if fairness == :unsupported
        return { "id" => property["id"], "kind" => kind, "status" => "unsupported",
                 "reason" => "unsupported fairness specification #{property['fairness'].inspect}" }
      end

      # Check vacuity: does ANY admissible execution exist from initial in the full graph?
      full_reach = reachable_subgraph(initial, enabled_by_from, limit)
      return inconclusive(property, kind, limit) if full_reach == :inconclusive

      unless has_admissible_execution?(full_reach, enabled_by_from, fairness)
        return {
          "id" => property["id"],
          "kind" => kind,
          "quantifier" => "universal",
          "temporal_operator" => "AF",
          "status" => "inconclusive",
          "vacuous" => true,
          "fairness" => fairness[:label],
          "reason" => "fairness assumptions are unsatisfiable (no admissible execution from #{initial})"
        }
      end

      if initial == target
        return {
          "id" => property["id"],
          "kind" => kind,
          "quantifier" => "universal",
          "temporal_operator" => "AF",
          "status" => "passed",
          "target" => target,
          "fairness" => fairness[:label],
          "states_checked" => 1,
          "note" => "initial state already satisfies target"
        }
      end

      # Explore reachable subgraph avoiding `target`
      avoid_reach = reachable_subgraph(initial, enabled_by_from, limit, avoid_target: target)
      return inconclusive(property, kind, limit) if avoid_reach == :inconclusive

      # 1. Check admissible deadlock/terminal state avoiding target
      deadlock_state = avoid_reach[:nodes].find { |sid| enabled_by_from.fetch(sid, []).empty? }
      if deadlock_state
        prefix = reconstruct_prefix(initial, deadlock_state, avoid_reach[:parent])
        cex = build_deadlock_counterexample(
          prefix_states: prefix[:states],
          prefix_edges: prefix[:edges],
          terminal_state: deadlock_state,
          fairness: fairness,
          deadlock_semantics: deadlock_semantics,
          reason: "reachable deadlock state #{deadlock_state} avoids #{target}"
        )
        cex["replay_verified"] = verify_counterexample(machine, property, cex)
        return {
          "id" => property["id"],
          "kind" => kind,
          "quantifier" => "universal",
          "temporal_operator" => "AF",
          "status" => "failed",
          "target" => target,
          "fairness" => fairness[:label],
          "counterexample" => cex
        }
      end

      # 2. Check reachable fair cycle (SCC) avoiding target
      cycle = find_fair_cycle_in_subgraph(avoid_reach[:nodes], avoid_reach[:adj], enabled_by_from, fairness)
      if cycle
        prefix = reconstruct_prefix(initial, cycle[:entry], avoid_reach[:parent])
        cex = build_lasso_counterexample(
          prefix_states: prefix[:states],
          prefix_edges: prefix[:edges],
          cycle_states: cycle[:states],
          cycle_edges: cycle[:edges],
          fairness: fairness,
          reason: "reachable fair cycle avoids #{target}"
        )
        cex["replay_verified"] = verify_counterexample(machine, property, cex)
        return {
          "id" => property["id"],
          "kind" => kind,
          "quantifier" => "universal",
          "temporal_operator" => "AF",
          "status" => "failed",
          "target" => target,
          "fairness" => fairness[:label],
          "counterexample" => cex
        }
      end

      {
        "id" => property["id"],
        "kind" => kind,
        "quantifier" => "universal",
        "temporal_operator" => "AF",
        "status" => "passed",
        "target" => target,
        "fairness" => fairness[:label],
        "states_checked" => avoid_reach[:nodes].length,
        "note" => "all admissible executions from #{initial} reach #{target} in the finite graph"
      }
    end

    # Universal leads-to: G(from -> F to)
    def check_leads_to(property, machine, states, initial, transitions, enabled_by_from, limit, deadlock_semantics)
      from = property["from"]
      to = property["to"]
      unless states.key?(from) && states.key?(to)
        return { "id" => property["id"], "kind" => "leads_to", "status" => "unsupported",
                 "reason" => "from/to states must be declared" }
      end

      fairness = normalize_fairness(property, transitions)
      if fairness == :unsupported
        return { "id" => property["id"], "kind" => "leads_to", "status" => "unsupported",
                 "reason" => "unsupported fairness specification #{property['fairness'].inspect}" }
      end

      full_reach = reachable_subgraph(initial, enabled_by_from, limit)
      return inconclusive(property, "leads_to", limit) if full_reach == :inconclusive

      unless has_admissible_execution?(full_reach, enabled_by_from, fairness)
        return {
          "id" => property["id"],
          "kind" => "leads_to",
          "quantifier" => "universal",
          "temporal_operator" => "G(p -> F q)",
          "status" => "inconclusive",
          "vacuous" => true,
          "fairness" => fairness[:label],
          "reason" => "fairness assumptions are unsatisfiable (no admissible execution from #{initial})"
        }
      end

      unless full_reach[:nodes].include?(from)
        return {
          "id" => property["id"],
          "kind" => "leads_to",
          "quantifier" => "universal",
          "temporal_operator" => "G(p -> F q)",
          "status" => "inconclusive",
          "vacuous" => true,
          "reason" => "source state #{from} is not reachable from #{initial}",
          "fairness" => fairness[:label]
        }
      end

      if from == to
        return {
          "id" => property["id"],
          "kind" => "leads_to",
          "quantifier" => "universal",
          "temporal_operator" => "G(p -> F q)",
          "status" => "passed",
          "from" => from,
          "to" => to,
          "fairness" => fairness[:label],
          "states_checked" => full_reach[:nodes].length,
          "note" => "trigger state equals target state"
        }
      end

      prefix_to_from = reconstruct_prefix(initial, from, full_reach[:parent])
      avoid_reach = reachable_subgraph(from, enabled_by_from, limit, avoid_target: to)
      return inconclusive(property, "leads_to", limit) if avoid_reach == :inconclusive

      # 1. Check reachable fair cycle (SCC) avoiding `to` (does NOT need to return to `from`!)
      cycle = find_fair_cycle_in_subgraph(avoid_reach[:nodes], avoid_reach[:adj], enabled_by_from, fairness)
      if cycle
        mid_prefix = reconstruct_prefix(from, cycle[:entry], avoid_reach[:parent])
        combined_states = prefix_to_from[:states] + mid_prefix[:states][1..]
        combined_edges = prefix_to_from[:edges] + mid_prefix[:edges]
        cex = build_lasso_counterexample(
          prefix_states: combined_states,
          prefix_edges: combined_edges,
          cycle_states: cycle[:states],
          cycle_edges: cycle[:edges],
          fairness: fairness,
          reason: "reachable cycle avoids #{to}"
        )
        cex["trigger_state"] = from
        cex["replay_verified"] = verify_counterexample(machine, property, cex)
        return {
          "id" => property["id"],
          "kind" => "leads_to",
          "quantifier" => "universal",
          "temporal_operator" => "G(p -> F q)",
          "status" => "failed",
          "from" => from,
          "to" => to,
          "fairness" => fairness[:label],
          "counterexample" => cex
        }
      end

      # 2. Check reachable deadlock/terminal state avoiding `to`
      deadlock_state = avoid_reach[:nodes].find { |sid| enabled_by_from.fetch(sid, []).empty? }
      if deadlock_state
        mid_prefix = reconstruct_prefix(from, deadlock_state, avoid_reach[:parent])
        combined_states = prefix_to_from[:states] + mid_prefix[:states][1..]
        combined_edges = prefix_to_from[:edges] + mid_prefix[:edges]
        cex = build_deadlock_counterexample(
          prefix_states: combined_states,
          prefix_edges: combined_edges,
          terminal_state: deadlock_state,
          fairness: fairness,
          deadlock_semantics: deadlock_semantics,
          reason: "reachable deadlock state #{deadlock_state} avoids #{to}"
        )
        cex["trigger_state"] = from
        cex["replay_verified"] = verify_counterexample(machine, property, cex)
        return {
          "id" => property["id"],
          "kind" => "leads_to",
          "quantifier" => "universal",
          "temporal_operator" => "G(p -> F q)",
          "status" => "failed",
          "from" => from,
          "to" => to,
          "fairness" => fairness[:label],
          "counterexample" => cex
        }
      end

      {
        "id" => property["id"],
        "kind" => "leads_to",
        "quantifier" => "universal",
        "temporal_operator" => "G(p -> F q)",
        "status" => "passed",
        "from" => from,
        "to" => to,
        "fairness" => fairness[:label],
        "states_checked" => avoid_reach[:nodes].length,
        "note" => "no admissible cycle or deadlock avoids #{to} from #{from} in the finite graph"
      }
    end

    def check_deadlock(property, states, initial, enabled_by_from, limit)
      queue = [[initial, [initial], []]]
      visited = {}
      visited_count = 0
      until queue.empty?
        state_id, state_path, edge_path = queue.shift
        next if visited[state_id]

        visited[state_id] = true
        visited_count += 1
        return inconclusive(property, "deadlock", limit) if visited_count > limit

        outgoing = enabled_by_from.fetch(state_id, [])
        if outgoing.empty? && state_id != property["except"]
          return {
            "id" => property["id"],
            "kind" => "deadlock",
            "status" => "failed",
            "counterexample" => {
              "states" => state_path,
              "edges" => edge_path.map { |e| edge_summary(e) },
              "edge_ids" => edge_path.map { |e| e.fetch("id") },
              "terminal_state" => state_id,
              "reason" => "reachable deadlock state"
            }
          }
        end
        outgoing.each do |transition|
          to_state = transition.fetch("to")
          queue << [to_state, state_path + [to_state], edge_path + [transition]] unless visited[to_state]
        end
      end
      { "id" => property["id"], "kind" => "deadlock", "status" => "passed", "states_checked" => visited_count }
    end

    def normalize_fairness(property, transitions)
      raw = property["fairness"]
      if raw.nil? || raw == "none"
        { mode: "none", actions: [], label: "none" }
      elsif raw == "weak" || raw == "strong"
        actions = transitions.select { |t| t["fair"] == true }.map { |t| t["action"] || t["id"] }.uniq
        { mode: raw, actions: actions, label: raw }
      elsif raw.is_a?(Hash)
        mode = raw["kind"] || raw["mode"]
        return :unsupported unless FAIRNESS_MODES.include?(mode)
        actions = if raw.key?("actions")
          Array(raw["actions"]).map(&:to_s).uniq
        else
          transitions.select { |t| t["fair"] == true }.map { |t| t["action"] || t["id"] }.uniq
        end
        { mode: mode, actions: actions, label: mode }
      else
        :unsupported
      end
    end

    def evaluate_transitions(states, transitions_by_from, constants)
      errors = []
      enabled = {}
      transitions_by_from.each do |from_id, rows|
        values = states.fetch(from_id).fetch("values", {})
        env = constants.merge(values)
        enabled[from_id] = rows.select do |transition|
          guard = transition["guard"]
          next true if guard.nil? || guard.to_s.strip.empty? || guard == "true"

          begin
            SpecExpression.truthy?(SpecExpression.evaluate(guard, env))
          rescue SpecExpression::ParseError, SpecExpression::EvaluationError => error
            errors << {
              "transition_id" => transition["id"],
              "from" => from_id,
              "to" => transition["to"],
              "guard" => guard,
              "error" => "#{error.class}: #{error.message}"
            }
            false
          end
        end
      end
      { enabled_by_from: enabled, errors: errors }
    end

    def reachable_subgraph(start, enabled_by_from, limit, avoid_target: nil)
      return { nodes: [], adj: {}, parent: {} } if avoid_target && start == avoid_target

      visited = { start => true }
      parent = {}
      adj = {}
      queue = [start]
      until queue.empty?
        u = queue.shift
        return :inconclusive if visited.length > limit

        outs = enabled_by_from.fetch(u, []).reject { |e| avoid_target && e.fetch("to") == avoid_target }
        adj[u] = outs
        outs.each do |e|
          v = e.fetch("to")
          next if visited[v]

          visited[v] = true
          return :inconclusive if visited.length > limit

          parent[v] = [u, e]
          queue << v
        end
      end
      { nodes: visited.keys, adj: adj, parent: parent }
    end

    def reconstruct_prefix(start, dest, parent)
      states = [dest]
      edges = []
      cur = dest
      while cur != start
        prev_state, edge = parent.fetch(cur)
        edges.unshift(edge)
        states.unshift(prev_state)
        cur = prev_state
      end
      { states: states, edges: edges }
    end

    def has_admissible_execution?(full_reach, enabled_by_from, fairness)
      return true if full_reach[:nodes].any? { |sid| enabled_by_from.fetch(sid, []).empty? }

      !find_fair_cycle_in_subgraph(full_reach[:nodes], full_reach[:adj], enabled_by_from, fairness).nil?
    end

    # Tarjan's strongly connected components on (nodes, adj)
    def tarjan_sccs(nodes, adj)
      node_set = nodes.to_h { |n| [n, true] }
      index = 0
      indices = {}
      lowlink = {}
      stack = []
      on_stack = {}
      sccs = []

      strongconnect = lambda do |v|
        indices[v] = index
        lowlink[v] = index
        index += 1
        stack.push(v)
        on_stack[v] = true

        Array(adj[v]).each do |edge|
          w = edge.fetch("to")
          next unless node_set[w]

          if !indices.key?(w)
            strongconnect.call(w)
            lowlink[v] = [lowlink[v], lowlink[w]].min
          elsif on_stack[w]
            lowlink[v] = [lowlink[v], indices[w]].min
          end
        end

        if lowlink[v] == indices[v]
          comp = []
          loop do
            w = stack.pop
            on_stack[w] = false
            comp << w
            break if w == v
          end
          sccs << comp
        end
      end

      nodes.each { |v| strongconnect.call(v) unless indices.key?(v) }
      sccs
    end

    def nontrivial_scc?(scc, adj)
      return true if scc.length > 1
      return false if scc.empty?

      v = scc.first
      Array(adj[v]).any? { |e| e.fetch("to") == v }
    end

    def action_enabled_at?(state_id, action, enabled_by_from)
      enabled_by_from.fetch(state_id, []).any? { |e| (e["action"] || e["id"]) == action }
    end

    def find_fair_cycle_in_subgraph(nodes, adj, all_enabled_by_from, fairness)
      return nil if nodes.empty?

      sccs = tarjan_sccs(nodes, adj)
      sccs.each do |scc|
        next unless nontrivial_scc?(scc, adj)

        scc_set = scc.to_h { |n| [n, true] }
        internal_adj = {}
        internal_edges = []
        scc.each do |u|
          outs = Array(adj[u]).select { |e| scc_set[e.fetch("to")] }
          internal_adj[u] = outs
          internal_edges.concat(outs)
        end

        case fairness[:mode]
        when "none"
          return extract_closed_walk(scc, internal_adj, required_edges: [internal_edges.first], cover_all_states: false)
        when "weak"
          # A fair action is violated on S iff it is enabled in EVERY state of S and has NO internal edge in S.
          continuously_enabled = fairness[:actions].select do |act|
            scc.all? { |u| action_enabled_at?(u, act, all_enabled_by_from) }
          end
          violated = continuously_enabled.any? do |act|
            internal_edges.none? { |e| (e["action"] || e["id"]) == act }
          end
          next if violated

          # Build a closed walk covering all states in S and at least one internal edge for each continuously enabled fair action.
          req_edges = continuously_enabled.map { |act| internal_edges.find { |e| (e["action"] || e["id"]) == act } }.compact
          req_edges = [internal_edges.first] if req_edges.empty?
          return extract_closed_walk(scc, internal_adj, required_edges: req_edges, cover_all_states: true)
        when "strong"
          # Emerson-Lei exact SCC pruning for strong fairness:
          # Remove states where any fair action is enabled that has NO internal edge in S, and recurse.
          enabled_fair = fairness[:actions].select do |act|
            scc.any? { |u| action_enabled_at?(u, act, all_enabled_by_from) }
          end
          bad_actions = enabled_fair.select do |act|
            internal_edges.none? { |e| (e["action"] || e["id"]) == act }
          end
          if bad_actions.empty?
            req_edges = enabled_fair.map { |act| internal_edges.find { |e| (e["action"] || e["id"]) == act } }.compact
            req_edges = [internal_edges.first] if req_edges.empty?
            return extract_closed_walk(scc, internal_adj, required_edges: req_edges, cover_all_states: false)
          else
            remaining = scc.reject do |u|
              bad_actions.any? { |act| action_enabled_at?(u, act, all_enabled_by_from) }
            end
            found = find_fair_cycle_in_subgraph(remaining, internal_adj, all_enabled_by_from, fairness)
            return found if found
          end
        end
      end
      nil
    end

    # Construct a valid non-empty closed walk inside a strongly connected component
    # that traverses every edge in `required_edges` (and optionally visits all states in `scc`).
    def extract_closed_walk(scc, internal_adj, required_edges:, cover_all_states:)
      first_edge = required_edges.first
      entry = first_edge.fetch("from")
      walk_edges = [first_edge]
      cur = first_edge.fetch("to")

      required_edges[1..].each do |req_edge|
        if cur != req_edge.fetch("from")
          connector = bfs_internal_edges(cur, req_edge.fetch("from"), internal_adj)
          walk_edges.concat(connector)
        end
        walk_edges << req_edge
        cur = req_edge.fetch("to")
      end

      if cover_all_states
        visited_in_walk = { entry => true }
        walk_edges.each { |e| visited_in_walk[e.fetch("from")] = true; visited_in_walk[e.fetch("to")] = true }
        scc.each do |st|
          next if visited_in_walk[st]

          connector = bfs_internal_edges(cur, st, internal_adj)
          walk_edges.concat(connector)
          connector.each { |e| visited_in_walk[e.fetch("to")] = true }
          cur = st
        end
      end

      if cur != entry
        closing = bfs_internal_edges(cur, entry, internal_adj)
        walk_edges.concat(closing)
      end

      cycle_states = walk_edges.map { |e| e.fetch("from") }
      { entry: entry, states: cycle_states, edges: walk_edges }
    end

    def bfs_internal_edges(start, dest, internal_adj)
      return [] if start == dest

      visited = { start => true }
      queue = [[start, []]]
      until queue.empty?
        u, path = queue.shift
        Array(internal_adj[u]).each do |e|
          v = e.fetch("to")
          return path + [e] if v == dest
          next if visited[v]

          visited[v] = true
          queue << [v, path + [e]]
        end
      end
      raise InvalidModel, "internal SCC path not found from #{start} to #{dest}"
    end

    def build_lasso_counterexample(prefix_states:, prefix_edges:, cycle_states:, cycle_edges:, fairness:, reason:)
      full_states = prefix_states + cycle_edges.map { |e| e.fetch("to") }
      all_edges = prefix_edges + cycle_edges
      {
        "kind" => "lasso",
        "prefix_states" => prefix_states,
        "prefix_edges" => prefix_edges.map { |e| edge_summary(e) },
        "cycle_states" => cycle_states,
        "cycle_edges" => cycle_edges.map { |e| edge_summary(e) },
        "states" => full_states,
        "edge_ids" => all_edges.map { |e| e.fetch("id") },
        "actions" => all_edges.map { |e| { "id" => e.fetch("id"), "action" => e["action"] || e["id"], "from" => e["from"], "to" => e["to"] } },
        "fairness" => fairness[:label],
        "reason" => reason
      }
    end

    def build_deadlock_counterexample(prefix_states:, prefix_edges:, terminal_state:, fairness:, deadlock_semantics:, reason:)
      {
        "kind" => "deadlock",
        "deadlock_semantics" => deadlock_semantics,
        "terminal_state" => terminal_state,
        "prefix_states" => prefix_states,
        "prefix_edges" => prefix_edges.map { |e| edge_summary(e) },
        "cycle_states" => deadlock_semantics == "stutter" ? [terminal_state] : [],
        "cycle_edges" => [],
        "states" => prefix_states,
        "edge_ids" => prefix_edges.map { |e| e.fetch("id") },
        "actions" => prefix_edges.map { |e| { "id" => e.fetch("id"), "action" => e["action"] || e["id"], "from" => e["from"], "to" => e["to"] } },
        "fairness" => fairness[:label],
        "reason" => reason
      }
    end

    # Independent counterexample replay checker (32.R2 / 32.R3):
    # Re-validates every edge ID, guard, closure, avoidance, and fairness condition from scratch.
    def verify_counterexample(machine, property, counterexample)
      states = Array(machine.fetch("states")).to_h { |s| [s.fetch("id"), s] }
      transitions_by_id = Array(machine.fetch("transitions")).to_h { |t| [t.fetch("id"), t] }
      constants = machine.fetch("constants", {})
      transitions_by_from = Array(machine.fetch("transitions")).group_by { |t| t.fetch("from") }
      eval_res = evaluate_transitions(states, transitions_by_from, constants)
      return false unless eval_res[:errors].empty?

      enabled_by_from = eval_res[:enabled_by_from]
      prefix_states = counterexample.fetch("prefix_states")
      prefix_edges = counterexample.fetch("prefix_edges")
      cycle_states = counterexample.fetch("cycle_states")
      cycle_edges = counterexample.fetch("cycle_edges")

      return false unless prefix_states.first == machine.fetch("initial")
      return false unless prefix_states.length == prefix_edges.length + 1

      # Verify every prefix edge
      prefix_edges.each_with_index do |esum, idx|
        orig = transitions_by_id[esum["id"]]
        return false unless orig
        return false unless orig["from"] == prefix_states[idx] && orig["to"] == prefix_states[idx + 1]
        return false unless (orig["action"] || orig["id"]) == esum["action"]
        return false unless enabled_by_from.fetch(orig["from"], []).any? { |e| e["id"] == orig["id"] }
      end

      kind = property.fetch("kind")
      fairness = normalize_fairness(property, Array(machine.fetch("transitions")))
      return false if fairness == :unsupported

      if counterexample["kind"] == "deadlock"
        term = counterexample.fetch("terminal_state")
        return false unless prefix_states.last == term
        return false unless enabled_by_from.fetch(term, []).empty?
      elsif counterexample["kind"] == "lasso"
        return false if cycle_edges.empty? || cycle_states.empty?
        return false unless prefix_states.last == cycle_states.first
        return false unless cycle_states.length == cycle_edges.length

        # Verify every cycle edge INCLUDING the closing edge
        cycle_edges.each_with_index do |esum, idx|
          orig = transitions_by_id[esum["id"]]
          return false unless orig
          expected_from = cycle_states[idx]
          expected_to = idx + 1 < cycle_states.length ? cycle_states[idx + 1] : cycle_states.first
          return false unless orig["from"] == expected_from && orig["to"] == expected_to
          return false unless (orig["action"] || orig["id"]) == esum["action"]
          return false unless enabled_by_from.fetch(orig["from"], []).any? { |e| e["id"] == orig["id"] }
        end

        # Verify fairness on the cycle
        taken_actions = cycle_edges.map { |e| e["action"] }
        case fairness[:mode]
        when "weak"
          fairness[:actions].each do |act|
            if cycle_states.all? { |sid| action_enabled_at?(sid, act, enabled_by_from) }
              return false unless taken_actions.include?(act)
            end
          end
        when "strong"
          fairness[:actions].each do |act|
            if cycle_states.any? { |sid| action_enabled_at?(sid, act, enabled_by_from) }
              return false unless taken_actions.include?(act)
            end
          end
        end
      else
        return false
      end

      # Verify avoidance of target
      if %w[af eventually].include?(kind)
        target = property.fetch("target")
        return false if prefix_states.include?(target) || cycle_states.include?(target)
      elsif kind == "leads_to"
        from = property.fetch("from")
        to = property.fetch("to")
        trig_idx = prefix_states.index(from)
        return false if trig_idx.nil?
        suffix_states = prefix_states[trig_idx..] + cycle_states
        return false if suffix_states.include?(to)
      end

      true
    end

    def edge_summary(edge)
      {
        "id" => edge.fetch("id"),
        "action" => edge["action"] || edge.fetch("id"),
        "from" => edge.fetch("from"),
        "to" => edge.fetch("to"),
        "fair" => edge["fair"] == true
      }
    end

    def shortest_edge_path(initial, target, enabled_by_from, limit)
      return { states: [initial], edges: [] } if initial == target

      queue = [[initial, [initial], []]]
      visited = { initial => true }
      until queue.empty?
        state_id, path, edges = queue.shift
        return :inconclusive if visited.length > limit

        enabled_by_from.fetch(state_id, []).each do |transition|
          next_state = transition.fetch("to")
          return { states: path + [next_state], edges: edges + [transition] } if next_state == target
          next if visited[next_state]

          visited[next_state] = true
          return :inconclusive if visited.length > limit

          queue << [next_state, path + [next_state], edges + [transition]]
        end
      end
      nil
    end

    def aggregate(rows)
      return "not_checked" if rows.empty?
      return "failed" if rows.any? { |row| row.fetch("status") == "failed" }
      return "inconclusive" if rows.any? { |row| %w[inconclusive unknown vacuous].include?(row.fetch("status")) }
      return "unsupported" if rows.any? { |row| row.fetch("status") == "unsupported" }

      "passed"
    end

    def inconclusive(property, kind, limit)
      { "id" => property["id"], "kind" => kind, "status" => "inconclusive",
        "reason" => "finite search limit #{limit} exceeded; no conclusion" }
    end
  end
end
