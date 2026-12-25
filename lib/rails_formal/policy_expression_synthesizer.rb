# frozen_string_literal: true

require "digest"
require "open3"
require "tmpdir"
require_relative "policy_expression"
require_relative "policy_expression_distinguisher"
require_relative "policy_feature_tier"

module RailsFormal
  # 事実表（観測行と結果）から、全行と一致する最小の真偽値式を LLM なしで合成する。
  # 手法は観測同値による下からの列挙（bottom-up enumerative synthesis）: 式を「各行での真偽」のビット列で同一視し、
  # 小さい式から順に not / and / or で組み上げ、結果列と一致する最初の式を返す。
  # 返す式は「観測と一致する最小の式」であり、業務要件として正しいとは限らない。観測されていない入力では別の式も成立しうる。
  module PolicyExpressionSynthesizer
    MAX_CONSTANTS_PER_VARIABLE = 12
    DEFAULT_MAX_EXPRESSION_SIZE = 15
    DEFAULT_MAX_CLASSES = 400_000
    MAX_CANDIDATES = 12
    SYGUS_TIMEOUT_SECONDS = 30

    # #23 The declared grammar is deliberately small and explicit. Changing
    # this table changes the search space, so reports must name it.
    GRAMMAR = {
      "atoms" => [
        "bool_variable", "variable == observed_constant", "set.contains(observed_element)",
        "set.size() > 0", "int_variable == int_variable"
      ],
      "connectives" => %w[not and or],
      "constants" => "observed_values_only",
      "max_atom_nodes" => 7,
      "max_constants_per_variable" => MAX_CONSTANTS_PER_VARIABLE
    }.freeze
    SEMANTIC_COST = {
      "node_weight" => 1,
      "literal_weight" => 2,
      "id_literal_weight" => 8,
      "sql_result_weight" => 2,
      "sql_parameter_weight" => 4,
      "execution_trace_weight" => 8,
      "description" => "declared heuristic: nodes + 2*literals + 8 per id==constant atom + 2/4/8 per atom whose highest variable tier is sql_result/sql_parameter/execution_trace; reported and used only for candidate ranking"
    }.freeze

    PE = PolicyExpression
    # 同じ行ごとの真偽（ビット列）になる式の同値類。representative が最小の式、alternatives は同じ列になる別の原子命題。
    Equivalence = Struct.new(:vector, :representative, :size, :alternatives)

    # #23 Real SyGuS export for the boolean fragment. The enumerative search is
    # still what guarantees minimality relative to the declared grammar; the
    # SyGuS call is an independent solver check of the same grammar and spec.
    # A solver that lacks SyGuS support is reported as `unsupported`, not as a
    # pass or as evidence of nonexistence.
    module SyGuS
      class Unsupported < StandardError; end

      module_function

      def supported?(facts)
        facts.fetch("variables").all? { |variable| variable.fetch("type") == "bool" }
      end

      def script(facts)
        raise Unsupported, "SyGuS export supports boolean variables only" unless supported?(facts)

        variables = facts.fetch("variables").map { _1.fetch("name") }
        lines = ["(set-logic LIA)"]
        if variables.empty?
          # A constant specification has no synth-fun arguments. Keep the call
          # explicit so a solver cannot silently widen the grammar.
          lines << "(synth-fun f () Bool"
          lines << "  ((B Bool))"
          lines << "  ((B Bool (true false (not B) (and B B) (or B B)))))"
        else
          arguments = variables.map { |name| "(#{name} Bool)" }.join(" ")
          lines << "(synth-fun f (#{arguments}) Bool"
          lines << "  ((B Bool))"
          lines << "  ((B Bool (#{variables.join(' ')} true false (not B) (and B B) (or B B)))))"
        end
        variables.each { |name| lines << "(declare-var #{name} Bool)" }
        facts.fetch("rows").each do |row|
          arguments = variables.map { |name| row.fetch("values").fetch(name) }.join(" ")
          term = variables.empty? ? "f" : "(f #{arguments})"
          lines << "(constraint (= #{term} #{row.fetch('result') ? 'true' : 'false'}))"
        end
        lines << "(check-synth)"
        "#{lines.join("\n")}\n"
      end

      # Returns { status, expression, solver, ... } with status one of
      # candidate | no_solution | unsupported | solver_unavailable | solver_error.
      def solve(facts, timeout_seconds: SYGUS_TIMEOUT_SECONDS)
        return { "status" => "unsupported", "reason" => "non-boolean grammar cannot be exported to SyGuS" } unless supported?(facts)

        source = script(facts)
        command = solver_command(timeout_seconds)
        return { "status" => "solver_unavailable", "reason" => "no SyGuS-capable cvc5 or z3 on PATH", "script" => source } unless command

        Dir.mktmpdir("rails_formal_sygus") do |directory|
          path = File.join(directory, "policy.sy")
          File.write(path, source)
          executable, arguments, label = command
          argv = [executable, *arguments, solver_path(path)]
          output, status = Open3.capture2e(*argv)
          parsed = parse_output(output, status, facts: facts)
          parsed.merge("solver" => label, "script_sha256" => Digest::SHA256.hexdigest(source),
                       "timeout_seconds" => timeout_seconds, "timeout_enforced" => label.start_with?("cvc5"))
        end
      rescue Unsupported => error
        { "status" => "unsupported", "reason" => error.message }
      rescue SystemCallError => error
        { "status" => "solver_unavailable", "reason" => "#{error.class}: #{error.message}" }
      end

      def solver_command(timeout_seconds)
        milliseconds = (timeout_seconds * 1000).to_i
        explicit = ENV["CVC5_BIN"].to_s
        if wsl_required?(explicit)
          # A Linux cvc5 binary reached through WSL; the temp file path is
          # translated to /mnt/<drive>/... before it is passed.
          return ["wsl", ["-e", explicit, "--lang", "sygus2", "--tlimit=#{milliseconds}"], "cvc5-wsl"]
        end
        return [explicit, ["--lang", "sygus2", "--tlimit=#{milliseconds}"], "cvc5"] unless explicit.empty?

        return [PolicyExpressionDistinguisher::Z3_EXECUTABLE, ["-T:#{timeout_seconds}"], "z3"] if z3_available?

        nil
      end

      def wsl_required?(path)
        path.start_with?("/") && RUBY_PLATFORM.match?(/mingw|mswin/)
      end

      def z3_available?
        _output, status = Open3.capture2e(PolicyExpressionDistinguisher::Z3_EXECUTABLE, "--version")
        status.success?
      rescue SystemCallError
        false
      end

      def solver_path(path)
        return path unless wsl_required?(ENV["CVC5_BIN"].to_s)

        drive = path[0].downcase
        "/mnt/#{drive}/#{path[3..].tr('\\', '/')}"
      end

      def parse_output(output, status, facts: nil)
        text = output.to_s.dup.force_encoding(Encoding::UTF_8).scrub
        return { "status" => "unsupported", "detail" => first_lines(text) } if text.match?(/unsupported/i)
        return { "status" => "timeout", "detail" => first_lines(text) } if text.match?(/timeout|interrupted|tlimit|killed/i)
        error = { "status" => "solver_error", "detail" => first_lines(text) }
        return error unless status.success?
        return { "status" => "no_solution" } if text.strip == "infeasible"
        return { "status" => "unknown" } if %w[unknown fail].include?(text.strip)
        first = text.lines.find { |line| line.include?("(define-fun") }
        if first
          tree = parse_sexpr(text)
          return error unless tree.is_a?(Array) && tree.size == 1
          definition = tree.first
          return error unless definition.is_a?(Array) && definition.size == 5 &&
                              definition.first(2) == %w[define-fun f] && definition[3] == "Bool"
          node = to_ast(definition.last)
          if facts
            parameters = facts.fetch("variables").map { |variable| [variable.fetch("name"), "Bool"] }
            return error unless definition[2] == parameters
            return error unless (PE.variables(node) - parameters.map(&:first)).empty?
            return error unless facts.fetch("rows").all? do |row|
              PE.evaluate_row(node, row.fetch("values")) == row.fetch("result")
            end
          end
          return { "status" => "candidate", "expression" => PE.to_quint(node), "detail" => first_lines(text) }
        end
        error
      end

      def first_lines(text)
        text.lines.first(8).join
      end

      def parse_sexpr(text)
        tokens = text.gsub("(", " ( ").gsub(")", " ) ").split
        tree = parse_tokens(tokens)
        tree if tokens.empty?
      end

      def parse_tokens(tokens)
        token = tokens.shift
        return nil if token.nil?
        return token unless token == "("

        list = []
        until tokens.empty?
          break if tokens.first == ")"

          list << parse_tokens(tokens)
        end
        return nil unless tokens.shift == ")"
        list
      end

      def sexpr_to_quint(expression)
        PE.to_quint(to_ast(expression))
      end

      def to_ast(expression)
        case expression
        when String
          return PE::Literal.new(true) if expression == "true"
          return PE::Literal.new(false) if expression == "false"

          PE::Variable.new(expression)
        when Array
          operator, *operands = expression
          children = operands.map { |operand| to_ast(operand) }
          case [operator, children.length]
          when ["not", 1] then PE::Not.new(children.first)
          when ["and", 2] then PE::And.new(*children)
          when ["or", 2] then PE::Or.new(*children)
          else raise Unsupported, "SyGuS candidate uses syntax outside the declared grammar: #{expression.inspect}"
          end
        else
          raise Unsupported, "unreadable SyGuS candidate: #{expression.inspect}"
        end
      end
    end

    module_function

    # @return [Hash] status: constant_result | synthesized | no_expression_within_budget | contradictory_observations
    # max_tier を渡すと、その階層（PolicyFeatureTier）までの変数だけを使う。
    def synthesize(facts, max_size: DEFAULT_MAX_EXPRESSION_SIZE, max_classes: DEFAULT_MAX_CLASSES, max_tier: nil, allow_id_literals: true)
      facts = restrict_to_tier(facts, max_tier) if max_tier
      rows = facts.fetch("rows")
      raise ArgumentError, "max_size must be a positive integer" unless max_size.is_a?(Integer) && max_size.positive?
      raise ArgumentError, "max_classes must be a positive integer" unless max_classes.is_a?(Integer) && max_classes.positive?
      raise ArgumentError, "expected Boolean observations" unless rows.all? { |row| [true, false].include?(row.fetch("result")) }

      conflicting = rows.group_by { |row| row.fetch("values") }.any? do |_, group|
        group.any? { |row| row.fetch("result") != group.first.fetch("result") }
      end
      return { "status" => "contradictory_observations" } if conflicting || !facts.fetch("insufficient_observation_groups", []).empty?
      raise ArgumentError, "facts have no rows" if rows.empty?

      environments = rows.map { |row| row.fetch("values").transform_values { PE.parse_value(_1) } }
      target = rows.each_with_index.sum { |row, index| row.fetch("result") ? 1 << index : 0 }
      all_rows = (1 << rows.length) - 1
      return constant_result(target == all_rows) if target.zero? || target == all_rows

      atom_classes = build_atom_classes(facts, environments, allow_id_literals, max_tier)
      search(atom_classes, target, all_rows, rows.length, max_size, max_classes)
    end

    def restrict_to_tier(facts, max_tier)
      allowed = PolicyFeatureTier.rank(max_tier)
      facts.merge("variables" => facts.fetch("variables").select { PolicyFeatureTier.rank(PolicyFeatureTier.tier_of(_1.fetch("name"))) <= allowed })
    end

    # 意味のない説明を避ける。優先順は (識別子の定数比較を使うか, 使った最高階層, 式の大きさ) の辞書式順序。
    # 識別子の定数比較は偶然、実行の痕跡は代理変数で、どちらも大きさだけの最小化では選ばれやすい。
    # 識別子の定数比較なしで階層を上げながら探し、見つからないときだけ識別子の定数比較を許す。
    def synthesize_by_tier(facts, **options)
      last = nil
      [false, true].each do |allow_id_literals|
        PolicyFeatureTier::TIERS.each do |tier|
          last = synthesize(facts, max_tier: tier, allow_id_literals:, **options)
          next unless %w[synthesized constant_result].include?(last.fetch("status"))

          used = last["expression"] ? PolicyFeatureTier.highest_tier(last.fetch("expression")) : :domain_state
          return last.merge("max_tier_allowed" => tier.to_s, "highest_tier_used" => used.to_s, "id_literals_allowed" => allow_id_literals)
        end
      end
      last.merge("max_tier_allowed" => PolicyFeatureTier::TIERS.last.to_s, "id_literals_allowed" => true)
    end

    def constant_result(value)
      { "status" => "constant_result", "expression" => value.to_s, "size" => 1, "candidates" => [value.to_s], "atom_classes" => 0 }
    end

    # #23 machine-synthesis report. The plain `synthesize` API stays small; this
    # wrapper makes the grammar, search budget, semantic cost, minimality
    # guarantee, baseline, symbolic version space, and SMT distinguishability
    # explicit instead of leaving them implicit in the search code.
    def synthesize_with_report(facts, max_size: DEFAULT_MAX_EXPRESSION_SIZE, max_classes: DEFAULT_MAX_CLASSES,
                                max_tier: nil, allow_id_literals: true, check_distinguishability: true,
                                check_sygus: true, holdout: nil, allowed_values: nil)
      scoped = max_tier ? restrict_to_tier(facts, max_tier) : facts
      result = synthesize(facts, max_size:, max_classes:, max_tier:, allow_id_literals:)
      rows = scoped.fetch("rows")
      baseline = baseline_report(scoped)
      minimality = minimality_report(result, max_size:, max_classes:)
      sygus = if check_sygus
        SyGuS.solve(scoped)
      else
        { "status" => "not_requested", "reason" => "set check_sygus: true or use SyGuS.solve(facts)" }
      end
      candidate_pool = Array(result["candidates"]).dup
      sygus_candidate = sygus["expression"] if sygus.fetch("status") == "candidate"
      if sygus_candidate && consistent_on_rows?(scoped, sygus_candidate)
        node = PE.parse(sygus_candidate)
        permitted = allow_id_literals || PE.atoms(node).none? { id_literal_comparison?(_1) }
        candidate_pool << sygus_candidate if permitted && PE.node_count(node) <= max_size
      end
      candidate_pool = candidate_pool.compact.uniq { PE.to_quint(PE.parse(_1)) }
      semantic = semantic_selection_report(scoped, candidate_pool, sygus_candidate:)
      symbolic = symbolic_version_space(scoped, result, candidate_pool, max_size:, max_classes:, allow_id_literals:)
      distinguishing = if check_distinguishability || candidate_pool.length < 2
        distinguish_candidates(scoped, candidate_pool, allowed_values:)
      else
        { "status" => "not_requested", "pairs" => [], "any_distinguishable" => nil }
      end
      comparison = baseline_comparison(scoped, result, baseline:, minimality:, semantic:, sygus:,
                                      distinguishing:, holdout:)
      result.merge(
        "grammar" => GRAMMAR,
        "search_strategy" => "bottom_up_enumerative_truth_vectors",
        "budget" => {
          "max_expression_size" => max_size,
          "max_size" => max_size,
          "max_equivalence_classes" => max_classes,
          "max_classes" => max_classes,
          "observed_rows" => rows.length,
          "atom_classes_computed" => result["atom_classes"],
          "registered_classes" => result["registered_classes"],
          "class_scope" => "distinct nonconstant vectors admitted by enumeration, including the target",
          "size_reached" => result["size_reached"] || result["minimal_size"] || result["size"],
          "truncated" => minimality.fetch("search_truncated")
        },
        "semantic_cost" => SEMANTIC_COST,
        "candidate_semantic_cost" => result["expression"] ? semantic_cost(PE.parse(result["expression"])) : nil,
        "semantic_selection" => semantic,
        "recommended_expression" => semantic.dig("selected", "expression"),
        "recommended_selection" => "semantic_cost_ranking",
        "minimality" => minimality,
        "baseline" => baseline,
        "baseline_comparison" => comparison,
        "version_space" => symbolic,
        "distinguishability" => distinguishing,
        "sygus" => {
          "candidate_grammar" => GRAMMAR,
          "distinguishability_status" => distinguishing.fetch("status"),
          "smt_solver" => "z3",
          "status" => sygus.fetch("status"),
          "solver" => sygus["solver"],
          "expression" => sygus["expression"],
          "reason" => sygus["reason"],
          "detail" => sygus["detail"],
          "script_sha256" => sygus["script_sha256"],
          "note" => "Bounded enumeration provides the minimality guarantee; SyGuS/solver calls are independent cross-checks, never proofs of business intent."
        },
        "holdout" => holdout_report(holdout),
        "limitations" => [
          "Minimality is relative to the declared grammar, observed constants, and search budget.",
          "A minimal expression consistent with observations is not proof of the intended business rule.",
          "SMT distinguishability is over the declared allowed domain; strings and sets are abstracted as documented, so a witness is not automatically realizable in the application.",
          "The semantic-cost profile is a declared heuristic used for candidate ranking, not an intended-rule proof."
        ]
      )
    end

    def consistent_on_rows?(facts, expression)
      node = PE.parse(expression)
      facts.fetch("rows").all? do |row|
        PE.evaluate_row(node, row.fetch("values")) == row.fetch("result")
      rescue PE::EvaluationError
        false
      end
    rescue PE::UnsupportedSyntax
      false
    end

    def holdout_report(holdout)
      return { "status" => "not_supplied", "rows" => 0, "accuracies" => {} } unless holdout

      rows = holdout.fetch("rows")
      { "status" => "supplied", "rows" => rows.length, "note" => "Holdout rows are evaluated after synthesis and never used by the search." }
    end

    # #23 Criterion 4: compare the old observational-only, size-minimal choice
    # with the semantic-cost ranking and the independent SMT/SyGuS checks on the
    # same rows and budget. This records comparable data instead of claiming
    # that a lower node count is a semantic minimum.
    def baseline_comparison(facts, result, baseline:, minimality:, semantic:, sygus:, distinguishing:, holdout: nil)
      baseline_source = result["expression"]
      semantic_source = semantic["selected"] && semantic["selected"]["expression"]
      holdout_rows = holdout ? holdout.fetch("rows") : []
      baseline_holdout = holdout_rows.empty? ? nil : accuracy_on_rows(baseline_source, holdout_rows)
      semantic_holdout = holdout_rows.empty? || semantic_source.nil? ? nil : accuracy_on_rows(semantic_source, holdout_rows)
      {
        "schema_version" => 1,
        "kind" => "rails_formal_synthesis_baseline_comparison",
        "baseline" => {
          "name" => "observational_size_minimal",
          "expression" => baseline_source,
          "status" => result.fetch("status"),
          "size" => result["size"],
          "semantic_cost" => baseline_source ? semantic_cost(PE.parse(baseline_source)) : nil,
          "holdout_accuracy" => baseline_holdout,
          "selection_rule" => "first expression at the smallest node count; id literals and execution-trace variables are allowed",
          "search_truncated" => minimality.fetch("search_truncated"),
          "reports_truncation_scope" => false
        },
        "semantic_cost_selection" => {
          "name" => "semantic_cost_ranking",
          "expression" => semantic_source,
          "status" => semantic.fetch("status"),
          "semantic_cost" => semantic.dig("selected", "semantic_cost"),
          "holdout_accuracy" => semantic_holdout,
          "selection_rule" => "minimum declared semantic cost among the bounded consistent candidate pool",
          "differs_from_baseline" => semantic_source != baseline_source,
          "semantic_cost_delta_vs_baseline" => semantic.dig("selected", "semantic_cost") && baseline_source ?
            semantic.dig("selected", "semantic_cost") - semantic_cost(PE.parse(baseline_source)) : nil
        },
        "holdout" => {
          "status" => holdout ? "measured" : "not_supplied",
          "rows" => holdout_rows.length,
          "baseline_accuracy" => baseline_holdout,
          "semantic_accuracy" => semantic_holdout,
          "note" => "Holdout accuracy is independent of the search only when the rows were not supplied to synthesis."
        },
        "semantic_checks" => {
          "baseline" => { "smt" => "not_checked_by_baseline", "sygus" => "not_checked_by_baseline" },
          "new" => { "smt" => distinguishing.fetch("status"), "sygus" => sygus.fetch("status"),
                     "sygus_expression" => sygus["expression"] }
        },
        "constant_and_single_atom_baseline" => baseline,
        "cutoff" => {
          "baseline_status" => result.fetch("status"),
          "baseline_reason" => result["reason"],
          "baseline_reports_search_truncated" => false,
          "baseline_reports_truncation_scope" => false,
          "new_reports_search_truncated" => minimality.fetch("search_truncated"),
          "new_guarantee" => minimality.fetch("guarantee"),
          "note" => "The old API returns no_expression_within_budget but has no explicit guarantee/truncation field; the new report separates a proof within budget from truncation."
        },
        "comparable_fields" => %w[expression size semantic_cost holdout_accuracy smt_status sygus_status search_truncated]
      }
    end

    def accuracy_on_rows(source, rows)
      return nil if source.nil? || rows.empty?

      node = PE.parse(source)
      correct = rows.count do |row|
        PE.evaluate_row(node, row.fetch("values")) == row.fetch("result")
      rescue PE::EvaluationError
        false
      end
      correct.to_f / rows.length
    rescue PE::UnsupportedSyntax
      nil
    end

    # #23 Semantic-cost ranking over the bounded, consistent candidate pool.
    # The SyGuS candidate is included only when it is independently consistent
    # with the observed rows; an unsupported or absent solver never adds one.
    def semantic_selection_report(facts, candidate_pool, sygus_candidate: nil)
      records = candidate_pool.filter_map do |source|
        node = PE.parse(source)
        next unless consistent_on_rows?(facts, source)

        {
          "expression" => source,
          "semantic_cost" => semantic_cost(node),
          "size" => PE.node_count(node),
          "source" => source == sygus_candidate ? "sygus_candidate" : "enumerative_candidate"
        }
      rescue PE::UnsupportedSyntax
        nil
      end
      ordered = records.sort_by { |record| [record.fetch("semantic_cost"), record.fetch("size"), record.fetch("expression")] }
      {
        "status" => ordered.empty? ? "no_consistent_candidate" : "ranked",
        "selected" => ordered.first,
        "ranking" => ordered,
        "candidate_pool" => candidate_pool,
        "includes_sygus_candidate" => !sygus_candidate.nil? && records.any? { _1.fetch("source") == "sygus_candidate" },
        "note" => "Ranking is over the bounded candidate pool; it is not a proof that no cheaper expression exists outside the pool."
      }
    end

    def semantic_cost(node)
      literals = count_literals(node)
      cost = PE.node_count(node) + (literals * SEMANTIC_COST.fetch("literal_weight"))
      PE.atoms(node).each do |atom|
        tier_weight = SEMANTIC_COST["#{PolicyFeatureTier.tier_of_atom(atom)}_weight"]
        cost += tier_weight if tier_weight
        cost += SEMANTIC_COST.fetch("id_literal_weight") if id_literal_comparison?(atom)
      end
      cost
    end

    def id_literal_comparison?(atom)
      case atom
      in PE::Compare("==", PE::Variable(name), PE::Literal(Integer)) then id_column?(name)
      else false
      end
    end

    def count_literals(node)
      case node
      in PE::Literal(_) then 1
      else PE.child_nodes(node).sum { |child| count_literals(child) }
      end
    end

    # The version space is represented symbolically as truth-vector equivalence
    # classes over the observed rows, not as an enumerated list of all
    # expressions. A consistent expression must evaluate to the target vector.
    def symbolic_version_space(facts, result, candidate_pool, max_size:, max_classes:, allow_id_literals:)
      rows = facts.fetch("rows")
      environments = rows.map { |row| row.fetch("values").transform_values { PE.parse_value(_1) } }
      target = rows.each_with_index.sum { |row, index| row.fetch("result") ? 1 << index : 0 }
      all_rows = (1 << rows.length) - 1
      classes = candidate_pool.filter_map do |source|
        node = PE.parse(source)
        vector = truth_vector(node, environments)
        next if vector.nil?

        { "expression" => source, "vector" => vector.to_s(2), "consistent" => vector == target }
      rescue PE::UnsupportedSyntax
        nil
      end.group_by { _1.fetch("vector") }.map do |vector, members|
        {
          "vector" => vector,
          "consistent" => vector == target.to_s(2),
          "candidates" => members.map { _1.fetch("expression") }
        }
      end
      {
        "representation" => "truth_vector_equivalence_classes",
        "row_count" => rows.length,
        "target_vector" => target.to_s(2),
        "all_rows_vector" => all_rows.to_s(2),
        "literal_policy" => allow_id_literals ? "id_literals_allowed" : "id_literals_excluded",
        "atom_classes" => result["atom_classes"],
        "consistent_candidates" => candidate_pool.length,
        "consistent_classes" => classes.select { _1.fetch("consistent") }.length,
        "classes" => classes,
        "bounded_candidate_pool" => true,
        "search_status" => result.fetch("status"),
        "symbolic" => true,
        "note" => "Each atom class is a symbol; candidate formulas are tracked by their truth vector over observed rows. Only the bounded candidate pool is classified."
      }
    end

    def minimality_report(result, max_size:, max_classes:)
      case result.fetch("status")
      when "synthesized"
        {
          "guarantee" => "minimal_within_declared_grammar_and_budget",
          "search_truncated" => result.fetch("search_truncated", false),
          "reason" => result["reason"],
          "scope" => "grammar_and_budget",
          "minimal_size" => result["minimal_size"] || result["size"],
          "max_size" => max_size
        }
      when "contradictory_observations"
        { "guarantee" => "inconsistent_observations", "search_truncated" => false, "scope" => "no_expression_search" }
      when "constant_result"
        { "guarantee" => "constant_no_search", "search_truncated" => false, "scope" => "no_expression_search" }
      else
        {
          "guarantee" => "none_within_budget",
          "search_truncated" => true,
          "scope" => "grammar_and_budget",
          "reason" => result["reason"],
          "max_size" => max_size,
          "max_classes" => max_classes
        }
      end
    end

    # Baseline comparison: a constant or a single observed atom is the naive
    # alternative. It prevents "low error" from being mistaken for synthesis.
    def baseline_report(facts)
      rows = facts.fetch("rows")
      results = rows.map { _1.fetch("result") }
      majority = results.count(true) >= results.count(false) ? true : false
      environments = rows.map { |row| row.fetch("values").transform_values { PE.parse_value(_1) } }
      single_atom = facts.fetch("variables").flat_map { |variable| atom_candidates(variable, environments) }.filter_map do |atom|
        vector = truth_vector(atom, environments)
        next unless vector

        accuracy = rows.each_index.count { |index| (vector[index] == 1) == rows[index].fetch("result") }.to_f / rows.length
        { "expression" => PE.to_quint(atom), "accuracy" => accuracy }
      end.max_by { _1.fetch("accuracy") }
      {
        "constant_true_accuracy" => results.count(true).to_f / rows.length,
        "constant_false_accuracy" => results.count(false).to_f / rows.length,
        "majority_constant" => majority,
        "majority_accuracy" => results.count(majority).to_f / rows.length,
        "best_single_atom" => single_atom,
        "note" => "constant/single-atom baselines are computed on the same observed rows; they are not independent validation."
      }
    end

    def distinguish_candidates(facts, candidates, allowed_values: nil)
      if candidates.length < 2
        return { "status" => candidates.empty? ? "no_candidates" : "single_candidate",
                 "pairs" => [], "any_distinguishable" => nil }
      end

      pairs = candidates.combination(2).map do |left, right|
        verdict = begin
          PolicyExpressionDistinguisher.distinguish(facts, left, right, integer_domain: :full, allowed_values:)
        rescue Errno::ENOENT
          { "status" => "solver_unavailable", "reason" => "z3 is not installed" }
        rescue StandardError => error
          { "status" => "solver_error", "reason" => "#{error.class}: #{error.message}" }
        end
        verification = if verdict.fetch("status") == "distinguishable"
          PolicyExpressionDistinguisher.verify_witness(left, right, verdict["witness"])
        end
        status = if verdict.fetch("status") == "distinguishable" && verification.fetch("status") != "verified"
          verification.fetch("status") == "failed" ? "witness_verification_failed" : "distinguishable_unverified"
        else
          verdict.fetch("status")
        end
        { "left" => left, "right" => right, "status" => status, "solver_status" => verdict.fetch("status"),
          "witness" => verdict["witness"], "witness_verification" => verification,
          "script_sha256" => verdict["script_sha256"], "reason" => verdict["reason"] }
      end
      statuses = pairs.map { _1.fetch("status") }
      overall = if statuses.include?("distinguishable")
        "distinguishable"
      elsif statuses.all? { %w[equivalent_over_allowed_domain equivalent_over_observed_domain].include?(_1) }
        statuses.include?("equivalent_over_observed_domain") ? "equivalent_over_observed_domain" : "equivalent_over_allowed_domain"
      elsif statuses.all? { _1 == "solver_unavailable" }
        "solver_unavailable"
      elsif statuses.include?("distinguishable_unverified") || statuses.include?("witness_verification_failed")
        "distinguishable_unverified"
      elsif statuses.include?("timeout")
        "timeout"
      elsif statuses.include?("unsupported")
        "unsupported"
      elsif statuses.include?("unknown")
        "unknown"
      else
        "unknown"
      end
      decided = %w[distinguishable equivalent_over_allowed_domain equivalent_over_observed_domain].include?(overall)
      { "status" => overall, "pairs" => pairs, "any_distinguishable" => decided ? overall == "distinguishable" : nil,
        "scope" => overall == "equivalent_over_observed_domain" ? "observed_domain" : "declared_allowed_domain",
        "allowed_values" => allowed_values, "solver" => "z3",
        "note" => "SAT witnesses are re-evaluated by the Quint evaluator on both candidates before they count." }
    end

    def atom_candidates(variable, environments, allow_id_literals = true)
      name = variable.fetch("name")
      return id_free_atom_candidates(variable, environments) if !allow_id_literals && id_column?(name)

      values = environments.map { _1.fetch(name) }.uniq
      node = PE::Variable.new(name)
      case variable.fetch("type")
      when "bool" then [node]
      when "int"
        values.first(MAX_CONSTANTS_PER_VARIABLE).map { PE::Compare.new("==", node, PE::Literal.new(_1)) } +
          (values.any? { _1.positive? } ? [PE::Compare.new(">", node, PE::Literal.new(0))] : [])
      when "str" then values.first(MAX_CONSTANTS_PER_VARIABLE).map { PE::Compare.new("==", node, PE::Literal.new(_1)) }
      when "Set[int]", "Set[str]", "Set[bool]"
        elements = values.flat_map(&:to_a).uniq.first(MAX_CONSTANTS_PER_VARIABLE)
        elements.map { PE::Contains.new(node, PE::Literal.new(_1)) } + [PE::Compare.new(">", PE::Size.new(node), PE::Literal.new(0))]
      else raise ArgumentError, "unsupported variable type #{variable.fetch('type')}"
      end
    end

    # 識別子の列は観測時に匿名の連番へ置き換わっているため、定数との比較（record_id == 8）は観測した入力に固有の偶然で、規則ではない。
    def id_column?(name) = name.end_with?("_id")

    # 識別子の列で使える原子命題は、集合の空・非空だけ。他の識別子との等値は、整数どうしの比較として別に加わる。
    def id_free_atom_candidates(variable, _environments)
      return [] unless variable.fetch("type").start_with?("Set[")

      [PE::Compare.new(">", PE::Size.new(PE::Variable.new(variable.fetch("name"))), PE::Literal.new(0))]
    end

    def build_atom_classes(facts, environments, allow_id_literals = true, max_tier = nil)
      variables = facts.fetch("variables")
      atoms = variables.flat_map { atom_candidates(_1, environments, allow_id_literals) }
      integer_names = variables.select { _1.fetch("type") == "int" }.map { _1.fetch("name") }.sort
      atoms += integer_names.combination(2).map { |left, right| PE::Compare.new("==", PE::Variable.new(left), PE::Variable.new(right)) }
      atoms = atoms.select { PolicyFeatureTier.rank(PolicyFeatureTier.tier_of_atom(_1)) <= PolicyFeatureTier.rank(max_tier) } if max_tier

      classes = {}
      atoms.sort_by { [PE.node_count(_1), preference_rank(_1), PE.to_quint(_1)] }.each do |atom|
        vector = truth_vector(atom, environments)
        next if vector.nil?

        (classes[vector] ||= []) << atom
      end
      classes.map { |vector, members| Equivalence.new(vector, members.first, PE.node_count(members.first), members.drop(1)) }
    end

    # 同じ観測を満たす原子命題のうち、どれを代表にするかの優先順。
    # 数値の識別子は観測時に匿名の連番へ正規化されているため、定数との等価比較（record_user_id == 1）は意味を持たない。
    # 変数どうしの比較（record_user_id == tenant_user_user_id）を優先する。
    def preference_rank(atom)
      case atom
      in PE::Compare("==", PE::Variable, PE::Literal(Integer)) then 3
      in PE::Compare("==", PE::Variable, PE::Variable) then 1
      else 0
      end
    end

    def truth_vector(node, environments)
      environments.each_with_index.sum { |environment, index| PE.evaluate(node, environment) ? 1 << index : 0 }
    rescue PE::EvaluationError
      nil
    end

    def search(atom_classes, target, all_rows, row_count, max_size, max_classes)
      by_size = Hash.new { |hash, key| hash[key] = [] }
      seen = {}
      found = []
      # Stop the whole search before admitting an extra class. If we already
      # reached the target, all smaller layers are complete, so the minimum
      # size is known even though same-size alternatives may be missing.
      register = proc do |vector, expression, size|
        next if vector.zero? || vector == all_rows
        unless seen.key?(vector)
          if seen.length >= max_classes
            if found.any?
              return found_result(found, atom_classes, size, seen, max_size).merge(
                "search_truncated" => true, "reason" => "class limit reached after finding the target"
              )
            end
            return { "status" => "no_expression_within_budget", "reason" => "equivalence class limit reached",
                     "size_reached" => size, "registered_classes" => seen.length, "atom_classes" => atom_classes.length }
          end
          seen[vector] = expression
          by_size[size] << [vector, expression] unless vector == target
        end
        if vector == target
          found << expression if found.none? { PE.to_quint(_1) == PE.to_quint(expression) }
        end
      end
      atoms_by_size = atom_classes.group_by(&:size)
      (1..max_size).each do |size|
        # 原子命題は自分のサイズの段で登録する。大きい原子命題が、より小さい合成式より先に「最小」と判定されるのを防ぐ。
        atoms_by_size.fetch(size, []).each { register.call(_1.vector, _1.representative, _1.size) }
        # not は 1 ノード追加。and / or は左右のサイズの和 + 1。左右は size 昇順で組み、交換則による重複を避ける。
        by_size[size - 1].dup.each { |vector, expression| register.call(all_rows ^ vector, PE::Not.new(expression), size) }
        (1..((size - 1) / 2)).each do |left_size|
          right_size = size - 1 - left_size
          by_size[left_size].dup.each do |left_vector, left|
            by_size[right_size].dup.each do |right_vector, right|
              next if left_size == right_size && left_vector > right_vector

              register.call(left_vector & right_vector, PE::And.new(left, right), size)
              register.call(left_vector | right_vector, PE::Or.new(left, right), size)
            end
          end
        end
        return found_result(found, atom_classes, size, seen, max_size) if found.any?
      end
      { "status" => "no_expression_within_budget", "reason" => "no expression up to size #{max_size}", "size_reached" => max_size, "registered_classes" => seen.length, "atom_classes" => atom_classes.length }
    end

    def found_result(found, atom_classes, size, seen, max_size)
      ordered = found.sort_by { PE.to_quint(_1) }
      candidates = (ordered + ordered.flat_map { atom_substitutions(_1, atom_classes) })
                   .select { PE.node_count(_1) <= max_size }.uniq { PE.to_quint(_1) }.first(MAX_CANDIDATES)
      { "status" => "synthesized", "expression" => PE.to_quint(ordered.first), "size" => PE.node_count(ordered.first),
        "candidates" => candidates.map { PE.to_quint(_1) }, "minimal_size" => size, "registered_classes" => seen.length, "atom_classes" => atom_classes.length }
    end

    # 同じ観測を満たす別の原子命題に 1 か所だけ置き換えた式。観測では区別できない = 仕様として曖昧な候補。
    def atom_substitutions(expression, atom_classes)
      alternatives = atom_classes.each_with_object({}) do |equivalence, table|
        ([equivalence.representative] + equivalence.alternatives).each { table[PE.to_quint(_1)] = [equivalence.representative] + equivalence.alternatives }
      end
      PE.atoms(expression).flat_map do |atom|
        (alternatives.fetch(PE.to_quint(atom), []) - [atom]).map { replace_atom(expression, atom, _1) }
      end
    end

    def replace_atom(node, atom, replacement)
      return replacement if node == atom

      case node
      in PE::Not(operand) then PE::Not.new(replace_atom(operand, atom, replacement))
      in PE::And(left, right) then PE::And.new(replace_atom(left, atom, replacement), replace_atom(right, atom, replacement))
      in PE::Or(left, right) then PE::Or.new(replace_atom(left, atom, replacement), replace_atom(right, atom, replacement))
      else node
      end
    end
  end
end
