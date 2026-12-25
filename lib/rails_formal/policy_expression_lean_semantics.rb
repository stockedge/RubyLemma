# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "tmpdir"
require_relative "policy_expression"
require_relative "policy_expression_lean"
require_relative "policy_expression_domain"
require_relative "policy_expression_typing"

module RailsFormal
  # `Rails/PolicyExpression.lean` の評価器（Lean 側の独立実装）を使う 2 つの検査。
  #
  # 1. differential: 事実表の全行を Lean の評価器で評価し、Ruby の評価器・実アプリで記録した結果と照合する。
  # 2. prove: 2 式が「評価器の意味論の上で」等価であることを Lean に証明させる。
  #    PolicyExpressionLean（原子を独立な真偽値とみなす）と違い、x == 0 と x == 1 が同時に成り立たない等、
  #    原子命題の中身を使う。ただし変数の型だけを仮定し、観測した値の範囲や SQL 読取どうしの関係は使わない。
  #
  # Lean の `eval` は Ruby / Quint の評価器を写した手書きの定義であり、Quint から導いたものではない。
  module PolicyExpressionLeanSemantics
    PE = PolicyExpression
    REPOSITORY_ROOT = File.expand_path("../..", __dir__)
    LEAN_TIMEOUT_SECONDS = Integer(ENV.fetch("LEAN_TIMEOUT_SECONDS", "180"))
    KERNEL_DECIDE_MAX_ATOMS = PolicyExpressionLean::KERNEL_DECIDE_MAX_ATOMS
    COMPARE_OPERATOR_NAMES = { "==" => "eq", "!=" => "ne", ">" => "gt", ">=" => "ge", "<" => "lt", "<=" => "le" }.freeze

    class UnsupportedForLean < StandardError; end

    module_function

    # ---- Ruby の木 → Lean の項 -------------------------------------------------------------

    def lean_string(text)
      escaped = text.each_char.map do |character|
        case character
        when '"' then '\\"'
        when "\\" then "\\\\"
        when "\n" then "\\n"
        when "\t" then "\\t"
        when "\r" then "\\r"
        else character.ord < 0x20 ? format("\\x%02x", character.ord) : character
        end
      end
      "\"#{escaped.join}\""
    end

    def lean_int(number) = number.negative? ? "(#{number})" : number.to_s

    # 集合は Lean では List。size は長さなので重複を持たせない。空集合は型が決まらないため、事実表の型を渡す。
    def lean_value(value, type = nil)
      case value
      when true, false then "(.bool #{value})"
      when Integer then "(.int #{lean_int(value)})"
      when String then "(.str #{lean_string(value)})"
      when Set then lean_set(value.to_a, type)
      else raise UnsupportedForLean, "value #{value.inspect}"
      end
    end

    def lean_set(elements, type)
      kind = type || set_kind_of(elements)
      case kind
      when "Set[int]"
        raise UnsupportedForLean, "non-integer in an integer set" unless elements.all?(Integer)

        "(.intSet [#{elements.uniq.map { lean_int(_1) }.join(', ')}])"
      when "Set[str]"
        raise UnsupportedForLean, "non-string in a string set" unless elements.all?(String)

        "(.strSet [#{elements.uniq.map { lean_string(_1) }.join(', ')}])"
      when "Set[bool]"
        raise UnsupportedForLean, "non-boolean in a boolean set" unless elements.all? { [true, false].include?(_1) }

        "(.boolSet [#{elements.uniq.join(', ')}])"
      else raise UnsupportedForLean, "set of type #{kind}"
      end
    end

    def set_kind_of(elements)
      return "Set[bool]" if !elements.empty? && elements.all? { [true, false].include?(_1) }

      elements.first.is_a?(String) ? "Set[str]" : "Set[int]"
    end

    SET_KIND_BY_EXPR_TYPE = { int_set: "Set[int]", str_set: "Set[str]", bool_set: "Set[bool]" }.freeze

    def set_kind_for(node, variable_types)
      SET_KIND_BY_EXPR_TYPE[type_of(node, variable_types)]
    end

    # Type-directed translation. `expected_set` supplies the element type for an
    # empty `Set()` when the surrounding comparison/membership determines it.
    def lean_expr(node, variable_types = nil, expected_set = nil)
      case node
      in PE::Variable(name) then "(.var #{lean_string(name)})"
      in PE::Literal(value) then "(.lit #{lean_value(value)})"
      in PE::SetLiteral(elements) then literal_set(elements, expected_set || (variable_types && set_kind_for(node, variable_types)))
      in PE::Not(operand) then "(.not #{lean_expr(operand, variable_types)})"
      in PE::And(left, right) then "(.and #{lean_expr(left, variable_types)} #{lean_expr(right, variable_types)})"
      in PE::Or(left, right) then "(.or #{lean_expr(left, variable_types)} #{lean_expr(right, variable_types)})"
      in PE::Compare(operator, left, right)
        set_kind = if %w[== !=].include?(operator) && variable_types
          set_kind_for(left, variable_types) || set_kind_for(right, variable_types)
        end
        "(.cmp .#{COMPARE_OPERATOR_NAMES.fetch(operator)} " \
          "#{lean_expr(left, variable_types, set_kind)} #{lean_expr(right, variable_types, set_kind)})"
      in PE::Contains(collection, element)
        if PolicyExpressionTyping.empty_set_literal?(collection)
          element_type = type_of(element, variable_types || {})
          set_kind = SET_KIND_BY_EXPR_TYPE[PolicyExpressionTyping::SET_TYPE_BY_ELEMENT[element_type]]
        end
        "(.contains #{lean_expr(collection, variable_types, set_kind)} #{lean_expr(element, variable_types)})"
      in PE::Size(collection) then "(.size #{lean_expr(collection, variable_types)})"
      end
    end

    def literal_set(elements, expected_set = nil)
      literals = elements.map { _1.is_a?(PE::Literal) ? _1.value : (raise UnsupportedForLean, "set literal with a non-literal element") }
      kind = expected_set || (literals.empty? ? nil : set_kind_of(literals))
      raise UnsupportedForLean, "empty set literal has no element type" if kind.nil?

      "(.lit #{lean_set(literals, kind)})"
    end

    # ---- 1. 全行の差分照合 ------------------------------------------------------------------

    def environment_source(facts, row)
      types = facts.fetch("variables").to_h { [_1.fetch("name"), _1.fetch("type")] }
      bindings = types.map do |name, type|
        "(#{lean_string(name)}, #{lean_value(PE.parse_value(row.fetch('values').fetch(name)), type)})"
      end
      "Env.ofList [#{bindings.join(', ')}]"
    end

    def differential_source(facts, expressions)
      environments = facts.fetch("rows").map { environment_source(facts, _1) }
      variable_types = facts.fetch("variables").to_h { |variable| [variable.fetch("name"), fact_type_to_expr_type(variable.fetch("type"))] }
      terms = expressions.each_with_index.map { |source, index| "(#{index}, #{lean_expr(PE.parse(source), variable_types)})" }
      <<~LEAN
        import Rails.PolicyExpression
        open Rails.PolicyExpression

        def rowEnvironments : List Env := [
          #{environments.join(",\n  ")}]

        def expressionsUnderTest : List (Nat × Expr) := [#{terms.join(', ')}]

        def verdictChar : Option Bool → Char
          | some true => 'T'
          | some false => 'F'
          | none => 'E'

        #eval show IO Unit from do
          for (index, expression) in expressionsUnderTest do
            IO.println s!"{index} {String.mk (rowEnvironments.map fun environment => verdictChar (evalBool environment expression))}"
      LEAN
    end

    def ruby_verdicts(facts, source)
      node = PE.parse(source)
      set_types = facts.fetch("variables", []).to_h do |variable|
        type = fact_type_to_expr_type(variable.fetch("type"))
        [variable.fetch("name"), PolicyExpressionTyping::SET_ELEMENT_TYPE[type]]
      end.compact
      facts.fetch("rows").map do |row|
        case PE.evaluate_row(node, row.fetch("values"), set_types)
        when true then "T"
        when false then "F"
        else "E"
        end
      rescue PE::EvaluationError
        "E"
      end.join
    end

    # @return [Hash] status: agree | disagree | lean_error
    def differential(facts, expressions, lean_environment: {}, lean_source: nil)
      row_count = facts.fetch("rows").size
      if row_count.zero? || expressions.empty?
        return { "status" => "incomplete", "reason" => "nonempty rows and expressions required" }
      end
      source = lean_source || differential_source(facts, expressions)
      output, status = run_lean_source(source, lean_environment)
      records = output.lines.map(&:split).select { |parts| parts.first&.match?(/\A\d+\z/) }
      valid = records.size == expressions.size && records.each_with_index.all? do |parts, index|
        parts.size == 2 && parts.first == index.to_s &&
          parts.last.length == row_count && parts.last.match?(/\A[TFE]+\z/)
      end
      unless status.success? && valid
        return { "status" => "lean_error", "lean_output" => output.lines.first(12).join }
      end

      reports = expressions.each_with_index.map { |expression, index| compare_one(facts, expression, records[index].last) }
      { "status" => reports.all? { _1.fetch("lean_agrees_with_ruby") } ? "agree" : "disagree", "row_count" => facts.fetch("rows").length, "expressions" => reports }
    end

    def compare_one(facts, expression, lean_verdicts)
      ruby = ruby_verdicts(facts, expression)
      recorded = facts.fetch("rows").map do |row|
        case row.fetch("result")
        when true then "T"
        when false then "F"
        else "?"
        end
      end.join
      mismatched = ruby.chars.each_index.select { ruby[_1] != lean_verdicts[_1] }
      {
        "expression" => expression,
        "normal_bool_agreement" => mismatched.empty? && !ruby.include?("E"),
        "matching_error_rows" => ruby.chars.each_index.select { |i| ruby[i] == "E" && lean_verdicts[i] == "E" },
        "lean_agrees_with_ruby" => mismatched.empty?,
        "rows_where_lean_and_ruby_differ" => mismatched.map { { "row" => _1, "ruby" => ruby[_1], "lean" => lean_verdicts[_1] } },
        "lean_matches_recorded_results" => lean_verdicts == recorded,
        "rows_matching_recorded_results" => lean_verdicts.chars.each_index.count { lean_verdicts[_1] == recorded[_1] }
      }
    end

    # ---- 2. 意味論の上での等価性 -------------------------------------------------------------

    # 命題論理で等価と示せる式は、原子が真偽値に評価できる全環境で等価（evalBool_equiv_of_propEval_equiv）。
    def propositional_theorem_source(left, right, variable_types)
      invariant, proofs = set_invariants(left, right, variable_types)
      atoms = (PE.atoms(left) + PE.atoms(right)).uniq { PE.to_quint(_1) }
      names = atoms.each_index.map { "a#{_1}" }
      generalizations = atoms.each_with_index.map { |atom, index| "  generalize valuation #{lean_expr(atom, variable_types)} = a#{index}" }
      closing = atoms.length > KERNEL_DECIDE_MAX_ATOMS ? "bv_decide" : "decide"
      reverts = names.empty? ? "" : "  revert #{names.join(' ')}\n"
      header = atoms.length > KERNEL_DECIDE_MAX_ATOMS ? "import Std.Tactic.BVDecide\n" : ""
      <<~LEAN
        #{header}import Rails.PolicyExpressionTyping
        open Rails.PolicyExpression
        #{type_environment(left, right, variable_types)}

        theorem policy_expressions_equivalent (env : Env)
            (hl : AtomsOk env #{lean_expr(left, variable_types)}) (hr : AtomsOk env #{lean_expr(right, variable_types)}) :
            #{invariant}WellTyped policyTypes #{lean_expr(left, variable_types)} ∧
            WellTyped policyTypes #{lean_expr(right, variable_types)} ∧
            (evalBool env #{lean_expr(left, variable_types)}).isSome = true ∧
            (evalBool env #{lean_expr(right, variable_types)}).isSome = true ∧
            evalBool env #{lean_expr(left, variable_types)} = evalBool env #{lean_expr(right, variable_types)} := by
          refine ⟨#{proofs}rfl, rfl, ?_, ?_, ?_⟩
          · rw [evalBool_eq_propEval env _ hl]; rfl
          · rw [evalBool_eq_propEval env _ hr]; rfl
          exact evalBool_equiv_of_propEval_equiv _ _ (by
            intro valuation
            simp only [propEval]
            -- 左右が同じ式だと simp only が閉じてしまうため、残ったゴールにだけ適用する。
            all_goals
        #{generalizations.join("\n").gsub(/^/, '    ')}
        #{reverts.gsub(/^/, '    ')}      #{closing}) env hl hr

        #print axioms policy_expressions_equivalent
      LEAN
    end

    LEAN_TYPE_BY_FACT_TYPE = { "bool" => ["Bool", "bool"], "boolean" => ["Bool", "bool"],
                               "int" => ["Int", "int"], "integer" => ["Int", "int"],
                               "str" => ["String", "str"], "string" => ["String", "str"],
                               "Set[int]" => ["List Int", "intSet"], "int_set" => ["List Int", "intSet"],
                               "Set[str]" => ["List String", "strSet"], "string_set" => ["List String", "strSet"],
                               "Set[bool]" => ["List Bool", "boolSet"], "bool_set" => ["List Bool", "boolSet"] }.freeze

    def type_environment(left, right, variable_types)
      names = (PE.variables(left) | PE.variables(right)).sort
      body = names.reverse_each.reduce("none") do |rest, name|
        kind = LEAN_TYPE_BY_FACT_TYPE.fetch(variable_types.fetch(name)).last
        "if name = #{lean_string(name)} then some .#{kind} else #{rest}"
      end
      "def policyTypes : VarTypes := fun name => #{body}"
    end

    # Lists may contain duplicates. Prove that removing them from both
    # operands preserves extensional equality for each referenced set.
    def set_invariants(left, right, variable_types)
      clauses = (PE.variables(left) | PE.variables(right)).sort.filter_map do |name|
        type, ctor = LEAN_TYPE_BY_FACT_TYPE.fetch(variable_types.fetch(name))
        next unless type.start_with?("List ")

        "(∀ xs ys : #{type}, env #{lean_string(name)} = some (.#{ctor} xs) → " \
          "listExtEq xs.eraseDups ys.eraseDups = listExtEq xs ys) ∧ "
      end
      [clauses.join, "(fun xs ys _ => listExtEq_eraseDups xs ys), " * clauses.size]
    end

    # Ruby mirror of Rails.PolicyExpression.typeOf.
    def type_of(node, variable_types)
      PolicyExpressionTyping.type_of(node, variable_types)
    end

    def fact_type_to_expr_type(fact_type)
      PolicyExpressionTyping.expr_type(fact_type)
    end

    # 変数の型だけを仮定し（constraints があればそれも前提にして）、評価器を展開して Bool / Int / List の命題として閉じる。
    def semantic_theorem_source(left, right, variable_types, constraints = [])
      invariant, proofs = set_invariants(left, right, variable_types)
      names = (PE.variables(left) + PE.variables(right) + constraints.flat_map(&:variables)).uniq.sort
      index = names.each_with_index.to_h
      binders = names.map do |name|
        lean_type, constructor = LEAN_TYPE_BY_FACT_TYPE.fetch(variable_types.fetch(name) { raise UnsupportedForLean, "unknown variable #{name}" })
        "(v#{index.fetch(name)} : #{lean_type}) (h#{index.fetch(name)} : env #{lean_string(name)} = some (.#{constructor} v#{index.fetch(name)}))"
      end
      domain_binders = constraints.each_with_index.map { |constraint, position| "(d#{position} : #{lean_constraint(constraint, index, variable_types)})" }
      hypotheses = names.map { "h#{index.fetch(_1)}" }
      <<~LEAN
        import Rails.PolicyExpressionTyping
        open Rails.PolicyExpression
        #{type_environment(left, right, variable_types)}

        theorem policy_expressions_equivalent (env : Env)#{(binders + domain_binders).map { "\n    #{_1}" }.join} :
            #{invariant}WellTyped policyTypes #{lean_expr(left, variable_types)} ∧
            WellTyped policyTypes #{lean_expr(right, variable_types)} ∧
            (evalBool env #{lean_expr(left, variable_types)}).isSome = true ∧
            (evalBool env #{lean_expr(right, variable_types)}).isSome = true ∧
            evalBool env #{lean_expr(left, variable_types)} = evalBool env #{lean_expr(right, variable_types)} := by
          refine ⟨#{proofs}rfl, rfl, ?_⟩
          constructor
          · policy_unfold
            all_goals try simp [#{hypotheses.join(', ')}]
            all_goals policy_close
          constructor
          · policy_unfold
            all_goals try simp [#{hypotheses.join(', ')}]
            all_goals policy_close
          · policy_unfold
            all_goals try simp [#{hypotheses.join(', ')}]
            all_goals policy_close

        #print axioms policy_expressions_equivalent
      LEAN
    end

    def lean_default_value(value)
      case value
      when true, false then value.to_s
      when Integer then lean_int(value)
      when String then lean_string(value)
      else "[]"
      end
    end

    def lean_constraint(constraint, index, variable_types)
      detail = constraint.detail
      variable = ->(name) { "v#{index.fetch(name)}" }
      case constraint.kind
      when :observed_values
        name = constraint.variables.first
        detail.fetch(:values).map { "#{variable.call(name)} = #{lean_int(_1)}" }.join(" ∨ ").then { "(#{_1})" }
      when :nullable_default
        "#{variable.call(detail.fetch(:nil_variable))} = true → #{variable.call(detail.fetch(:value_variable))} = #{lean_default_value(detail.fetch(:default))}"
      when :sql_group_empty
        clauses = detail.fetch(:clauses).map { |name, expected| "#{variable.call(name)} = #{lean_default_value(expected)}" }
        "#{variable.call(detail.fetch(:row_count_variable))} = 0 → (#{clauses.join(' ∧ ')})"
      end
    end

    PROVED_STATUS_BY_METHOD = { "propositional" => "proved_propositionally", "semantic" => "proved_in_semantics",
                                "semantic_under_domain" => "proved_under_domain_constraints" }.freeze

    def expression_digest(source)
      Digest::SHA256.hexdigest(PE.to_quint(PE.parse(source)))
    end

    # A proof is bound to the exact pair of ASTs it was generated for. A caller
    # cannot reuse a proof for `x > 0` / `0 < x` as evidence for a different
    # mutant such as `x >= 0`.
    def verify_proof_binding(report, left_source:, right_source:, variable_types: nil, facts: nil)
      return false unless report.is_a?(Hash)
      method = report["method"]
      return false unless PROVED_STATUS_BY_METHOD.key?(method) &&
                          report["status"] == PROVED_STATUS_BY_METHOD[method] &&
                          report["guarantee"] == "normal_bool_equivalence" &&
                          report["error_preservation"] == "not_claimed" &&
                          report["left_sha256"] == expression_digest(left_source) &&
                          report["right_sha256"] == expression_digest(right_source) &&
                          PolicyExpressionLean.standard_axioms?(report["axioms"])

      types = variable_types || report["variable_types"]
      return false unless types.is_a?(Hash) && types == report["variable_types"]

      left = PE.parse(left_source)
      right = PE.parse(right_source)
      return false unless [left, right].all? { |node| type_of(node, types) == :bool }

      constraints = []
      if method == "semantic_under_domain"
        return false unless facts

        constraints = PolicyExpressionDomain.constraints_for(facts, PE.variables(left) | PE.variables(right))
        return false if constraints.empty?
      end
      return false unless report["assumptions"] == constraints.map { PolicyExpressionDomain.describe(_1) }

      # Compile only a fresh translation of the caller's expressions. The
      # archived source and axiom list are claims, never executable input.
      source = if method == "propositional"
        propositional_theorem_source(left, right, types)
      else
        semantic_theorem_source(left, right, types, constraints)
      end
      return false unless source == report["lean_source"]

      output, status = run_lean_source(source, {})
      status.success? && !output.match?(/error/i) && PolicyExpressionLean.axiom_closure(output) == report["axioms"]
    rescue UnsupportedForLean, PE::UnsupportedSyntax, KeyError, ArgumentError, TypeError, SystemCallError
      false
    end

    # @return [Hash] status: proved_propositionally | proved_in_semantics | proved_under_domain_constraints | not_proved | unsupported
    #   method は証明に使った経路。not_proved は「Lean が閉じられなかった」だけで、非等価の証明ではない。
    #   facts を渡すと、型だけでは閉じない場合に観測由来のドメイン制約を前提にした証明も試す（proved_under_domain_constraints）。
    #   この証明は「制約が成り立つ状態のみ」で等価という条件付きの結果で、assumptions に前提とその根拠を返す。
    def prove(left_source, right_source, variable_types, facts: nil, lean_environment: {})
      left = PE.parse(left_source)
      right = PE.parse(right_source)
      left_type = type_of(left, variable_types)
      right_type = type_of(right, variable_types)
      unless left_type == :bool && right_type == :bool
        return { "status" => "unsupported",
                 "reason" => "expression is not a well-typed Bool (left=#{left_type.inspect}, right=#{right_type.inspect}); " \
                             "normal Bool equivalence and error preservation are different guarantees" }
      end
      attempts = [
        ["propositional", propositional_theorem_source(left, right, variable_types), []],
        ["semantic", semantic_theorem_source(left, right, variable_types), []]
      ]
      if facts
        constraints = PolicyExpressionDomain.constraints_for(facts, (PE.variables(left) + PE.variables(right)).uniq)
        attempts << ["semantic_under_domain", semantic_theorem_source(left, right, variable_types, constraints), constraints] unless constraints.empty?
      end
      logs = []
      attempts.each do |method, source, assumed|
        output, status = run_lean_source(source, lean_environment)
        if status.success? && !output.match?(/error/i)
          axioms = PolicyExpressionLean.axiom_closure(output)
          unless PolicyExpressionLean.standard_axioms?(axioms)
            logs << { "method" => method, "lean_output" => "unsafe or missing axiom closure: #{axioms.inspect}" }
            next
          end
          return { "status" => PROVED_STATUS_BY_METHOD.fetch(method), "method" => method,
                   "axioms" => axioms, "lean_source" => source,
                   "guarantee" => "normal_bool_equivalence",
                   "variable_types" => variable_types.dup,
                   "error_preservation" => "not_claimed",
                   "left_sha256" => expression_digest(left_source),
                   "right_sha256" => expression_digest(right_source),
                   "assumptions" => assumed.map { PolicyExpressionDomain.describe(_1) } }
        end
        logs << { "method" => method, "lean_output" => output.lines.first(8).join }
      end
      { "status" => "not_proved", "attempts" => logs }
    rescue UnsupportedForLean, PE::UnsupportedSyntax => error
      { "status" => "unsupported", "reason" => error.message }
    end

    # 証明が閉じない式で tactic が戻らなくなることがあるため、時間で打ち切る。打ち切りは失敗として扱う（証明されたことにはならない）。
    def run_lean_source(source, lean_environment)
      Dir.mktmpdir("policy-lean-semantics") do |directory|
        path = File.join(directory, "Check.lean")
        File.write(path, source)
        Open3.popen2e(lean_environment, "lake", "env", "lean", path, chdir: REPOSITORY_ROOT) do |stdin, output_and_error, waiter|
          stdin.close
          reader = Thread.new { output_and_error.read }
          if waiter.join(LEAN_TIMEOUT_SECONDS)
            [reader.value, waiter.value]
          else
            Process.kill("KILL", waiter.pid)
            waiter.join
            ["error: timeout after #{LEAN_TIMEOUT_SECONDS}s\n#{reader.value}", waiter.value]
          end
        end
      end
    end
  end
end
