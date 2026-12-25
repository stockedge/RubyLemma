# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "set"
require_relative "policy_expression"

module RailsFormal
  # 2 つの式（候補仕様）が食い違う入力を SMT ソルバー（z3）に探させる。
  # 両方が観測した全行と一致しているなら、見つかった入力は「観測プールに無い場合分け」であり、実アプリで実行すれば
  # どちらかの候補を反証できる。固定プールに頼る CEGIS の偏りを、機械的に露出させるための道具。
  #
  # 入力の領域: 真偽値は自由、整数と文字列は観測した値のみ、集合は「空か」と「式に現れた要素を含むか」だけに抽象化する。
  # 見つかった入力が実アプリで作れる状態かどうか（変数間の制約）は分からない。実アプリで再現して初めて反例になる。
  module PolicyExpressionDistinguisher
    class UnsupportedForSmt < StandardError; end

    PE = PolicyExpression
    SMT_TIMEOUT_SECONDS = 30
    Z3_EXECUTABLE = ENV.fetch("Z3_BIN", "z3")
    UNSEEN_STRING_MARKER = "<value not seen in observations>"
    ObservedDomain = Struct.new(:facts_types, :values_by_variable, :integer_domain)

    module_function

    # @return [Hash] status: equivalent_over_allowed_domain | distinguishable |
    #   unsupported | solver_unavailable | timeout | unknown | solver_error
    # integer_domain:
    #   :observed                 観測した整数値だけ。
    #   :observed_with_boundaries 観測した値に、その最小値の 1 つ下・最大値の 1 つ上・0 を足す。
    #   :full                     整数を制約なしに扱う（row_count >= 0 のみ）。境界を超えた負値も探す。
    # allowed_values: 観測に加えて許容する値（{name => [values]}）。観測値を削らない。
    def distinguish(facts, left_source, right_source, integer_domain: :observed, allowed_values: nil)
      allowed = %i[observed observed_with_boundaries full]
      raise ArgumentError, "unknown integer_domain #{integer_domain.inspect}" unless allowed.include?(integer_domain)

      left = PE.parse(left_source)
      right = PE.parse(right_source)
      domain = observed_domain(facts, integer_domain, allowed_values:)
      translation = Translation.new(domain, PE.variables(left) | PE.variables(right))
      formula = "(not (= #{translation.formula(left)} #{translation.formula(right)}))"
      script = translation.script(formula)
      script_sha256 = Digest::SHA256.hexdigest(script)
      output, status = Open3.capture2e(Z3_EXECUTABLE, "-in", "-T:#{SMT_TIMEOUT_SECONDS}", stdin_data: script)
      parse_solver_output(output, status, translation).merge(
        "solver" => "z3",
        "integer_domain" => integer_domain.to_s, "allowed_values" => allowed_values,
        "script_sha256" => script_sha256
      )
    rescue UnsupportedForSmt, PE::UnsupportedSyntax => error
      { "status" => "unsupported", "reason" => error.message }
    rescue SystemCallError => error
      { "status" => "solver_unavailable", "reason" => "#{error.class}: #{error.message}" }
    end

    def observed_domain(facts, integer_domain = :observed, allowed_values: nil)
      declared = (allowed_values || {}).transform_keys(&:to_s)
      types = facts.fetch("variables").to_h { [_1.fetch("name"), _1.fetch("type")] }
      values = types.to_h do |name, type|
        observed = facts.fetch("rows").map { PE.parse_value(_1.fetch("values").fetch(name)) }.uniq
        observed |= Array(declared[name]) if declared.key?(name)
        observed |= [observed.min - 1, observed.max + 1, 0] if integer_domain == :observed_with_boundaries && type == "int"
        [name, observed]
      end
      ObservedDomain.new(types, values, integer_domain)
    end

    def parse_solver_output(output, status, translation)
      first_line = output.lines.first.to_s.strip
      return { "status" => "equivalent_over_allowed_domain" } if first_line == "unsat"
      return { "status" => "unknown", "detail" => first_lines(output) } if first_line == "unknown"
      if first_line == "timeout" || (!status.success? && output.match?(/timeout|interrupted|tlimit|killed/i))
        return { "status" => "timeout", "detail" => first_lines(output) }
      end
      return { "status" => "solver_error", "detail" => first_lines(output) } unless first_line == "sat" && status.success?

      { "status" => "distinguishable", "witness" => translation.decode_model(output) }
    end

    def first_lines(text)
      text.lines.first(5).join
    end

    # Canonical re-evaluation of a SAT witness. A witness is only evidence of a
    # real difference when both expressions can be evaluated on a concrete row.
    # Set witnesses with unnamed elements and unseen string markers are reported
    # as not_verifiable instead of being promoted to a difference.
    def witness_row_values(witness)
      witness.each_with_object({}) do |(name, value), values|
        case value
        when true, false then values[name] = value.to_s
        when Integer then values[name] = value.to_s
        when String
          return nil if value == UNSEEN_STRING_MARKER

          values[name] = JSON.generate(value)
        when Hash
          contains = Array(value["contains"])
          non_empty = value["non_empty"]
          return nil if non_empty && contains.empty?
          return nil if contains.any? { _1.to_s == UNSEEN_STRING_MARKER }

          values[name] = "Set(#{contains.join(', ')})"
        else
          return nil
        end
      end
    end

    def verify_witness(left_source, right_source, witness)
      row_values = witness_row_values(witness)
      return { "status" => "not_verifiable", "reason" => "witness contains values that are not concrete" } unless row_values

      left = PE.evaluate_row(PE.parse(left_source), row_values)
      right = PE.evaluate_row(PE.parse(right_source), row_values)
      if left == right
        { "status" => "failed", "reason" => "canonical evaluation gives the same value", "left_value" => left,
          "right_value" => right, "row_values" => row_values }
      else
        { "status" => "verified", "left_value" => left, "right_value" => right, "row_values" => row_values }
      end
    rescue PE::EvaluationError, PE::UnsupportedSyntax => error
      { "status" => "not_verifiable", "reason" => "#{error.class}: #{error.message}" }
    end

    # 式 → SMT-LIB の変換。型は事実表の変数型から決める。
    class Translation
      def initialize(domain, variable_names)
        @domain = domain
        @names = with_nil_partners(variable_names)
        @set_facts = {} # [集合変数, 要素] => SMT 変数名
      end

      def formula(node)
        translate(node).first
      end

      def script(formula)
        [
          "(set-logic ALL)",
          *@names.map { |name| "(declare-const #{declared_symbol(name)} #{sort_of(name)})" },
          *@set_facts.values.map { "(declare-const #{_1} Bool)" },
          *domain_constraints,
          "(assert #{formula})",
          "(check-sat)",
          "(get-model)"
        ].join("\n")
      end

      # 解（モデル）から、人が読める入力の記述を作る。式に影響しない変数は出さない。
      def decode_model(output)
        assignments = output.split("(define-fun ").drop(1).to_h do |chunk|
          name, _args, _sort, rest = chunk.split(/\s+/, 4)
          # z3 は単純な記号名の縦棒 |...| を出力時に外す。
          [name.delete("|"), decode_value(first_s_expression(rest.to_s))]
        end
        witness = {}
        @names.each do |name|
          next if set_variable?(name) || !assignments.key?(symbol(name).delete("|"))

          value = assignments.fetch(symbol(name).delete("|"))
          observed = @domain.values_by_variable.fetch(name)
          witness[name] = value.is_a?(String) && !observed.include?(value) ? "<value not seen in observations>" : value
        end
        @names.select { set_variable?(_1) }.each do |name|
          witness[name] = { "non_empty" => assignments[set_symbol(name).delete("|")], "contains" => set_members(name, assignments) }
        end
        witness
      end

      private

      def with_nil_partners(names)
        all = @domain.facts_types.keys
        partners = names.flat_map { |name| [name, "#{name}_is_nil", name.delete_suffix("_is_nil")] }.uniq.select { all.include?(_1) }
        # SQL 読取の列を 1 つでも参照したら、その読取の row_count も宣言する。無いと 0 行なのに結果列がある入力を反例にしてしまう。
        row_counts = partners.filter_map { |name| (match = SQL_VARIABLE.match(name)) && "#{match[:group]}_row_count" }
        (partners + row_counts.flat_map { [_1, "#{_1}_is_nil"] }).uniq.select { all.include?(_1) }
      end

      def symbol(name) = "|v_#{name}|"
      def set_symbol(name) = "|set_#{name}__non_empty|"
      def set_variable?(name) = @domain.facts_types.fetch(name).start_with?("Set[")

      def sort_of(name)
        case @domain.facts_types.fetch(name)
        when "bool" then "Bool"
        when "int" then "Int"
        when "str" then "String"
        else "Bool" # 集合は「空でない」を表す真偽値に抽象化する
        end
      end

      def declared_symbol(name)
        set_variable?(name) ? set_symbol(name) : symbol(name)
      end

      def domain_constraints
        constraints = []
        @names.each do |name|
          type = @domain.facts_types.fetch(name)
          if %w[int str].include?(type)
            if type == "int" && @domain.integer_domain == :full
              # 整数は制約なし。row_count の非負制約だけを下で足す。
            else
              observed = @domain.values_by_variable.fetch(name).map { |value| "(= #{symbol(name)} #{literal(value)})" }
              # 文字列は観測にない値（別のロール名など）も取りうる。「観測していない値」を 1 つだけ許し、プールの欠落を示せるようにする。
              unobserved = type == "str" ? ["(not (or #{observed.join(' ')}))"] : []
              constraints << "(assert (or #{(observed + unobserved).join(' ')}))"
            end
          end
          # 取得件数は負にならない。境界値の探索（observed_with_boundaries）で -1 件を反例にしないための制約。
          constraints << "(assert (>= #{symbol(name)} 0))" if type == "int" && name.end_with?("_row_count")
          # nullable 変数の `<name>_is_nil` が真のとき、本体は事実表の既定値（0 / "" / 空集合）になる。
          next unless name.end_with?("_is_nil") && @names.include?(name.delete_suffix("_is_nil"))

          base = name.delete_suffix("_is_nil")
          constraints << "(assert (=> #{symbol(name)} #{default_constraint(base)}))"
        end
        @set_facts.each { |(set_name, _element), fact| constraints << "(assert (=> #{fact} #{set_symbol(set_name)}))" }
        constraints + sql_group_constraints
      end

      SQL_VARIABLE = /\A(?<group>sql_.+_[0-9a-f]{6})_(?<field>.+)\z/

      # 1 回の SELECT が 0 行なら、その結果の列（bind 以外）は既定値・nil になる。実データの 2178 件で例外なく成り立つ。
      # これが無いと「row_count が 0 なのに role を含む」ような、SQL からは起こりえない入力を反例として出してしまう。
      def sql_group_constraints
        groups = @names.filter_map { |name| (match = SQL_VARIABLE.match(name)) && [match[:group], match[:field], name] }.group_by(&:first)
        groups.filter_map do |group, members|
          row_count = "#{group}_row_count"
          next unless @names.include?(row_count)

          dependent = members.reject { |_group, field, _name| field.start_with?("bind") || field.start_with?("row_count") }.map(&:last)
          clauses = dependent.map { |name| name.end_with?("_is_nil") ? symbol(name) : default_constraint(name) }
          "(assert (=> (= #{symbol(row_count)} 0) (and true #{clauses.join(' ')})))" unless clauses.empty?
        end
      end

      def default_constraint(base)
        case @domain.facts_types.fetch(base)
        when "int" then "(= #{symbol(base)} 0)"
        when "str" then "(= #{symbol(base)} \"\")"
        when "bool" then "(not #{symbol(base)})"
        else "(not #{set_symbol(base)})"
        end
      end

      def literal(value)
        case value
        when true then "true"
        when false then "false"
        when Integer then value.negative? ? "(- #{value.abs})" : value.to_s
        when String then "\"#{value.gsub('"', '""')}\""
        else raise UnsupportedForSmt, "literal #{value.inspect}"
        end
      end

      def translate(node)
        case node
        in PE::Variable(name)
          raise UnsupportedForSmt, "unknown variable #{name}" unless @domain.facts_types.key?(name)
          raise UnsupportedForSmt, "set variable #{name} used as a value" if set_variable?(name)

          [symbol(name), @domain.facts_types.fetch(name)]
        in PE::Literal(value) then [literal(value), value.is_a?(String) ? "str" : value == true || value == false ? "bool" : "int"]
        in PE::Not(operand) then ["(not #{boolean(operand)})", "bool"]
        in PE::And(left, right) then ["(and #{boolean(left)} #{boolean(right)})", "bool"]
        in PE::Or(left, right) then ["(or #{boolean(left)} #{boolean(right)})", "bool"]
        in PE::Compare(operator, PE::Size(collection), PE::Literal(Integer => bound)) then [size_comparison(operator, collection, bound), "bool"]
        in PE::Compare(operator, left, right) then [comparison(operator, translate(left), translate(right)), "bool"]
        in PE::Contains(PE::Variable(name), PE::Literal(element)) then [set_fact(name, element), "bool"]
        # 要素が変数のとき（collection.contains(record_id)）は、変数の値と集合の中身の関係を持たない独立した事実として扱う。
        # 実際には変数の値で決まるため、これにより見つかる入力は実アプリで作れるとは限らない。
        in PE::Contains(PE::Variable(name), PE::Variable(element_name)) then [set_fact(name, "variable:#{element_name}"), "bool"]
        else raise UnsupportedForSmt, "cannot translate #{PE.to_quint(node)}"
        end
      end

      def boolean(node)
        smt, type = translate(node)
        raise UnsupportedForSmt, "#{PE.to_quint(node)} is not boolean" unless type == "bool"

        smt
      end

      def comparison(operator, (left, left_type), (right, right_type))
        raise UnsupportedForSmt, "comparing #{left_type} with #{right_type}" unless left_type == right_type

        case operator
        when "==" then "(= #{left} #{right})"
        when "!=" then "(not (= #{left} #{right}))"
        else
          raise UnsupportedForSmt, "ordering on #{left_type}" unless left_type == "int"

          "(#{operator} #{left} #{right})"
        end
      end

      # 集合は空かどうかだけを持つ。size との比較は「0 と比べるもの」だけ扱える。
      def size_comparison(operator, collection, bound)
        raise UnsupportedForSmt, "size of a non-variable" unless collection.is_a?(PE::Variable) && set_variable?(collection.name)

        non_empty = set_symbol(collection.name)
        case [operator, bound]
        in [">", 0] | ["!=", 0] | [">=", 1] then non_empty
        in ["==", 0] | ["<=", 0] | ["<", 1] then "(not #{non_empty})"
        in [">=", 0] then "true"
        in ["<", 0] then "false"
        else raise UnsupportedForSmt, "set size comparison #{operator} #{bound}"
        end
      end

      def set_fact(name, element)
        raise UnsupportedForSmt, "#{name} is not a set" unless @domain.facts_types.key?(name) && set_variable?(name)

        @set_facts[[name, element]] ||= "|set_#{name}__has_#{@set_facts.length}|"
      end

      def set_members(name, assignments)
        @set_facts.select { |(set_name, _), _| set_name == name }.filter_map { |(_, element), fact| element if assignments[fact.delete("|")] == true }
      end

      def first_s_expression(text)
        text = text.lstrip
        return text[/\A"(?:[^"]|"")*"/m] if text.start_with?('"')
        return text[/\A\((?:[^()]|\([^()]*\))*\)/m] if text.start_with?("(")

        text[/\A[^\s()]+/]
      end

      def decode_value(text)
        case text
        when "true" then true
        when "false" then false
        when /\A-?\d+\z/ then Integer(text)
        when /\A\(-\s*(\d+)\)\z/ then -Integer(::Regexp.last_match(1))
        when /\A"(.*)"\z/m then ::Regexp.last_match(1).gsub('""', '"')
        else text
        end
      end
    end
  end
end
