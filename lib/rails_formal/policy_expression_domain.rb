# frozen_string_literal: true

require_relative "policy_expression"

module RailsFormal
  # 観測データから導いた、変数どうしの関係（ドメイン制約）。「この制約のもとで 2 式が等価」という条件付き等価性の前提になる。
  # どの制約も観測した行で成り立つことを確認しただけの経験的な前提であり、実アプリで常に成り立つことの証明ではない。
  # z3 の距離探索（PolicyExpressionDistinguisher）が暗黙に使う制約と同じ内容を、Lean に渡せる構造として持つ。
  module PolicyExpressionDomain
    PE = PolicyExpression
    SQL_VARIABLE = /\A(?<group>sql_.+_[0-9a-f]{6})_(?<field>.+)\z/
    DEFAULT_BY_TYPE = { "bool" => false, "int" => 0, "str" => "", "Set[int]" => Set.new, "Set[str]" => Set.new, "Set[bool]" => Set.new }.freeze

    class ViolatedOnObservations < StandardError; end

    # kind:
    #   observed_values     整数変数は観測した値のどれか。
    #   nullable_default    <name>_is_nil が真のとき <name> は既定値（0 / "" / 空集合 / false）。
    #   sql_group_empty     SQL 読取の row_count が 0 なら、bind 以外の結果列は既定値で、その _is_nil は真。
    Constraint = Struct.new(:kind, :variables, :detail, :observed_row_count)

    module_function

    # 式が参照する変数と、それに連動する変数（_is_nil・同じ SQL 読取の row_count）に関する制約。
    def constraints_for(facts, variable_names)
      types = facts.fetch("variables").to_h { [_1.fetch("name"), _1.fetch("type")] }
      names = related_variables(types, variable_names)
      row_count = facts.fetch("rows").length
      constraints = observed_value_constraints(facts, types, names, row_count) +
                    nullable_default_constraints(types, names, row_count) +
                    sql_group_constraints(types, names, row_count)
      constraints.each { verify_on_observations!(_1, facts, types) }
    end

    def related_variables(types, variable_names)
      partners = variable_names.flat_map { |name| [name, "#{name}_is_nil", name.delete_suffix("_is_nil")] }.uniq.select { types.key?(_1) }
      row_counts = partners.filter_map { |name| (match = SQL_VARIABLE.match(name)) && "#{match[:group]}_row_count" }
      (partners + row_counts.flat_map { [_1, "#{_1}_is_nil"] }).uniq.select { types.key?(_1) }
    end

    def observed_value_constraints(facts, types, names, row_count)
      names.select { types.fetch(_1) == "int" }.map do |name|
        values = facts.fetch("rows").map { PE.parse_value(_1.fetch("values").fetch(name)) }.uniq.sort
        Constraint.new(:observed_values, [name], { values: }, row_count)
      end
    end

    def nullable_default_constraints(types, names, row_count)
      names.filter_map do |name|
        base = name.delete_suffix("_is_nil")
        next unless name.end_with?("_is_nil") && names.include?(base)

        Constraint.new(:nullable_default, [name, base], { nil_variable: name, value_variable: base, default: DEFAULT_BY_TYPE.fetch(types.fetch(base)) }, row_count)
      end
    end

    def sql_group_constraints(types, names, row_count)
      groups = names.filter_map { |name| (match = SQL_VARIABLE.match(name)) && [match[:group], match[:field], name] }.group_by(&:first)
      groups.filter_map do |group, members|
        row_count_name = "#{group}_row_count"
        next unless names.include?(row_count_name)

        dependents = members.reject { |_group, field, _name| field.start_with?("bind") || field.start_with?("row_count") }.map(&:last)
        next if dependents.empty?

        clauses = dependents.map { |name| name.end_with?("_is_nil") ? [name, true] : [name, DEFAULT_BY_TYPE.fetch(types.fetch(name))] }
        Constraint.new(:sql_group_empty, [row_count_name] + dependents, { row_count_variable: row_count_name, clauses: }, row_count)
      end
    end

    # 前提が観測行で破れていれば、条件付き等価性そのものが無意味なので即座に止める。
    def verify_on_observations!(constraint, facts, types)
      facts.fetch("rows").each_with_index do |row, index|
        environment = row.fetch("values").transform_values { PE.parse_value(_1) }
        next if holds?(constraint, environment)

        raise ViolatedOnObservations, "#{constraint.kind} #{constraint.variables.first(2).inspect} is violated by observation row #{index}"
      end
      constraint
    end

    def holds?(constraint, environment)
      detail = constraint.detail
      case constraint.kind
      when :observed_values then detail.fetch(:values).include?(environment.fetch(constraint.variables.first))
      when :nullable_default then !environment.fetch(detail.fetch(:nil_variable)) || environment.fetch(detail.fetch(:value_variable)) == detail.fetch(:default)
      when :sql_group_empty
        environment.fetch(detail.fetch(:row_count_variable)) != 0 || detail.fetch(:clauses).all? { |name, expected| environment.fetch(name) == expected }
      end
    end

    def describe(constraint)
      "#{constraint.kind}(#{constraint.variables.first(3).join(', ')}#{constraint.variables.length > 3 ? ', …' : ''}) held in all #{constraint.observed_row_count} observed rows"
    end
  end
end
