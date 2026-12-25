# frozen_string_literal: true

require "json"
require_relative "policy_expression"

module RailsFormal
  # 介入実験の単位（ノブ）の定義。ノブは「実アプリで 1 つだけ変えられる業務上の条件」（ロール・在籍状態・所有関係など）で、
  # 水準（level）ごとに、事実表の変数がどんな値になるか（射影）を持つ。
  #
  # 射影は 2 つの用途に使う。
  #   decode   事実行の値から、その行がどの水準の状態だったかを復元する（介入の出発点）。
  #   override 水準を変えたとき、式が読む変数がどう変わるべきかを求める（式が予測する反転）。
  # 射影に載せていない変数（SQL の結果 ID・bind 値・行数など）は、介入しても事実行の値のまま残る。
  # 式がそうした変数に頼っていれば、介入後の予測が外れる。それが「代理変数」の検出になる。
  #
  # 変数の値の指定:
  #   "Set(0)"                          Quint リテラルそのもの。
  #   {pattern: REGEX, sample: LITERAL} decode は REGEX に全体一致、override は sample を使う（ID の集合など値が一意でないとき）。
  #   {same_as: VAR}                    同じ行の別の変数と等しい。
  #   {different_from: VAR}             同じ行の別の整数変数と異なる（override は VAR + 1）。
  class PolicyInterventionCatalog
    class Error < StandardError; end

    Level = Struct.new(:name, :variable_specs, :decodable)
    Knob = Struct.new(:name, :levels, :default_level, :projections, :unobservable_when)
    # 行の値だけではこのノブの水準が決まらない（読む SQL が走らなかった等）ことを表す。計画は全水準に展開する。
    UNOBSERVABLE = :unobservable
    # 水準の射影を 1 組にしたもの。事実表に載っている変数が違う述語ごとに、使える組が変わる。
    Projection = Struct.new(:levels_by_name, :policies)

    attr_reader :knobs, :constraints

    def self.load(path) = new(JSON.parse(File.read(path)))

    def initialize(definition)
      raise Error, "unsupported schema_version #{definition['schema_version'].inspect}" unless definition["schema_version"] == 1

      @knobs = definition.fetch("knobs").to_h { |name, knob| [name, parse_knob(name, knob)] }
      @constraints = definition.fetch("constraints", []).map { parse_constraint(_1) }
      raise Error, "catalog has no knobs" if @knobs.empty?
    end

    def knob(name) = @knobs.fetch(name) { raise Error, "unknown knob #{name.inspect}" }

    def default_assignment = @knobs.transform_values(&:default_level)

    # 事実表の変数名の集合に対し、そのノブを観測できる射影（なければ nil）。
    # 同じ変数名でもポリシーによって指すものが違う（record が別のモデルになる）ので、射影は対象ポリシーを限定できる。
    # 射影の変数が 1 つでも事実表にあれば観測できるとみなし、無い変数は無視する。
    def observable_projection(knob_name, variable_names, policy:)
      knob(knob_name).projections.find do |projection|
        (projection.policies.nil? || projection.policies.include?(policy)) &&
          projection.levels_by_name.values.any? { |level| level.variable_specs.keys.any? { variable_names.include?(_1) } }
      end
    end

    # 事実行の値から、観測できるノブの水準を復元する。観測できるのにどの水準にも一致しない・複数に一致する場合は止める。
    # ノブの unobservable_when が行に当てはまるときは、水準を決めずに UNOBSERVABLE とする（読む SQL が走らなかった行など）。
    def decode(row_values, variable_names, policy:)
      @knobs.each_key.with_object({}) do |name, assignment|
        projection = observable_projection(name, variable_names, policy:)
        next unless projection
        next assignment[name] = UNOBSERVABLE if unobservable?(knob(name), row_values, variable_names)

        matched = projection.levels_by_name.select { |_, level| level.decodable && matches?(level, row_values, variable_names) }.keys
        raise Error, "knob #{name} matches no decodable level in a row (values: #{describe_values(row_values, projection)})" if matched.empty?
        raise Error, "knob #{name} matches several levels #{matched.inspect} in a row" if matched.length > 1

        assignment[name] = matched.first
      end
    end

    # 水準を変えたとき、事実行のどの変数がどの値になるか。事実表に無い変数は含めない。
    def override(knob_name, level_name, row_values, variable_names, policy:)
      projection = observable_projection(knob_name, variable_names, policy:)
      return {} unless projection

      level = projection.levels_by_name[level_name]
      return {} unless level

      level.variable_specs.select { |variable, _| variable_names.include?(variable) }.to_h do |variable, spec|
        [variable, override_value(spec, row_values, variable)]
      end
    end

    # 射影が触る変数（事実表にあるものだけ）。式が読む変数との突き合わせに使う。
    # same_as / different_from が参照する変数（本人の ID など）は値を変えないが、等値比較の相手なので射影の一部として数える。
    def projected_variables(knob_name, variable_names, policy:)
      projection = observable_projection(knob_name, variable_names, policy:)
      return [] unless projection

      projection.levels_by_name.values.flat_map do |level|
        level.variable_specs.flat_map { |variable, spec| [variable, *(spec[:same_as] || spec[:different_from] if spec.is_a?(Hash))] }
      end.uniq.select { variable_names.include?(_1) }
    end

    def violated_constraint(assignment)
      constraints.find { |constraint| constraint[:if].all? { |knob_name, level| assignment.fetch(knob_name) == level } && !satisfies_requirement?(constraint[:requires], assignment) }
    end

    private

    def unobservable?(knob, row_values, variable_names)
      return false if knob.unobservable_when.empty?

      knob.unobservable_when.all? { |variable, literal| variable_names.include?(variable) && row_values.fetch(variable) == literal }
    end

    def satisfies_requirement?(requires, assignment)
      requires.all? { |knob_name, allowed_levels| allowed_levels.include?(assignment.fetch(knob_name)) }
    end

    def parse_constraint(constraint)
      condition = constraint.fetch("if")
      requires = constraint.fetch("requires")
      [condition, requires].each do |part|
        part.each do |knob_name, levels|
          levels = [levels].flatten
          raise Error, "constraint mentions unknown knob #{knob_name}" unless @knobs.key?(knob_name)
          raise Error, "constraint mentions unknown level of #{knob_name}: #{levels.inspect}" unless (levels - @knobs.fetch(knob_name).levels).empty?
        end
      end
      { if: condition, requires: requires.transform_values { [_1].flatten }, reason: constraint.fetch("reason") }
    end

    def parse_knob(name, knob)
      levels = knob.fetch("levels")
      raise Error, "knob #{name} needs at least two levels" if levels.length < 2
      default_level = knob.fetch("default_level")
      raise Error, "knob #{name} default_level #{default_level.inspect} is not a level" unless levels.include?(default_level)

      projections = knob.fetch("projections", []).map do |projection|
        level_definitions = projection.fetch("levels").to_h do |level_name, level|
          raise Error, "knob #{name} projection mentions unknown level #{level_name.inspect}" unless levels.include?(level_name)

          [level_name, Level.new(level_name, level.fetch("variables").transform_values { parse_spec(_1) }, level.fetch("decodable", true))]
        end
        Projection.new(level_definitions, projection["policies"])
      end
      unobservable_when = knob.fetch("unobservable_when", {})
      raise Error, "knob #{name} unobservable_when must map variable names to literals" unless unobservable_when.is_a?(Hash) && unobservable_when.values.all?(String)

      Knob.new(name, levels, default_level, projections, unobservable_when)
    end

    def parse_spec(spec)
      return spec if spec.is_a?(String)
      raise Error, "unsupported variable spec #{spec.inspect}" unless spec.is_a?(Hash)

      if spec.keys.sort == %w[pattern sample]
        anchored = Regexp.new("\\A(?:#{spec.fetch('pattern')})\\z")
        raise Error, "sample #{spec['sample'].inspect} does not match pattern #{spec['pattern'].inspect}" unless anchored.match?(spec.fetch("sample"))

        { pattern: anchored, sample: spec.fetch("sample") }
      elsif spec.keys == ["same_as"] then { same_as: spec.fetch("same_as") }
      elsif spec.keys == ["different_from"] then { different_from: spec.fetch("different_from") }
      else raise Error, "unsupported variable spec #{spec.inspect}"
      end
    end

    def matches?(level, row_values, variable_names)
      level.variable_specs.all? do |variable, spec|
        next true unless variable_names.include?(variable) # 射影の一部だけが事実表にある場合、無い変数は判定に使わない

        actual = row_values.fetch(variable)
        case spec
        in String then actual == spec
        in { pattern: _ } then spec.fetch(:pattern).match?(actual)
        in { same_as: _ } then actual == row_values.fetch(spec[:same_as])
        in { different_from: _ } then actual != row_values.fetch(spec[:different_from])
        end
      end
    end

    def override_value(spec, row_values, variable)
      case spec
      in String then spec
      in { sample: _ } then spec.fetch(:sample)
      in { same_as: _ } then row_values.fetch(spec[:same_as])
      in { different_from: _ }
        other = row_values.fetch(spec[:different_from])
        raise Error, "different_from needs an integer variable but #{spec[:different_from]} is #{other.inspect} (while overriding #{variable})" unless other.match?(/\A-?\d+\z/)

        (Integer(other) + 1).to_s
      end
    end

    def describe_values(row_values, projection)
      variables = projection.levels_by_name.values.flat_map { _1.variable_specs.keys }.uniq
      variables.filter_map { |variable| "#{variable}=#{row_values[variable]}" if row_values.key?(variable) }.join(", ")
    end
  end
end
