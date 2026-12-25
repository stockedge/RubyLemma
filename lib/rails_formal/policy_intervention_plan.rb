# frozen_string_literal: true

require "digest"
require_relative "policy_intervention_catalog"

module RailsFormal
  # 観測した事実行を出発点に、1 つのノブだけを変える介入実験の計画を作る。
  #
  # 観測は「この状態ではこの結果だった」という相関でしかない。ある条件が認可結果を決めているか（因果）は、
  # 他を固定して 1 つだけ変えたときに結果が反転するかで測る。計画は次の 2 層に分ける。
  #   scenario      ノブの水準を全部決めた実アプリの状態。事実行から復元する（出発点）。
  #   intervention  scenario から 1 ノブだけ別の水準に変える操作。
  # 実行（実 Rails）は scenario を 1 回構築し、全述語を評価し、介入ごとに変更→再評価→元に戻す。
  # 述語ごとに scenario を作り直さないので、ある述語の事実行から作った scenario で他の述語の介入も測れる。
  module PolicyInterventionPlan
    SCHEMA_VERSION = 1
    class Error < StandardError; end

    module_function

    # facts_by_predicate: "Policy#predicate?" => 事実表（policy_observations_to_quint.rb facts の出力）。
    # multi_knob: true のとき、制約を満たす 2〜max_multi_knobs 個のノブを同時に変える介入も計画する。
    def build(catalog:, facts_by_predicate:, multi_knob: false, max_multi_knobs: 2)
      raise Error, "no facts given" if facts_by_predicate.empty?
      raise Error, "max_multi_knobs must be at least 2" if multi_knob && max_multi_knobs < 2

      scenarios_by_assignment = {}
      predicate_summaries = {}
      facts_by_predicate.sort.each do |predicate_key, facts|
        predicate_summaries[predicate_key] = collect_scenarios(catalog, predicate_key, facts, scenarios_by_assignment)
      end
      scenarios = scenarios_by_assignment.map { |assignment, origins| build_scenario(catalog, assignment, origins, multi_knob:, max_multi_knobs:) }.sort_by { _1.fetch("id") }
      {
        "schema_version" => SCHEMA_VERSION,
        "knobs" => catalog.knobs.transform_values { |knob| { "levels" => knob.levels, "default_level" => knob.default_level } },
        "multi_knob" => { "enabled" => multi_knob, "max_knobs" => multi_knob ? max_multi_knobs : 1 },
        "execution_contract" => {
          "database" => "transaction_rollback_or_separate_database_required",
          "cache" => "clear_or_namespace_required",
          "cleanup" => "restore_base_scenario_after_each_intervention",
          "required_execution_fields" => %w[isolation.database isolation.cache validity]
        },
        "predicates" => predicate_summaries,
        "scenarios" => scenarios
      }
    end

    def scenario_id(assignment)
      "sc-#{Digest::SHA256.hexdigest(JSON.generate(assignment.sort.to_h))[0, 10]}"
    end

    # 事実行 → ノブの水準。観測できないノブは既定水準にし、どのノブがそうだったかを述語ごとに残す。
    def collect_scenarios(catalog, predicate_key, facts, scenarios_by_assignment)
      variable_names = facts.fetch("variables").map { _1.fetch("name") }
      observed_knobs = catalog.knobs.keys.select { catalog.observable_projection(_1, variable_names, policy: facts.fetch("policy")) }
      facts.fetch("rows").each_with_index do |row, row_index|
        decoded = catalog.decode(row.fetch("values"), variable_names, policy: facts.fetch("policy"))
        possible_assignments(catalog, predicate_key, row_index, decoded).each do |assignment|
          origin = (scenarios_by_assignment[assignment.sort.to_h] ||= {})[predicate_key] ||= { "row_indexes" => [], "result_counts" => { "true" => 0, "false" => 0 } }
          origin["row_indexes"] << row_index
          origin.fetch("result_counts")[row.fetch("result").to_s] += 1
        end
      end
      { "observed_knobs" => observed_knobs, "unobserved_knobs" => catalog.knobs.keys - observed_knobs, "row_count" => facts.fetch("rows").length }
    end

    # 同じ状態から作った行の結果が全部同じならその値。割れていれば、観測できないノブに結果が依存している（nil）。
    def agreed_result(result_counts)
      return true if result_counts.fetch("false").zero?
      return false if result_counts.fetch("true").zero?

      nil
    end

    # 復元できなかったノブ（UNOBSERVABLE）は全水準に展開する。その行はどの水準の状態だった可能性もあるため。
    # 不可能な組み合わせ（制約違反）は落とす。全部が不可能なら、復元が間違っているので止める。
    def possible_assignments(catalog, predicate_key, row_index, decoded)
      unknown_knobs = decoded.select { |_, level| level == PolicyInterventionCatalog::UNOBSERVABLE }.keys
      fixed = catalog.default_assignment.merge(decoded.reject { |name, _| unknown_knobs.include?(name) })
      combinations = unknown_knobs.map { |name| catalog.knob(name).levels }.then { |level_lists| level_lists.empty? ? [[]] : level_lists.first.product(*level_lists.drop(1)) }
      assignments = combinations.map { |levels| fixed.merge(unknown_knobs.zip(levels).to_h) }
      possible = assignments.reject { catalog.violated_constraint(_1) }
      raise Error, "#{predicate_key} row #{row_index} decodes only to impossible states: #{assignments.first.inspect}" if possible.empty?

      possible
    end

    def build_scenario(catalog, assignment, origins, multi_knob: false, max_multi_knobs: 2)
      interventions = []
      inapplicable = []
      assignment.each do |knob_name, from_level|
        (catalog.knob(knob_name).levels - [from_level]).each do |to_level|
          changed = assignment.merge(knob_name => to_level)
          if (violated = catalog.violated_constraint(changed))
            inapplicable << { "knob" => knob_name, "from_level" => from_level, "to_level" => to_level, "reason" => violated[:reason] }
          else
            interventions << { "id" => "#{scenario_id(assignment)}:#{knob_name}=#{to_level}", "knob" => knob_name, "from_level" => from_level, "to_level" => to_level }
          end
        end
      end
      multi = multi_knob ? multi_knob_interventions(catalog, assignment, max_multi_knobs:) : { "applicable" => [], "inapplicable" => [] }
      {
        "id" => scenario_id(assignment),
        "assignment" => assignment,
        "origins" => origins.sort.to_h { |predicate_key, origin| [predicate_key, origin.merge("agreed_result" => agreed_result(origin.fetch("result_counts")))] },
        "interventions" => interventions,
        "inapplicable_interventions" => inapplicable,
        "multi_knob_interventions" => multi.fetch("applicable"),
        "inapplicable_multi_knob_interventions" => multi.fetch("inapplicable")
      }
    end

    # #25 Constrained multi-knob interventions: change 2..max knobs at once,
    # only when the resulting assignment satisfies every catalog constraint.
    # The interventions are separate from the single-knob list so callers can
    # keep a factorial design explicit.
    def multi_knob_interventions(catalog, assignment, max_multi_knobs:)
      knobs = assignment.keys.sort
      applicable = []
      inapplicable = []
      (2..[max_multi_knobs, knobs.length].min).each do |size|
        knobs.combination(size).each do |names|
          names.map { |name| (catalog.knob(name).levels - [assignment.fetch(name)]).map { |level| [name, level] } }
               .then { |choices| choices.first.product(*choices.drop(1)) }
               .each do |changes|
            changed = assignment.merge(changes.to_h)
            if (violated = catalog.violated_constraint(changed))
              inapplicable << { "changes" => changes.to_h, "knobs" => changes.map(&:first), "reason" => violated[:reason] }
              next
            end

            label = changes.map { |name, level| "#{name}=#{level}" }.join(",")
            applicable << { "id" => "#{scenario_id(assignment)}:#{label}", "changes" => changes.to_h,
                            "knobs" => changes.map(&:first), "from" => changes.map { |name, _| [name, assignment.fetch(name)] }.to_h,
                            "to" => changes.to_h }
          end
        end
      end
      { "applicable" => applicable, "inapplicable" => inapplicable }
    end
  end
end
