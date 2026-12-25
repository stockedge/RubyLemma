# frozen_string_literal: true

require "json"

module RailsFormal
  # 介入実験を rspec_policy_observer.rb 付きで実行したときの観測（JSONL）を、状態ごとの事実行に直す。
  # 介入後の状態で、式が読む変数（SQL の結果・bind 値・行数を含む）が実際にどんな値になったかが分かるので、
  # 「ノブの射影」という仮定を置かずに、式が介入後の状態でも結果を当てるかを調べられる。
  #
  # 観測は実行側の evaluation_order（状態ラベルと述語の呼び出し順）と照合する。呼び出し数・述語・結果のどれかが
  # 食い違えば、対応づけが信用できないので止める。
  module PolicyInterventionObservations
    class Error < StandardError; end

    TAG_KEY = "observation_tag"
    SCENARIO_IN_DESCRIPTION = /scenario (sc-[0-9a-f]+)/

    module_function

    # facts_builder: (jsonl_path, policy:, predicate:) → 事実表。policy_observations_to_quint.rb の build_facts に相当する。
    # 戻り値: { "Policy#predicate?" => { variables: [名前], rows_by_tag: { "scenario_id|label" => { 変数名 => Quint リテラル } } } }
    def measured_rows(observations_path:, execution:, work_directory:, facts_builder:)
      scenarios = execution.fetch("scenarios")
      order_by_scenario = scenarios.to_h { [_1.fetch("id"), _1] }
      raise Error, "empty or duplicate execution scenarios" if scenarios.empty? || order_by_scenario.size != scenarios.size

      expected = Hash.new { |hash, key| hash[key] = {} }
      scenarios.each do |scenario|
        id = scenario.fetch("id")
        states = [["base", scenario.fetch("base_results")]]
        scenario.fetch("interventions").each do |intervention|
          states << [intervention.fetch("id"), intervention.fetch("results")] if intervention["results"]
        end
        raise Error, "#{id}: duplicate state labels" unless states.map(&:first).uniq.size == states.size

        calls = states.flat_map do |label, results|
          results.map do |key, value|
            raise Error, "#{id}: non-boolean result for #{key}" unless [true, false].include?(value)

            expected[key]["#{id}|#{label}"] = value
            [label, key]
          end
        end
        raise Error, "#{id}: incomplete evaluation order" if calls.empty? || calls.sort != scenario.fetch("evaluation_order").sort
      end
      per_predicate_paths = tag_and_split(observations_path, order_by_scenario, work_directory)
      per_predicate_paths.to_h do |predicate_key, path|
        policy, predicate = predicate_key.split("#", 2)
        facts = facts_builder.call(path, policy:, predicate:)
        tag_variable = facts.fetch("variables").find { _1.fetch("source") == "argument0_#{TAG_KEY}" }&.fetch("name") or raise Error, "#{predicate_key}: tag variable is missing from the facts"
        rows_by_tag = {}
        results = expected.fetch(predicate_key)
        facts.fetch("rows").each do |row|
          values = row.fetch("values")
          tag = JSON.parse(values.fetch(tag_variable))
          raise Error, "#{predicate_key}: duplicate fact tag #{tag}" if rows_by_tag.key?(tag)
          raise Error, "#{predicate_key}: unexpected fact for #{tag}" unless results.key?(tag) && results[tag] == row.fetch("result")

          rows_by_tag[tag] = values.except(tag_variable)
        end
        raise Error, "#{predicate_key}: missing fact tags" unless rows_by_tag.size == results.size

        [predicate_key, { variables: facts.fetch("variables").map { _1.fetch("name") } - [tag_variable], rows_by_tag: }]
      end
    end

    # 観測 1 件ごとに、状態ラベルを引数として埋め込み（事実表で行が潰れないようにし、行から状態を引けるようにする）、述語ごとのファイルに分ける。
    def tag_and_split(observations_path, executed_by_scenario_id, work_directory)
      files = {}
      seen = {}
      begin
        File.foreach(observations_path) do |line|
          record = JSON.parse(line)
          raise Error, "example #{record.dig('example', 'description')} did not pass" unless record.dig("example", "status") == "passed"

          scenario_id = record.dig("example", "description")[SCENARIO_IN_DESCRIPTION, 1] or raise Error, "observation without a scenario id: #{record.dig('example', 'description')}"
          executed = executed_by_scenario_id.fetch(scenario_id) { raise Error, "observations for scenario #{scenario_id} which is not in the execution result" }
          raise Error, "duplicate scenario #{scenario_id}" if seen.key?(scenario_id)

          seen[scenario_id] = true
          order = executed.fetch("evaluation_order")
          observations = record.fetch("observations")
          raise Error, "scenario #{scenario_id}: #{observations.length} observations but #{order.length} evaluations" unless observations.length == order.length

          observations.zip(order).each do |observation, (label, predicate_key)|
            verify_observation!(observation, scenario_id, label, predicate_key, executed)
            raise Error, "#{scenario_id}: policy call already has arguments" unless observation.dig("inputs", "arguments").empty?

            observation["inputs"]["arguments"] = [{ TAG_KEY => "#{scenario_id}|#{label}" }]
            (files[predicate_key] ||= File.open(File.join(work_directory, "predicate-#{files.size}.jsonl"), "w")).puts(JSON.generate(record.merge("observations" => [observation])))
          end
        end
      ensure
        files.each_value { |file| file.close unless file.closed? }
      end
      missing = executed_by_scenario_id.keys - seen.keys
      raise Error, "missing scenarios: #{missing.join(', ')}" unless missing.empty?

      files.transform_values(&:path)
    end

    def verify_observation!(observation, scenario_id, label, predicate_key, executed)
      actual_key = "#{observation.fetch('policy')}##{observation.fetch('predicate')}"
      raise Error, "#{scenario_id}: observation #{actual_key} but the execution log says #{predicate_key} (#{label})" unless actual_key == predicate_key

      expected = label == "base" ? executed.fetch("base_results") : executed.fetch("interventions").find { _1.fetch("id") == label }&.fetch("results") || raise(Error, "#{scenario_id}: unknown label #{label}")
      raise Error, "#{scenario_id} #{label} #{predicate_key}: observed result #{observation['result'].inspect} differs from the executed #{expected.fetch(predicate_key).inspect}" unless observation.fetch("result") == expected.fetch(predicate_key)
    end
  end
end
