#!/usr/bin/env ruby
# frozen_string_literal: true

# policy 観測の事実表を seed 行（少数）と oracle プール行（残り）に分け、反例誘導型の帰納合成（CEGIS）で Quint の真偽値式を探す。
# プール行は実アプリが返した真値（oracle）。提案式が seed と一致しプールの行と食い違えば、その行を seed に足して再提案させる。
# Gemini に送るのは変数名・型・事実表の値と過去の試行だけで、mio のソースコードは送らない。
require "json"
require "optparse"
require_relative "../lib/rails_formal/gemini_hypothesis_provider"
require_relative "policy_observations_to_quint"
require_relative "generalize_policy_observations"

module CegisPolicyObservations
  module_function

  # 食い違った行から、結果が true / false の両方を優先して最大 count 行を選ぶ。
  def select_counterexample_indexes(pool_rows, failing_indexes, count)
    by_result = failing_indexes.group_by { |index| pool_rows.fetch(index).fetch("result") }
    queues = by_result.values.map(&:dup)
    selected = []
    selected << queues.map(&:shift).compact while selected.flatten.length < count && queues.any?(&:any?)
    selected.flatten.first(count)
  end

  # 少数観測を再現するため、結果が true / false の行を 1 行ずつ含む seed_size 行を決定的に選ぶ。残りが oracle プール。
  def split_seed_and_pool(rows, seed_size, random_seed)
    indexes = rows.each_index.to_a.shuffle(random: Random.new(random_seed))
    seed_indexes = [true, false].filter_map { |result| indexes.find { |index| rows.fetch(index).fetch("result") == result } }
    seed_indexes += (indexes - seed_indexes).first([seed_size - seed_indexes.length, 0].max)
    [seed_indexes.sort.map { rows.fetch(_1) }, (indexes - seed_indexes).sort.map { rows.fetch(_1) }]
  end

  def run(argv)
    options = { rounds: 8, location: "global", counterexamples_per_round: 3, seed_size: 3, random_seed: 42 }
    OptionParser.new do |parser|
      parser.on("--facts PATH") { |value| options[:facts] = value }
      parser.on("--seed-size N", Integer) { |value| options[:seed_size] = value }
      parser.on("--random-seed N", Integer) { |value| options[:random_seed] = value }
      parser.on("--project ID") { |value| options[:project] = value }
      parser.on("--location LOCATION") { |value| options[:location] = value }
      parser.on("--rounds N", Integer) { |value| options[:rounds] = value }
      parser.on("--counterexamples-per-round N", Integer) { |value| options[:counterexamples_per_round] = value }
      parser.on("--output PATH") { |value| options[:output] = value }
    end.parse!(argv)
    facts = JSON.parse(File.read(options.fetch(:facts)))
    raise ArgumentError, "facts have contradictory observations; observation is insufficient" unless facts.fetch("insufficient_observation_groups").empty?

    seed_rows, pool_rows = split_seed_and_pool(facts.fetch("rows"), options.fetch(:seed_size), options.fetch(:random_seed))
    raise ArgumentError, "no pool rows; need more distinct observations than --seed-size" if pool_rows.empty?

    original_pool_size = pool_rows.length
    provider = RailsFormal::GeminiHypothesisProvider.new(project: options.fetch(:project), location: options.fetch(:location))
    attempts = []
    history = []
    options.fetch(:rounds).times do |round|
      seed_facts = facts.merge("rows" => seed_rows)
      response = provider.generate_structured_json(system_instruction: GeneralizePolicyObservations::INSTRUCTIONS,
                                                   user_content: GeneralizePolicyObservations.request_content(seed_facts, attempts),
                                                   response_schema: GeneralizePolicyObservations::SCHEMA)
      expression = response.fetch("output").fetch("quint_expression").strip
      entry = { "round" => round + 1, "expression" => expression, "seed_rows" => seed_rows.length }
      seed_verdict = PolicyObservationsToQuint.assert_judged!(PolicyObservationsToQuint.check(seed_facts, expression))
      entry["seed_status"] = seed_verdict.fetch("status")
      unless seed_verdict.fetch("status") == "consistent_with_observations"
        attempts << { "expression" => expression, "status" => seed_verdict.fetch("status"),
                      "failing_rows" => seed_verdict["failing_rows"]&.map { _1.except("row_index") }, "error" => seed_verdict["detail"]&.lines&.first(6)&.join }
        history << entry
        next
      end

      pool_verdict = PolicyObservationsToQuint.assert_judged!(PolicyObservationsToQuint.check(facts.merge("rows" => pool_rows), expression))
      failing_indexes = pool_verdict.fetch("failing_rows", []).map { _1.fetch("row_index") }
      entry["pool_status"] = pool_verdict.fetch("status")
      entry["pool_rows_remaining"] = pool_rows.length
      entry["pool_failures"] = failing_indexes.length
      history << entry
      if pool_verdict.fetch("status") == "consistent_with_observations"
        return finish(options, facts, history, expression, original_pool_size, seed_rows.length)
      end
      return finish(options, facts, history, nil, original_pool_size, seed_rows.length, detail: pool_verdict["detail"]) if failing_indexes.empty?

      chosen = select_counterexample_indexes(pool_rows, failing_indexes, options.fetch(:counterexamples_per_round))
      entry["counterexamples_added"] = chosen.length
      seed_rows += chosen.map { pool_rows.fetch(_1) }
      pool_rows = pool_rows.each_with_index.reject { |_row, index| chosen.include?(index) }.map(&:first)
      attempts << { "expression" => expression, "status" => "falsified_by_oracle", "note" => "the oracle rows listed in rows now include the counterexamples" }
    end
    finish(options, facts, history, nil, original_pool_size, seed_rows.length)
  rescue ArgumentError, KeyError, OptionParser::ParseError, PolicyObservationsToQuint::Error => error
    warn "cegis_policy_observations: #{error.message}"
    2
  end

  def finish(options, facts, history, expression, original_pool_size, final_seed_rows, detail: nil)
    first_round = history.find { _1["pool_failures"] }
    result = { "policy" => facts.fetch("policy"), "predicate" => facts.fetch("predicate"), "accepted_expression" => expression,
               "status" => expression ? "cegis_verified_on_oracle_pool" : "cegis_not_converged",
               "pool_size" => original_pool_size, "rounds_used" => history.length, "final_seed_rows" => final_seed_rows,
               "first_proposal_pool_failure_rate" => first_round && (first_round["pool_failures"].to_f / first_round["pool_rows_remaining"]),
               "detail" => detail, "rounds" => history }
    text = JSON.pretty_generate(result)
    options[:output] ? File.write(options.fetch(:output), text) : puts(text)
    expression ? 0 : 1
  end
end

exit CegisPolicyObservations.run(ARGV) if $PROGRAM_NAME == __FILE__
