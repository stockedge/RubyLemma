#!/usr/bin/env ruby
# frozen_string_literal: true

# cegis_policy_observations.rb の LLM なし版。提案役を Gemini ではなく機械的な式合成（PolicyExpressionSynthesizer）にして、
# 同じ seed / oracle プールで反例誘導の帰納合成を回す。LLM に頼らずどこまで収束するかの比較実験用。
require "json"
require "optparse"
require_relative "../lib/rails_formal/policy_expression_synthesizer"
require_relative "policy_observations_to_quint"
require_relative "cegis_policy_observations"

module MechanicalCegisPolicyObservations
  PE = RailsFormal::PolicyExpression

  module_function

  def failing_pool_indexes(tree, pool_rows)
    pool_rows.each_index.reject { |index| PE.evaluate_row(tree, pool_rows.fetch(index).fetch("values")) == pool_rows.fetch(index).fetch("result") }
  end

  def run(argv)
    options = { rounds: 30, counterexamples_per_round: 3, seed_size: 3, random_seed: 42 }
    OptionParser.new do |parser|
      parser.on("--facts PATH") { |value| options[:facts] = value }
      parser.on("--seed-size N", Integer) { |value| options[:seed_size] = value }
      parser.on("--random-seed N", Integer) { |value| options[:random_seed] = value }
      parser.on("--rounds N", Integer) { |value| options[:rounds] = value }
      parser.on("--counterexamples-per-round N", Integer) { |value| options[:counterexamples_per_round] = value }
      parser.on("--output PATH") { |value| options[:output] = value }
    end.parse!(argv)
    facts = JSON.parse(File.read(options.fetch(:facts)))
    raise ArgumentError, "facts have contradictory observations; observation is insufficient" unless facts.fetch("insufficient_observation_groups").empty?

    seed_rows, pool_rows = CegisPolicyObservations.split_seed_and_pool(facts.fetch("rows"), options.fetch(:seed_size), options.fetch(:random_seed))
    raise ArgumentError, "no pool rows; need more distinct observations than --seed-size" if pool_rows.empty?

    original_pool_size = pool_rows.length
    history = []
    options.fetch(:rounds).times do |round|
      synthesis = RailsFormal::PolicyExpressionSynthesizer.synthesize(facts.merge("rows" => seed_rows))
      entry = { "round" => round + 1, "seed_rows" => seed_rows.length, "synthesis_status" => synthesis.fetch("status") }
      history << entry
      unless %w[synthesized constant_result].include?(synthesis.fetch("status"))
        return finish(options, facts, history, nil, original_pool_size, seed_rows.length, detail: synthesis.to_json)
      end

      expression = synthesis.fetch("expression")
      entry.merge!("expression" => expression, "candidate_count" => synthesis.fetch("candidates").length)
      failing = failing_pool_indexes(PE.parse(expression), pool_rows)
      entry.merge!("pool_rows_remaining" => pool_rows.length, "pool_failures" => failing.length)
      return finish(options, facts, history, expression, original_pool_size, seed_rows.length) if failing.empty?

      chosen = CegisPolicyObservations.select_counterexample_indexes(pool_rows, failing, options.fetch(:counterexamples_per_round))
      entry["counterexamples_added"] = chosen.length
      seed_rows += chosen.map { pool_rows.fetch(_1) }
      pool_rows = pool_rows.each_with_index.reject { |_row, index| chosen.include?(index) }.map(&:first)
    end
    finish(options, facts, history, nil, original_pool_size, seed_rows.length)
  rescue ArgumentError, KeyError, OptionParser::ParseError, PolicyObservationsToQuint::Error => error
    warn "mechanical_cegis_policy_observations: #{error.message}"
    2
  end

  # 収束した式は、独立評価器の判定に頼らず Quint でも全行を検査する（検査器の異常は assert_judged! が止める）。
  def finish(options, facts, history, expression, original_pool_size, final_seed_rows, detail: nil)
    first_round = history.find { _1["pool_failures"] }
    verdict = expression && PolicyObservationsToQuint.assert_judged!(PolicyObservationsToQuint.check(facts, expression))
    converged = verdict && verdict.fetch("status") == "consistent_with_observations"
    result = { "policy" => facts.fetch("policy"), "predicate" => facts.fetch("predicate"), "accepted_expression" => converged ? expression : nil,
               "status" => converged ? "cegis_verified_on_oracle_pool" : "cegis_not_converged", "proposer" => "mechanical_synthesizer",
               "pool_size" => original_pool_size, "rounds_used" => history.length, "final_seed_rows" => final_seed_rows,
               "first_proposal_pool_failure_rate" => first_round && (first_round["pool_failures"].to_f / first_round["pool_rows_remaining"]),
               "quint_verdict" => verdict&.slice("status", "cross_check", "rows_checked"), "detail" => detail, "rounds" => history }
    text = JSON.pretty_generate(result)
    options[:output] ? File.write(options.fetch(:output), text) : puts(text)
    converged ? 0 : 1
  end
end

exit MechanicalCegisPolicyObservations.run(ARGV) if $PROGRAM_NAME == __FILE__
