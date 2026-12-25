#!/usr/bin/env ruby
# frozen_string_literal: true

# 事実表（policy_observations_to_quint.rb facts の出力）から、LLM を使わずに観測と一致する最小の真偽値式を合成する。
# --verify を付けると、合成した式を Quint（と独立評価器）で全行検査する。
require "json"
require "optparse"
require_relative "../lib/rails_formal/policy_expression_synthesizer"
require_relative "policy_observations_to_quint"

module SynthesizePolicyExpression
  module_function

  def run(argv)
    options = { verify: false }
    OptionParser.new do |parser|
      parser.on("--facts PATH") { |value| options[:facts] = value }
      parser.on("--output PATH") { |value| options[:output] = value }
      parser.on("--max-size N", Integer) { |value| options[:max_size] = value }
      parser.on("--by-tier", "実行の痕跡に頼らない式を優先する（階層を上げながら合成）") { options[:by_tier] = true }
      parser.on("--max-tier TIER", "使う変数の最高階層: #{RailsFormal::PolicyFeatureTier::TIERS.join(' | ')}") { |value| options[:max_tier] = value.to_sym }
      parser.on("--verify") { options[:verify] = true }
    end.parse!(argv)
    facts = JSON.parse(File.read(options.fetch(:facts)))
    synthesis_options = options.slice(:max_size, :max_tier)
    result = { "policy" => facts.fetch("policy"), "predicate" => facts.fetch("predicate"), "observation_rows" => facts.fetch("rows").length }
    synthesizer = RailsFormal::PolicyExpressionSynthesizer
    result.merge!(options[:by_tier] ? synthesizer.synthesize_by_tier(facts, **synthesis_options.except(:max_tier)) : synthesizer.synthesize(facts, **synthesis_options))
    if options[:verify] && result["expression"]
      verdict = PolicyObservationsToQuint.assert_judged!(PolicyObservationsToQuint.check(facts, result.fetch("expression")))
      result["quint_verdict"] = verdict.slice("status", "cross_check", "rows_checked")
    end
    text = JSON.pretty_generate(result)
    options[:output] ? File.write(options.fetch(:output), text) : puts(text)
    result["status"] == "synthesized" || result["status"] == "constant_result" ? 0 : 1
  rescue ArgumentError, KeyError, OptionParser::ParseError, PolicyObservationsToQuint::Error => error
    warn "synthesize_policy_expression: #{error.message}"
    2
  end
end

exit SynthesizePolicyExpression.run(ARGV) if $PROGRAM_NAME == __FILE__
