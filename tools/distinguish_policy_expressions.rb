#!/usr/bin/env ruby
# frozen_string_literal: true

# 2 つの式が、事実表の入力領域で食い違う入力を z3 で探す。両方が観測と一致しているなら、
# 見つかった入力は「観測プールに無い場合分け」であり、実アプリでその状態を作れば片方を反証できる。
require "json"
require "optparse"
require_relative "../lib/rails_formal/policy_expression_distinguisher"
require_relative "policy_observations_to_quint"

module DistinguishPolicyExpressions
  module_function

  def run(argv)
    options = {}
    OptionParser.new do |parser|
      parser.on("--facts PATH") { |value| options[:facts] = value }
      parser.on("--left EXPR") { |value| options[:left] = value }
      parser.on("--right EXPR") { |value| options[:right] = value }
      parser.on("--output PATH") { |value| options[:output] = value }
      parser.on("--with-boundaries", "整数は観測値に加えて最小値-1・最大値+1・0 も探す") { options[:integer_domain] = :observed_with_boundaries }
    end.parse!(argv)
    facts = JSON.parse(File.read(options.fetch(:facts)))
    verdicts = %i[left right].to_h do |side|
      [side, PolicyObservationsToQuint.check(facts, options.fetch(side))]
    end
    # 観測と一致しない式との差は「プールの欠落」ではなく単なる誤りなので、先に全行一致を確認する。
    inconsistent = verdicts.reject { |_side, verdict| verdict.fetch("status") == "consistent_with_observations" }
    raise ArgumentError, "expressions must match all observations first: #{inconsistent.map { |side, verdict| "#{side}=#{verdict.fetch('status')}" }.join(', ')}" if inconsistent.any?

    result = RailsFormal::PolicyExpressionDistinguisher.distinguish(facts, options.fetch(:left), options.fetch(:right),
                                                                                 integer_domain: options.fetch(:integer_domain, :observed))
    text = JSON.pretty_generate(result.merge("left" => options.fetch(:left), "right" => options.fetch(:right)))
    options[:output] ? File.write(options.fetch(:output), text) : puts(text)
    case result.fetch("status")
    when "distinguishable" then 1
    when "equivalent_over_allowed_domain", "equivalent_over_observed_domain" then 0
    else 2
    end
  rescue ArgumentError, KeyError, OptionParser::ParseError, PolicyObservationsToQuint::Error => error
    warn "distinguish_policy_expressions: #{error.message}"
    2
  end
end

exit DistinguishPolicyExpressions.run(ARGV) if $PROGRAM_NAME == __FILE__
