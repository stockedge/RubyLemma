#!/usr/bin/env ruby
# frozen_string_literal: true

# Rails/PolicyExpression.lean の評価器を使う検査。
#   differential: 事実表の全行を Lean の評価器で評価し、Ruby の評価器・実アプリの記録と照合する。
#   prove: 2 式が評価器の意味論の上で等価であることを Lean に証明させる（変数の型だけを仮定）。
require "json"
require "optparse"
require_relative "../lib/rails_formal/policy_expression_lean_semantics"

module LeanCheckPolicyExpressions
  Semantics = RailsFormal::PolicyExpressionLeanSemantics

  module_function

  def run(argv)
    mode = argv.shift
    options = { expressions: [] }
    OptionParser.new do |parser|
      parser.on("--facts PATH") { |value| options[:facts] = value }
      parser.on("--expression EXPR") { |value| options[:expressions] << value }
      parser.on("--left EXPR") { |value| options[:left] = value }
      parser.on("--right EXPR") { |value| options[:right] = value }
      parser.on("--output PATH") { |value| options[:output] = value }
    end.parse!(argv)
    facts = JSON.parse(File.read(options.fetch(:facts)))
    result = dispatch(mode, facts, options)
    text = JSON.pretty_generate(result)
    options[:output] ? File.write(options.fetch(:output), text) : puts(text)
    %w[agree proved_propositionally proved_in_semantics].include?(result.fetch("status")) ? 0 : 1
  rescue ArgumentError, KeyError, OptionParser::ParseError, Errno::ENOENT, JSON::ParserError, RailsFormal::PolicyExpression::UnsupportedSyntax => error
    warn "lean_check_policy_expressions: #{error.message}"
    2
  end

  def dispatch(mode, facts, options)
    case mode
    when "differential"
      raise ArgumentError, "give at least one --expression" if options.fetch(:expressions).empty?

      Semantics.differential(facts, options.fetch(:expressions))
    when "prove"
      types = facts.fetch("variables").to_h { [_1.fetch("name"), _1.fetch("type")] }
      Semantics.prove(options.fetch(:left), options.fetch(:right), types)
    else raise ArgumentError, "mode must be differential or prove"
    end
  end
end

exit LeanCheckPolicyExpressions.run(ARGV) if $PROGRAM_NAME == __FILE__
