#!/usr/bin/env ruby
# frozen_string_literal: true

# 2 つの真偽値式が、原子命題を独立な真偽値とみなして等価であることを Lean 4 で証明する。
# 証明が通らなければ、z3 とは独立に総当たりで反例の割当を出す。
require "json"
require "optparse"
require_relative "../lib/rails_formal/policy_expression_lean"

module ProvePolicyExpressionEquivalence
  module_function

  def run(argv)
    options = {}
    OptionParser.new do |parser|
      parser.on("--left EXPR") { |value| options[:left] = value }
      parser.on("--right EXPR") { |value| options[:right] = value }
      parser.on("--lean-output PATH", "証明に使った Lean ファイルを残す") { |value| options[:lean_output] = value }
      parser.on("--output PATH") { |value| options[:output] = value }
    end.parse!(argv)
    result = RailsFormal::PolicyExpressionLean.prove(options.fetch(:left), options.fetch(:right), source_path: options[:lean_output])
    text = JSON.pretty_generate(result.merge("left" => options.fetch(:left), "right" => options.fetch(:right)))
    options[:output] ? File.write(options.fetch(:output), text) : puts(text)
    result.fetch("status").start_with?("proved") ? 0 : 1
  rescue ArgumentError, KeyError, OptionParser::ParseError, RailsFormal::PolicyExpression::UnsupportedSyntax => error
    warn "prove_policy_expression_equivalence: #{error.message}"
    2
  end
end

exit ProvePolicyExpressionEquivalence.run(ARGV) if $PROGRAM_NAME == __FILE__
