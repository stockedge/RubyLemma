#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/policy_expression_backends"

options = {}
OptionParser.new do |parser|
  parser.banner = "Usage: policy_expression_backends.rb --expr EXPR --domains JSON [--output PATH]\n" \
                  "       policy_expression_backends.rb --smt-equivalence --expr EXPR --right-expr EXPR --types JSON"
  parser.on("--expr EXPR") { |value| options[:expr] = value }
  parser.on("--right-expr EXPR") { |value| options[:right_expr] = value }
  parser.on("--smt-equivalence", "Check unbounded scalar equivalence instead of finite rows") { options[:smt_equivalence] = true }
  parser.on("--types JSON") { |value| options[:types] = JSON.parse(value) }
  parser.on("--types-file PATH") { |value| options[:types] = JSON.parse(File.read(value, encoding: "utf-8")) }
  parser.on("--domains JSON") { |value| options[:domains] = JSON.parse(value) }
  parser.on("--variables a,b") { |value| options[:variables] = value.split(",").map(&:strip) }
  parser.on("--quint BIN") { |value| options[:quint] = value }
  parser.on("--z3 BIN") { |value| options[:z3] = value }
  parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
end.parse!
raise OptionParser::MissingArgument, "--expr is required" unless options[:expr]

report = if options[:smt_equivalence]
  raise OptionParser::MissingArgument, "--right-expr is required for --smt-equivalence" unless options[:right_expr]
  raise OptionParser::MissingArgument, "--types is required for --smt-equivalence" unless options[:types]

  RailsFormal::PolicyExpressionBackends.smt_equivalence(
    options.fetch(:expr), options.fetch(:right_expr), types: options.fetch(:types),
    executable: options[:z3] || ENV["Z3_BIN"] || "z3"
  )
else
  raise OptionParser::MissingArgument, "--domains is required for finite-row validation" unless options[:domains]

  variables = options[:variables] || options.fetch(:domains).keys
  RailsFormal::PolicyExpressionBackends.validate(
    options.fetch(:expr), variables: variables, domains: options.fetch(:domains),
    quint_executable: options[:quint], z3_executable: options[:z3]
  )
end
if options[:output]
  File.write(options[:output], JSON.pretty_generate(report) + "\n")
else
  puts JSON.pretty_generate(report)
end
ok = if options[:smt_equivalence]
  report.fetch("status") == "equivalent_over_unbounded_scalar_theory"
else
  report.fetch("status") == "translation_validated"
end
exit(ok ? 0 : 1)
