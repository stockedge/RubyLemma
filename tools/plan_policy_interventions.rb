#!/usr/bin/env ruby
# frozen_string_literal: true

# 事実表と式から、1 ノブだけ変える介入実験の計画を作る（実行は実アプリ側の spec が行う）。
#
#   plan_policy_interventions.rb --catalog knob_catalog.json --facts-dir facts/ --output plan.json
#
# facts-dir には policy_observations_to_quint.rb facts の出力（<Policy>__<predicate>.json）を置く。
require "json"
require "optparse"
require_relative "../lib/rails_formal/policy_intervention_plan"

module PlanPolicyInterventions
  module_function

  def load_facts_directory(directory)
    paths = Dir.glob(File.join(directory, "*.json")).sort
    raise ArgumentError, "no facts files in #{directory}" if paths.empty?

    paths.to_h do |path|
      facts = JSON.parse(File.read(path))
      ["#{facts.fetch('policy')}##{facts.fetch('predicate')}", facts]
    end
  end

  def run(argv)
    options = {}
    OptionParser.new do |parser|
      parser.on("--catalog PATH") { |value| options[:catalog] = value }
      parser.on("--facts-dir PATH") { |value| options[:facts_dir] = value }
      parser.on("--output PATH") { |value| options[:output] = value }
    end.parse!(argv)
    catalog = RailsFormal::PolicyInterventionCatalog.load(options.fetch(:catalog))
    plan = RailsFormal::PolicyInterventionPlan.build(catalog:, facts_by_predicate: load_facts_directory(options.fetch(:facts_dir)))
    File.write(options.fetch(:output), JSON.pretty_generate(plan))
    puts "scenarios=#{plan['scenarios'].length} interventions=#{plan['scenarios'].sum { _1['interventions'].length }} " \
         "inapplicable=#{plan['scenarios'].sum { _1['inapplicable_interventions'].length }} predicates=#{plan['predicates'].length}"
    0
  rescue ArgumentError, KeyError, OptionParser::ParseError, RailsFormal::PolicyInterventionCatalog::Error, RailsFormal::PolicyInterventionPlan::Error => error
    warn "plan_policy_interventions: #{error.message}"
    2
  end
end

exit PlanPolicyInterventions.run(ARGV) if $PROGRAM_NAME == __FILE__
