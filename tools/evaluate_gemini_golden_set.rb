#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/golden_set_evaluator"

options = {
  root: File.expand_path("..", __dir__),
  dataset: "test/fixtures/golden_sets/hypothesis_golden_set.json",
  provider: "gemini",
  location: ENV.fetch("GOOGLE_CLOUD_LOCATION", "global"),
  model: ENV.fetch("GEMINI_MODEL", RailsFormal::GeminiHypothesisProvider::DEFAULT_MODEL),
  repeats: 1,
  verify_formalizations: true
}

OptionParser.new do |opts|
  opts.banner = "Usage: ruby tools/evaluate_gemini_golden_set.rb [options]"
  opts.on("--root PATH") { |v| options[:root] = File.expand_path(v) }
  opts.on("--dataset PATH") { |v| options[:dataset] = v }
  opts.on("--provider NAME", "gemini or mock") { |v| options[:provider] = v }
  opts.on("--project ID", "Google Cloud project (default ENV[GOOGLE_CLOUD_PROJECT])") { |v| options[:project] = v }
  opts.on("--location NAME") { |v| options[:location] = v }
  opts.on("--model NAME") { |v| options[:model] = v }
  opts.on("--repeats N", Integer) { |v| options[:repeats] = v }
  opts.on("--[no-]verify-formalizations") { |v| options[:verify_formalizations] = v }
  opts.on("--output-json PATH") { |v| options[:output_json] = v }
  opts.on("--output-md PATH") { |v| options[:output_md] = v }
end.parse!

evaluator = RailsFormal::GoldenSetEvaluator.new(
  root: options.fetch(:root),
  provider_mode: options.fetch(:provider),
  project: options[:project] || ENV["GOOGLE_CLOUD_PROJECT"],
  location: options.fetch(:location),
  model: options.fetch(:model),
  repeats: options.fetch(:repeats),
  verify_formalizations: options.fetch(:verify_formalizations)
)

report = evaluator.evaluate(options.fetch(:dataset))

if options[:output_json]
  out_json = File.expand_path(options.fetch(:output_json), options.fetch(:root))
  RailsFormal::Governance.write_json(out_json, report)
end

if options[:output_md]
  out_md = File.expand_path(options.fetch(:output_md), options.fetch(:root))
  FileUtils.mkdir_p(File.dirname(out_md))
  File.write(out_md, RailsFormal::GoldenSetEvaluator.render_markdown(report))
end

puts JSON.pretty_generate(report.fetch("summary"))
