#!/usr/bin/env ruby
# frozen_string_literal: true

require "fileutils"
require "json"
require "optparse"
require_relative "../lib/rails_formal/gap_47_independent_audit"

root = File.expand_path("..", __dir__)
options = {
  data_dir: File.join(root, "external_evaluations", "oss_5apps_100defects"),
  adjudications: File.join(root, "external_evaluations", "oss_5apps_100defects", "adjudications", "pr234_deepseek_adjudications.json"),
  pr233: File.join(root, "external_evaluations", "oss_5apps_100defects", "runs", "pr233_ai_review.json"),
  input_script: File.join(root, "tools", "run_gap47_workers_ai_review.rb"),
  output: File.join(root, "external_evaluations", "oss_5apps_100defects", "independent_audit_v2.json")
}

OptionParser.new do |opts|
  opts.banner = "Usage: ruby tools/gap_47_independent_audit.rb [options]"
  opts.on("--data-dir DIR") { |v| options[:data_dir] = File.expand_path(v) }
  opts.on("--adjudications PATH") { |v| options[:adjudications] = File.expand_path(v) }
  opts.on("--pr233 PATH") { |v| options[:pr233] = File.expand_path(v) }
  opts.on("--input-script PATH") { |v| options[:input_script] = File.expand_path(v) }
  opts.on("--output PATH") { |v| options[:output] = File.expand_path(v) }
end.parse!

report = RailsFormal::Gap47IndependentAudit.audit_saved_pr234(
  data_dir: options[:data_dir],
  adjudications_path: options[:adjudications],
  pr233_path: options[:pr233],
  input_script_path: options[:input_script]
)
FileUtils.mkdir_p(File.dirname(options[:output]))
File.write(options[:output], "#{JSON.pretty_generate(report)}\n", encoding: "utf-8")

strict = report.dig("scoring", "root_cause_strict")
counts = report.dig("scoring", "counts")
ia = report.dig("benchmark_validity_audit", "input_generation_audit")
puts "INDEPENDENT_AUDIT=#{options[:output]} STRICT_TP=#{strict['confirmed_root_cause_tp']} UNREVIEWED=#{counts['unreviewed']} MISMATCH=#{counts['adjudication_mismatch']} INPUT_AUDIT=#{ia['status']} SAFE=#{ia['safe_confirmed']}"
