#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/evidence_audit"

command = ARGV.shift
options = {}
OptionParser.new do |parser|
  parser.banner = "Usage: evidence_audit.rb {matcher|evidence|observation|expectation|isolation|anonymization} [--input PATH] [--output PATH] [--root PATH] [--require-source-class CLASS]"
  parser.on("--input PATH") { |value| options[:input] = File.expand_path(value) }
  parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
  parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
  parser.on("--require-source-class CLASS", Array) { |value| options[:required_source_classes] = value }
end.parse!
raise OptionParser::MissingArgument, "--input is required" unless options[:input]

document = JSON.parse(File.read(options[:input], encoding: "utf-8")) if options[:input].end_with?(".json")
report = case command
when "matcher"
  RailsFormal::EvidenceAudit.matcher_audit(options.fetch(:input))
when "evidence"
  RailsFormal::EvidenceAudit.audit_evidence(
    document, root: options.fetch(:root, Dir.pwd),
    required_source_classes: options.fetch(:required_source_classes, [])
  )
when "observation"
  RailsFormal::EvidenceAudit.observation_isolation(document)
when "expectation"
  RailsFormal::EvidenceAudit.expectation_independence_audit(document)
when "isolation"
  RailsFormal::EvidenceAudit.evaluation_isolation(document)
when "anonymization"
  RailsFormal::EvidenceAudit.anonymization_audit(document)
else
  warn "Usage: evidence_audit.rb {matcher|evidence|observation|expectation|isolation|anonymization} [--input PATH] [--output PATH]"
  exit 2
end
if options[:output]
  File.write(options[:output], JSON.pretty_generate(report) + "\n")
else
  puts JSON.pretty_generate(report)
end
passing = %w[valid fully_supported isolated preserved].include?(report.fetch("status"))
exit(passing ? 0 : 1)
