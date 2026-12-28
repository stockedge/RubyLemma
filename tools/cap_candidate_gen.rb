#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require_relative "../lib/rails_formal/cap_candidate_gen"

if ARGV.length != 2
  warn "usage: ruby tools/cap_candidate_gen.rb <spec_json> <output_dir>"
  exit 2
end

spec_path, output_dir = ARGV

begin
  spec = JSON.parse(File.read(spec_path, encoding: "UTF-8"))
  report = RailsFormal::CapCandidateGen.run(spec, output_dir: output_dir, spec_path: spec_path)
rescue SystemCallError, JSON::ParserError, ArgumentError => error
  warn "cap_candidate_gen: #{error.message}"
  exit 2
end

STDOUT.write(JSON.generate(report))
STDOUT.write("\n")

if %w[converged_hypothesis ambiguous_with_witness].include?(report["status"]) &&
   report["result"] == "proved"
  exit 0
else
  exit 1
end
