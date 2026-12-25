#!/usr/bin/env ruby
# frozen_string_literal: true

require "fileutils"
require "json"
require "optparse"
require_relative "../lib/rails_formal/lobsters_defect_12_repro"

options = {
  output: File.expand_path("../external_evaluations/phase1_repro/lobsters_defect_12/evidence.json", __dir__)
}

OptionParser.new do |opts|
  opts.banner = "Usage: ruby tools/lobsters_defect_12_repro.rb [--output PATH]"
  opts.on("--output PATH", "Output evidence JSON path") { |v| options[:output] = File.expand_path(v) }
end.parse!

root = File.expand_path("..", __dir__)
ev = RailsFormal::LobstersDefect12Repro.execute_and_build_evidence(repo_root: root)
FileUtils.mkdir_p(File.dirname(options[:output]))
File.write(options[:output], "#{JSON.pretty_generate(ev)}\n", encoding: "utf-8")

puts "REPRO=#{options[:output]} STATUS=#{ev['classification']} BEFORE_VIOLATIONS=#{ev.dig('before_fix', 'violation_count')} AFTER_VIOLATIONS=#{ev.dig('after_fix', 'violation_count')} MIN_CE=#{JSON.generate(ev['minimal_counterexample'])}"
exit(ev["reproduced_before_and_resolved_after"] ? 0 : 1)
