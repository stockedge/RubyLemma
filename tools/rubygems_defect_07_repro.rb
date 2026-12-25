#!/usr/bin/env ruby
# frozen_string_literal: true

require "fileutils"
require "json"
require "optparse"
require_relative "../lib/rails_formal/rubygems_defect_07_repro"

options = {
  output: File.expand_path("../external_evaluations/phase1_repro/rubygems_org_defect_07/evidence.json", __dir__)
}

OptionParser.new do |opts|
  opts.banner = "Usage: ruby tools/rubygems_defect_07_repro.rb [--output PATH]"
  opts.on("--output PATH", "Output evidence JSON path") { |v| options[:output] = File.expand_path(v) }
end.parse!

root = File.expand_path("..", __dir__)
ev = RailsFormal::RubygemsDefect07Repro.execute_and_build_evidence(repo_root: root)
FileUtils.mkdir_p(File.dirname(options[:output]))
File.write(options[:output], "#{JSON.pretty_generate(ev)}\n", encoding: "utf-8")

puts "REPRO=#{options[:output]} STATUS=#{ev['classification']} MIN_CE=#{JSON.generate(ev.dig('minimal_counterexample', 'minimized_input'))} REG_BEFORE_PASS=#{ev.dig('generated_regression_verification', 'before_run', 'passed')} REG_AFTER_PASS=#{ev.dig('generated_regression_verification', 'after_run', 'passed')}"
exit(ev["reproduced_before_and_resolved_after"] ? 0 : 1)
