# frozen_string_literal: true

require "optparse"
require_relative "../lib/ml50/examples"

required = []
markdown = nil
OptionParser.new do |opts|
  opts.on("--require IDS", Array) { |ids| required = ids }
  opts.on("--markdown PATH") { |path| markdown = path }
end.parse!
abort "unexpected arguments" unless ARGV.empty?

report = ML50::Examples.new.report
rows = report.fetch("languages")
if markdown
  File.open(markdown, "w") do |io|
    io.puts "# ML50 epic #85", "", "Example passes cover the boundary at 500 only. Each capability still requires independent release evidence.", ""
    io.puts "| ID | Language | Issue | Conditions | Example | Version | Capability counts |",
            "|---|---|---|---:|---|---|---|"
    rows.each do |r|
      example = r.fetch("example")
      counts = r.fetch("capabilities").map { |c| c.fetch("status") }.tally
      io.puts "| #{r['id']} | #{r['language']} | ##{r['issue']} | #{r['conditions'].size} | #{example['status']} | #{example['version']} | #{counts.map { |k,v| "#{k} #{v}" }.join(', ')} |"
    end
    io.puts "", "Shared conditions", ""
    report.fetch("shared_conditions").each { |n, ids| io.puts "- ##{n} #{ids.join(', ')}" }
  end
end
puts JSON.pretty_generate(report)
groups = rows.group_by { |r| r.dig("example", "status") }
missing = required - groups.fetch("passed", []).map { |r| r.fetch("id") }
abort "required examples missing: #{missing.join(', ')}" unless missing.empty?
exit 1 if groups.key?("failed")
