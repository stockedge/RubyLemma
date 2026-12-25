#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "time"

output = File.expand_path(ARGV.fetch(0))
started_epoch = Integer(ARGV.fetch(1))
exit_status = Integer(ARGV.fetch(2))
root = File.expand_path("..", __dir__)
started_at = Time.at(started_epoch).utc
now = Time.now.utc
budget = Integer(ENV.fetch("RAILS_FORMAL_PIPELINE_BUDGET_SECONDS", "5400"))
elapsed = now.to_i - started_epoch

def version(command, chdir: nil)
  options = chdir ? { chdir: chdir } : {}
  Open3.capture2(*command, **options).first.strip
rescue StandardError
  "unknown"
end

artifacts = Dir.glob(File.join(output, "**", "*")).select { |path| File.file?(path) && !path.end_with?("run_manifest.json") }.sort.map do |path|
  { "path" => path.delete_prefix("#{output}/"), "sha256" => Digest::SHA256.file(path).hexdigest,
    "bytes" => File.size(path) }
end
candidates_path = File.join(output, "candidates.json")
candidates = File.file?(candidates_path) ? JSON.parse(File.read(candidates_path)).fetch("candidates", []) : []
scenario_runs = candidates.filter_map { |item| item["verification"] }
  .select { |item| item["cache_key"] }
  .uniq { |item| item.fetch("cache_key") }
manifest = {
  "schema_version" => 1,
  "status" => exit_status.zero? && elapsed <= budget ? "passed" : (exit_status == 124 ? "unknown" : "failed"),
  "exit_status" => exit_status,
  "started_at" => started_at.iso8601,
  "finished_at" => now.iso8601,
  "duration_seconds" => elapsed,
  "resource_budget" => { "wall_seconds" => budget, "status" => elapsed > budget ? "exceeded" : "within_budget",
                         "peak_memory_bytes" => nil, "peak_memory_reason" => "not collected by the portable local runner" },
  "tools" => { "ruby" => RUBY_VERSION,
                "quint" => version([ENV.fetch("QUINT_BIN", File.join(root, "tools/quint/node_modules/.bin/quint")), "--version"]),
                "lean" => version(["lake", "env", "lean", "--version"], chdir: root),
                "node" => version(["node", "--version"]) },
  "candidate_results" => candidates.map { |item| item.slice("id", "verification") },
  "cache" => { "hit" => scenario_runs.count { |item| item["cache"] == "hit" },
               "miss" => scenario_runs.count { |item| item["cache"] == "miss" } },
  "artifacts" => artifacts
}
File.write(File.join(output, "run_manifest.json"), JSON.pretty_generate(manifest) + "\n")
