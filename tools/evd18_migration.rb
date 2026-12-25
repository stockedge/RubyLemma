#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/evd18_migration"
require_relative "../lib/rails_formal/evd18_ledger_sync"
require_relative "../lib/rails_formal/evd18_release_eval"

module Evd18MigrationCLI
  M = RailsFormal::Evd18Migration
  L = RailsFormal::Evd18LedgerSync
  E = RailsFormal::Evd18ReleaseEval
  ROOT = File.expand_path("..", __dir__)

  module_function

  def run(argv)
    opts = { target_sha: nil, out_dir: nil, log_dir: nil, subset: nil, double_clean: false }
    parser = OptionParser.new do |o|
      o.banner = "Usage: evd18_migration.rb (inventory|migrate) [--target-sha SHA] [--out-dir DIR] [--log-dir DIR] [--subset id1,id2] [--double-clean]"
      o.on("--target-sha SHA") { |v| opts[:target_sha] = v }
      o.on("--out-dir DIR") { |v| opts[:out_dir] = v }
      o.on("--log-dir DIR") { |v| opts[:log_dir] = v }
      o.on("--subset LIST") { |v| opts[:subset] = v.split(",") }
      o.on("--double-clean") { opts[:double_clean] = true }
      o.on("-h", "--help") { puts o; return 0 }
    end
    parser.parse!(argv)
    mode = argv.shift
    raise OptionParser::MissingArgument, "mode (inventory|migrate) required" unless mode

    case mode
    when "inventory"
      inv = M.inventory_legacy(repo_root: ROOT)
      puts "#{JSON.pretty_generate(inv)}\n"
      inv["reconciled"] ? 0 : 1
    when "migrate"
      sha = opts[:target_sha] || `git rev-parse HEAD`.strip
      out_dir = opts[:out_dir] || File.join(ROOT, "rails_formal/evidence/evd18_regenerated")
      log_dir = opts[:log_dir] || File.join(out_dir, "logs")

      inv = M.inventory_legacy(repo_root: ROOT)
      run1 = M.regenerate_in_clean_checkout(
        repo_root: ROOT, target_sha: sha, output_dir: out_dir, log_dir: log_dir,
        environment_label: "clean_checkout_1", subset_ids: opts[:subset]
      )
      cross = nil
      if opts[:double_clean]
        Dir.mktmpdir("evd18-second-") do |tmp2|
          run2 = M.regenerate_in_clean_checkout(
            repo_root: ROOT, target_sha: sha,
            output_dir: File.join(tmp2, "out"), log_dir: File.join(tmp2, "logs"),
            environment_label: "clean_checkout_2", subset_ids: opts[:subset]
          )
          cross = M.compare_clean_runs(run1, run2)
        end
      end

      entries_for_sync = run1["results"].map do |r|
        art = JSON.parse(File.read(r["artifact_path"], encoding: "utf-8"))
        {
          "id" => r["id"], "issue_id" => r["issue_id"], "origin" => art["origin"],
          "run_id" => r["run_id"], "runner_status" => r["runner_status"],
          "consistency_status" => r["consistency_status"],
          "unit_tests_passed" => r["unit_tests_passed"],
          "unmet_external_requirements" => r["unmet_external_requirements"],
          "independent_review_status" => art.dig("independent_review", "status"),
          "input_hashes" => art["input_artifact_hashes"]
        }
      end
      ledger = L.sync(ledger: {}, migration_entries: entries_for_sync, github_issues: [], target_sha: sha)
      release = E.evaluate(migration_entries: entries_for_sync)

      summary = {
        "schema_version" => 1,
        "kind" => "rails_formal_evd18_migration_report",
        "issue_id" => 226,
        "target_sha" => sha,
        "audit_sha" => M::AUDIT_SHA,
        "legacy_inventory" => inv,
        "clean_regeneration" => run1,
        "cross_checkout_comparison" => cross,
        "ledger_sync" => ledger,
        "release_evaluation" => release
      }
      report_path = File.join(out_dir, "migration_report.json")
      File.write(report_path, "#{JSON.pretty_generate(summary)}\n", encoding: "utf-8")
      puts "MIGRATION_REPORT=#{report_path} COUNT=#{run1['count']} ALL_DET_MATCH=#{cross ? cross['all_deterministic_matched'] : 'n/a'}"
      0
    else
      raise OptionParser::InvalidArgument, "unknown mode #{mode.inspect}"
    end
  end
end

exit Evd18MigrationCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
