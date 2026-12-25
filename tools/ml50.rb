#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/ml50"

ROOT = File.expand_path("..", __dir__)
options = {
  root: ROOT,
  write: false,
  json: nil,
  strict: false,
  quickstart: true,
  allow_stale: false
}

command = ARGV.shift
parser = OptionParser.new do |opts|
  opts.banner = <<~BANNER
    Usage: ruby tools/ml50.rb COMMAND [options]

    Commands:
      validate   Validate the snapshot, claims, observations, and generated files
      check      Same as validate; fails on stale generated matrix/dashboard
      list       Print the fixed language list and observed toolchain state
      diff       Compare the provisional target with the December observation without applying changes
      matrix     Print or write the evidence-backed capability matrix
      dashboard  Print or write the public capability dashboard
      probe      Probe toolchains and run declared native quickstarts
  BANNER
  opts.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
  opts.on("--write") { options[:write] = true }
  opts.on("--json PATH") { |value| options[:json] = File.expand_path(value) }
  opts.on("--strict") { options[:strict] = true }
  opts.on("--no-quickstart") { options[:quickstart] = false }
  opts.on("--allow-stale") { options[:allow_stale] = true }
  opts.on("-h", "--help") do
    puts opts
    exit 0
  end
end

begin
  parser.parse!
rescue OptionParser::ParseError => error
  warn "ml50: #{error.message}"
  warn parser
  exit 2
end

unless %w[validate check list diff matrix dashboard probe].include?(command)
  warn "ml50: expected a command: validate, check, list, diff, matrix, dashboard, or probe"
  warn parser
  exit 2
end

def emit_json(document, path)
  if path
    RailsFormal::ML50.write_json(path, document)
    puts "ml50: wrote JSON to #{path}"
  else
    puts JSON.pretty_generate(document)
  end
end

def print_list(bundle)
  snapshot = bundle.fetch("snapshot")
  matrix = bundle.fetch("matrix")
  by_id = matrix.fetch("languages").to_h { |row| [row.fetch("ml50_id"), row] }
  puts "Rank  ML50 ID    Language                    Issue  Toolchain                    Observed          Quickstart"
  snapshot.fetch("languages").sort_by { |language| language.fetch("tiobe_rank") }.each do |language|
    row = by_id.fetch(language.fetch("ml50_id"))
    puts format(
      "%4d  %-10s  %-26s  #%-4d  %-28s  %-16s  %s",
      language.fetch("tiobe_rank"),
      language.fetch("ml50_id"),
      language.fetch("tiobe_name"),
      language.fetch("issue"),
      row.dig("toolchain", "name"),
      row.dig("toolchain", "observed_version") || row.dig("toolchain", "observation_status"),
      row.dig("toolchain", "quickstart")
    )
  end
  summary = matrix.fetch("summary")
  puts
  puts "Languages: #{summary.fetch('languages')}; capability cells: #{summary.fetch('capability_cells')}; " \
       "successful: #{summary.fetch('success_cells')}; non-success: #{summary.fetch('non_success_cells')}"
  puts "Toolchains: #{summary.fetch('toolchains').inspect}; quickstarts: #{summary.fetch('quickstarts').inspect}"
end

def print_matrix(matrix)
  puts "Rank  Language                    Direction         Feature                    Evidence kind  Success"
  matrix.fetch("languages").each do |row|
    row.fetch("capabilities").each do |cell|
      puts format(
        "%4d  %-26s  %-16s  %-26s  %-13s  %s",
        row.fetch("tiobe_rank"),
        row.fetch("tiobe_name"),
        cell.fetch("direction"),
        cell.fetch("feature"),
        cell.fetch("evidence_kind"),
        cell.fetch("success")
      )
    end
  end
  summary = matrix.fetch("summary")
  puts
  puts "Capability cells: #{summary.fetch('capability_cells')}; successful: #{summary.fetch('success_cells')}; " \
       "non-success: #{summary.fetch('non_success_cells')}"
end

begin
  case command
  when "diff"
    emit_json(RailsFormal::ML50.target_diff(root: options.fetch(:root)), options[:json])
  when "validate", "check"
    bundle = RailsFormal::ML50.validate!(
      root: options.fetch(:root),
      require_generated: command == "check" || !options.fetch(:allow_stale)
    )
    summary = bundle.dig("matrix", "summary")
    puts "ml50: valid snapshot=#{bundle.dig('snapshot', 'snapshot_id')} " \
         "status=#{bundle.dig('snapshot', 'status')} languages=#{summary.fetch('languages')} " \
         "capability_cells=#{summary.fetch('capability_cells')} success=#{summary.fetch('success_cells')} " \
         "blocked_or_unknown=#{summary.fetch('non_success_cells')}"
    emit_json(bundle.dig("matrix", "summary"), options[:json]) if options[:json]
  when "list"
    bundle = RailsFormal::ML50.validate!(root: options.fetch(:root), require_generated: false)
    if options[:json]
      emit_json(bundle.fetch("matrix"), options[:json])
    else
      print_list(bundle)
    end
  when "matrix"
    bundle = RailsFormal::ML50.validate!(root: options.fetch(:root), require_generated: false)
    matrix = bundle.fetch("matrix")
    if options[:write]
      RailsFormal::ML50.write_json(File.join(options.fetch(:root), "rails_formal/ml50/capability_matrix.json"), matrix)
      puts "ml50: wrote rails_formal/ml50/capability_matrix.json"
    end
    if options[:json]
      emit_json(matrix, options[:json])
    elsif !options[:write]
      print_matrix(matrix)
    end
  when "dashboard"
    bundle = RailsFormal::ML50.validate!(root: options.fetch(:root), require_generated: false)
    markdown = RailsFormal::ML50.render_dashboard(
      snapshot: bundle.fetch("snapshot"),
      capabilities: bundle.fetch("capabilities"),
      observations: bundle.fetch("observations"),
      matrix: bundle.fetch("matrix"),
      december: bundle.fetch("december")
    )
    if options[:write]
      path = File.join(options.fetch(:root), "rails_formal/ml50/CAPABILITY_DASHBOARD.md")
      File.write(path, markdown, encoding: "utf-8")
      puts "ml50: wrote rails_formal/ml50/CAPABILITY_DASHBOARD.md"
    end
    if options[:json]
      emit_json(
        {
          "snapshot" => bundle.dig("snapshot", "snapshot_id"),
          "status" => bundle.dig("snapshot", "status"),
          "observed_month" => bundle.dig("snapshot", "source", "observed_month"),
          "summary" => bundle.dig("matrix", "summary"),
          "december_observation" => {
            "observed_month" => bundle.dig("december", "observed_month"),
            "status" => bundle.dig("december", "status"),
            "applied" => bundle.dig("december", "applied"),
            "diff_vs_provisional" => bundle.dig("december", "diff_vs_provisional")
          }
        },
        options[:json]
      )
    elsif !options[:write]
      puts markdown
    end
  when "probe"
    snapshot = RailsFormal::ML50.load_snapshot(root: options.fetch(:root))
    RailsFormal::ML50.validate_snapshot!(snapshot, root: options.fetch(:root))
    observations = RailsFormal::ML50.probe_toolchains(
      snapshot,
      root: options.fetch(:root),
      run_quickstarts: options.fetch(:quickstart)
    )
    RailsFormal::ML50.validate_observations!(observations, snapshot: snapshot, root: options.fetch(:root))
    if options[:write]
      RailsFormal::ML50.write_json(
        File.join(options.fetch(:root), "rails_formal/ml50/toolchain_observations.json"),
        observations
      )
      puts "ml50: wrote rails_formal/ml50/toolchain_observations.json"
    end

    entries = observations.fetch("languages")
    available = entries.count { |entry| entry.fetch("status") == "available" }
    mismatch = entries.count { |entry| entry.fetch("status") == "version_mismatch" }
    blocked = entries.count { |entry| entry.fetch("status") == "blocked" }
    quickstarts = entries.group_by { |entry| entry.dig("quickstart", "status") }
    puts "ml50: probe available=#{available} version_mismatch=#{mismatch} blocked=#{blocked}"
    puts "ml50: quickstarts #{quickstarts.transform_values(&:length).inspect}"
    entries.reject { |entry| entry.dig("quickstart", "status") == "passed" }.each do |entry|
      puts "  blocked: #{entry.fetch('ml50_id')} #{entry.fetch('toolchain')} status=#{entry.fetch('status')} " \
           "quickstart=#{entry.dig('quickstart', 'status')} reason=#{entry.dig('quickstart', 'reason') || entry['reason']}"
    end
    if options[:strict] && entries.any? { |entry| entry.dig("quickstart", "status") != "passed" }
      warn "ml50: strict probe failed: at least one language has no passing native quickstart"
      exit 1
    end
  end
rescue RailsFormal::ML50::InvalidCatalog => error
  warn "ml50: invalid: #{error.message}"
  exit 1
end
