#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/semantic_diff"

def replay_payload(replay)
  return nil if replay.nil?

  replay.is_a?(Hash) && replay["replay"].is_a?(Hash) ? replay.fetch("replay") : replay
end

options = { smt: false }
OptionParser.new do |parser|
  parser.banner = <<~USAGE
    Usage: semantic_diff.rb [--old-expr EXPR --new-expr EXPR --domains JSON [--smt] |
                            --old-model PATH --new-model PATH |
                            --old-document PATH --new-document PATH --domains JSON [--pr-report] |
                            --base-checkout PATH --head-checkout PATH --contract REL_PATH [--domains JSON] [--pr-report]]
                           [--dependencies PATH] [--old-assumptions PATH --new-assumptions PATH]
                           [--replay PATH] [--source-spans PATH] [--rails-witness PATH]
                           [--allowed-spec-change PATH] [--unverified-scope PATH]
                           [--base REF] [--head REF] [--required-smt]
                           [--required-quint] [--quint-status STATUS]
                           [--required-source-spans] [--required-rails-witness]
                           [--output PATH] [--markdown PATH]
  USAGE
  parser.on("--old-expr EXPR") { |value| options[:old_expr] = value }
  parser.on("--new-expr EXPR") { |value| options[:new_expr] = value }
  parser.on("--domains JSON") { |value| options[:domains] = JSON.parse(value) }
  parser.on("--domains-file PATH") do |value|
    document = JSON.parse(File.read(value, encoding: "utf-8"))
    options[:domains] = document.is_a?(Hash) && document["domains"].is_a?(Hash) ? document.fetch("domains") : document
  end
  parser.on("--old-model PATH") { |value| options[:old_model] = JSON.parse(File.read(value, encoding: "utf-8")) }
  parser.on("--new-model PATH") { |value| options[:new_model] = JSON.parse(File.read(value, encoding: "utf-8")) }
  parser.on("--old-document PATH") { |value| options[:old_document] = JSON.parse(File.read(value, encoding: "utf-8")) }
  parser.on("--new-document PATH") { |value| options[:new_document] = JSON.parse(File.read(value, encoding: "utf-8")) }
  parser.on("--base-checkout PATH", "--base-root PATH", "--old-checkout PATH",
            "--base-worktree PATH", "--base-dir PATH",
            "Checkout root containing the base contract") { |value| options[:base_checkout] = value }
  parser.on("--head-checkout PATH", "--head-root PATH", "--new-checkout PATH",
            "--head-worktree PATH", "--head-dir PATH",
            "Checkout root containing the head contract") { |value| options[:head_checkout] = value }
  parser.on("--contract REL_PATH", "--contract-path REL_PATH", "--contract-file REL_PATH",
            "Contract path relative to both checkout roots") { |value| options[:contract_path] = value }
  parser.on("--smt", "Ask for an SMT check in addition to finite evaluation") { options[:smt] = true }
  parser.on("--required-smt", "Require the SMT check to complete before a safe merge recommendation") { options[:required_smt] = true }
  parser.on("--required-quint", "Require a Quint check status before a safe merge recommendation") { options[:required_quint] = true }
  parser.on("--quint-status STATUS", "Status of the required Quint check (verified/executed/consistent or not_run)") { |value| options[:quint_status] = value }
  parser.on("--required-source-spans", "Require resolved old/new source spans before a safe merge recommendation") { options[:required_source_spans] = true }
  parser.on("--required-rails-witness", "Require a verified real Rails witness before a safe merge recommendation") { options[:required_rails_witness] = true }
  parser.on("--pr-report", "Produce the PR review report instead of a bare diff") { options[:pr_report] = true }
  parser.on("--dependencies PATH") { |value| options[:dependencies] = JSON.parse(File.read(value, encoding: "utf-8")) }
  parser.on("--old-assumptions PATH") { |value| options[:old_assumptions] = JSON.parse(File.read(value, encoding: "utf-8")) }
  parser.on("--new-assumptions PATH") { |value| options[:new_assumptions] = JSON.parse(File.read(value, encoding: "utf-8")) }
  parser.on("--source-spans PATH") { |value| options[:source_spans] = JSON.parse(File.read(value, encoding: "utf-8")) }
  parser.on("--rails-witness PATH") { |value| options[:rails_witness] = JSON.parse(File.read(value, encoding: "utf-8")) }
  parser.on("--allowed-spec-change PATH") { |value| options[:allowed_spec_change] = JSON.parse(File.read(value, encoding: "utf-8")) }
  parser.on("--unverified-scope PATH") { |value| options[:unverified_scope] = JSON.parse(File.read(value, encoding: "utf-8")) }
  parser.on("--replay PATH") do |value|
    options[:replay] = JSON.parse(File.read(value, encoding: "utf-8"))
    options[:domains] ||= options[:replay]["domains"]
    options[:dependencies] ||= options[:replay]["dependencies"]
    options[:old_assumptions] ||= options[:replay].dig("assumptions", "old")
    options[:new_assumptions] ||= options[:replay].dig("assumptions", "new")
    options[:source_spans] ||= options[:replay]["source_spans"]
    options[:rails_witness] ||= options[:replay]["rails_witness"]
    options[:allowed_spec_change] ||= options[:replay]["allowed_spec_change"]
    options[:unverified_scope] ||= options[:replay]["unverified_scope"]
  end
  parser.on("--base REF") { |value| options[:base] = value }
  parser.on("--head REF") { |value| options[:head] = value }
  parser.on("--output PATH") { |value| options[:output] = value }
  parser.on("--markdown PATH") { |value| options[:markdown] = value }
end.parse!

domains = options[:domains] || {}
checkout_mode = options[:contract_path] || options[:base_checkout] || options[:head_checkout]
report = if checkout_mode
  base_used_as_root = false
  head_used_as_root = false
  if options[:base_checkout].nil? && options[:base] && File.directory?(options[:base])
    options[:base_checkout] = options[:base]
    base_used_as_root = true
  end
  if options[:head_checkout].nil? && options[:head] && File.directory?(options[:head])
    options[:head_checkout] = options[:head]
    head_used_as_root = true
  end
  raise OptionParser::MissingArgument, "--base-checkout is required" unless options[:base_checkout]
  raise OptionParser::MissingArgument, "--head-checkout is required" unless options[:head_checkout]
  raise OptionParser::MissingArgument, "--contract is required" unless options[:contract_path]
  if options[:old_document] || options[:new_document] || options[:old_expr] || options[:new_expr] ||
     options[:old_model] || options[:new_model]
    raise OptionParser::InvalidOption, "checkout comparison cannot be combined with inline documents, expressions, or models"
  end

  RailsFormal::SemanticDiff.checkouts(
    base_checkout: options.fetch(:base_checkout), head_checkout: options.fetch(:head_checkout),
    contract_path: options.fetch(:contract_path), domains: domains, smt: options[:smt],
    pr_report: options[:pr_report] == true,
    dependencies: Array(options[:dependencies]), replay: replay_payload(options[:replay]),
    assumptions: { "old" => Array(options[:old_assumptions]), "new" => Array(options[:new_assumptions]) },
    base: base_used_as_root ? nil : options[:base],
    head: head_used_as_root ? nil : options[:head],
    source_spans: options[:source_spans], rails_witness: options[:rails_witness],
    allowed_spec_change: options[:allowed_spec_change],
    unverified_scope: Array(options[:unverified_scope]),
    required_checks: {
      "smt" => options[:required_smt] == true,
      "quint" => options[:required_quint] == true,
      "quint_status" => options[:quint_status],
      "source_spans" => options[:required_source_spans] == true,
      "rails_witness" => options[:required_rails_witness] == true
    }.compact
  )
elsif options[:old_document] && options[:new_document]
  if options[:pr_report]
    RailsFormal::SemanticDiff.pr_report(
      options.fetch(:old_document), options.fetch(:new_document), domains: domains,
      dependencies: Array(options[:dependencies]), replay: replay_payload(options[:replay]),
      assumptions: { "old" => Array(options[:old_assumptions]), "new" => Array(options[:new_assumptions]) },
      base: options[:base], head: options[:head], smt: options[:smt],
      source_spans: options[:source_spans], rails_witness: options[:rails_witness],
      allowed_spec_change: options[:allowed_spec_change],
      unverified_scope: Array(options[:unverified_scope]),
      required_checks: {
        "smt" => options[:required_smt] == true,
        "quint" => options[:required_quint] == true,
        "quint_status" => options[:quint_status],
        "source_spans" => options[:required_source_spans] == true,
        "rails_witness" => options[:required_rails_witness] == true
      }.compact
    )
  else
    RailsFormal::SemanticDiff.documents(options.fetch(:old_document), options.fetch(:new_document), domains: domains)
  end
elsif options[:old_expr] && options[:new_expr]
  raise OptionParser::MissingArgument, "--domains is required for expression diff" unless options[:domains]

  RailsFormal::SemanticDiff.expressions(old_source: options.fetch(:old_expr), new_source: options.fetch(:new_expr),
                                        domains: domains, smt: options[:smt])
elsif options[:old_model] && options[:new_model]
  RailsFormal::SemanticDiff.models(options.fetch(:old_model), options.fetch(:new_model))
else
  raise OptionParser::MissingArgument, "provide documents, expressions, or models"
end

if options[:output]
  File.write(options[:output], JSON.pretty_generate(report) + "\n")
else
  puts JSON.pretty_generate(report)
end
File.write(options[:markdown], RailsFormal::SemanticDiff.to_markdown(report) + "\n") if options[:markdown]
status = report.fetch("status")
failing = %w[incomparable incomplete blocked_incomparable blocked_incomplete review_required_unverified_dependencies
             review_required_model_only review_required_replayed_differences review_required_unverified_smt
             review_required_assumption_changes]
contract_changed = report.dig("scope", "comparison_contract_changed") == true ||
                   report.dig("model_diff", "scope", "comparison_contract_changed") == true
exit(failing.include?(status) || contract_changed ? 3 : 0)
