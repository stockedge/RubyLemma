#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require "time"
require_relative "../lib/rails_formal/spec_views"
require_relative "../lib/rails_formal/evidence_graph_verifier"
require_relative "../lib/rails_formal/evidence_graph_query"
require_relative "../lib/rails_formal/verification_portfolio"

ROOT = File.expand_path("..", __dir__)

def read_json(path)
  JSON.parse(File.read(path, encoding: "utf-8"))
end

def write_json(value, path)
  if path
    File.write(path, JSON.pretty_generate(value) + "\n")
  else
    puts JSON.pretty_generate(value)
  end
end

command = ARGV.shift
case command
when "map"
  options = { model: File.join(ROOT, "rails_formal/assurance/spec_model.json"),
              refinement: File.join(ROOT, "rails_example/formal/refinement.json"),
              plan: File.join(ROOT, "rails_formal/assurance/verification_plan.json"),
              root: ROOT }
  OptionParser.new do |parser|
    parser.banner = "Usage: spec_views.rb map [--model PATH] [--refinement PATH] [--plan PATH] [--quint PATH] [--output PATH] [--markdown PATH]"
    parser.on("--model PATH") { |value| options[:model] = File.expand_path(value) }
    parser.on("--refinement PATH") { |value| options[:refinement] = File.expand_path(value) }
    parser.on("--plan PATH") { |value| options[:plan] = File.expand_path(value) }
    parser.on("--quint PATH") { |value| options[:quint] = File.expand_path(value) }
    parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
    parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
    parser.on("--markdown PATH") { |value| options[:markdown] = File.expand_path(value) }
  end.parse!
  plan = RailsFormal::VerificationPortfolio.verification_plan(read_json(options.fetch(:plan)))
  quint = options[:quint] ? RailsFormal::SpecViews::QuintModel.parse(File.read(options.fetch(:quint), encoding: "utf-8"), path: options.fetch(:quint)) : nil
  view = RailsFormal::SpecViews::SpecificationMap.new(
    model: read_json(options.fetch(:model)), refinement: read_json(options.fetch(:refinement)),
    plan: plan, proof_bindings: read_json(options.fetch(:refinement)).fetch("proof_bindings", {}),
    quint: quint, root: options.fetch(:root)
  )
  data = view.to_h
  write_json(data, options[:output])
  File.write(options[:markdown], view.to_markdown + "\n") if options[:markdown]
  puts "spec map: #{data.fetch('states').length} states, #{data.fetch('transitions').length} transitions, #{data.dig('verification', 'unverified_requirements').length} unverified" if options[:output]
  exit(data.fetch("quint") && data.dig("quint", "parse_status") != "parsed" ? 1 : 0)
when "registry"
  options = {}
  OptionParser.new do |parser|
    parser.banner = "Usage: spec_views.rb registry --descriptive PATH --normative PATH [--domains PATH] [--previous-normative PATH] [--smt] [--output PATH] [--markdown PATH]"
    parser.on("--descriptive PATH") { |value| options[:descriptive] = File.expand_path(value) }
    parser.on("--normative PATH") { |value| options[:normative] = File.expand_path(value) }
    parser.on("--domains PATH") { |value| options[:domains] = read_json(File.expand_path(value)) }
    parser.on("--previous-normative PATH") { |value| options[:previous] = read_json(File.expand_path(value)) }
    parser.on("--smt", "Request an SMT check alongside finite evaluation") { options[:smt] = true }
    parser.on("--reviewer-keys PATH", "JSON map of reviewer => key/authority") { |value| options[:reviewer_keys] = read_json(File.expand_path(value)) }
    parser.on("--trusted-reviewers LIST", "Comma-separated authenticated reviewer allowlist") { |value| options[:trusted_reviewers] = value.split(",").map(&:strip) }
    parser.on("--revoked-approval ID", "Revoked approval id") { |value| (options[:revoked] ||= []) << value }
    parser.on("--now ISO8601", "Evaluation time for approval validity") { |value| options[:now] = Time.iso8601(value) }
    parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
    parser.on("--markdown PATH") { |value| options[:markdown] = File.expand_path(value) }
  end.parse!
  raise OptionParser::MissingArgument, "--descriptive is required" unless options[:descriptive]
  raise OptionParser::MissingArgument, "--normative is required" unless options[:normative]

  descriptive_doc = read_json(options.fetch(:descriptive))
  normative_doc = read_json(options.fetch(:normative))
  descriptive_entries = descriptive_doc.is_a?(Hash) ? (descriptive_doc["descriptive"] || Array(descriptive_doc)) : Array(descriptive_doc)
  normative_entries = normative_doc.is_a?(Hash) ? (normative_doc["normative"] || Array(normative_doc)) : Array(normative_doc)
  domains = options[:domains] ||
            (descriptive_doc.is_a?(Hash) && descriptive_doc["domains"]) ||
            (normative_doc.is_a?(Hash) && normative_doc["domains"]) || {}
  previous_entries = if options[:previous]
    previous = options[:previous]
    previous.is_a?(Hash) ? (previous["normative"] || Array(previous)) : Array(previous)
  else
    []
  end
  registry = RailsFormal::SpecViews::SpecificationRegistry.new(
    descriptive: descriptive_entries, normative: normative_entries, domains: domains,
    previous_normative: previous_entries, smt: options.fetch(:smt, true),
    reviewer_keys: options.fetch(:reviewer_keys, {}),
    trusted_reviewers: options.fetch(:trusted_reviewers, []),
    revoked_approval_ids: options.fetch(:revoked, []),
    now: options.fetch(:now, Time.now.utc)
  )
  report = registry.report
  write_json(report, options[:output])
  File.write(options[:markdown], registry.to_markdown + "\n") if options[:markdown]
  exit(report.fetch("status") == "approved" ? 0 : 3)
when "graph"
  options = { root: ROOT,
              resolution: File.join(ROOT, "rails_formal/assurance/resolution.json"),
              catalog: File.join(ROOT, "rails_formal/assurance/issues.json"),
              plan: File.join(ROOT, "rails_formal/assurance/verification_plan.json") }
  OptionParser.new do |parser|
    parser.banner = "Usage: spec_views.rb graph [--root PATH] [--resolution PATH] [--catalog PATH] [--plan PATH] [--provenance PATH] [--output PATH] [--mermaid PATH]"
    parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
    parser.on("--resolution PATH") { |value| options[:resolution] = File.expand_path(value) }
    parser.on("--catalog PATH") { |value| options[:catalog] = File.expand_path(value) }
    parser.on("--plan PATH") { |value| options[:plan] = File.expand_path(value) }
    parser.on("--provenance PATH") { |value| options[:provenance] = File.expand_path(value) }
    parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
    parser.on("--mermaid PATH") { |value| options[:mermaid] = File.expand_path(value) }
  end.parse!
  if options[:provenance]
    graph = RailsFormal::SpecViews::ProvenanceGraph.new(root: options.fetch(:root), provenance: read_json(options.fetch(:provenance)))
    data = graph.to_h
    write_json(data, options[:output])
    File.write(options[:mermaid], graph.to_mermaid + "\n") if options[:mermaid]
    exit(%w[invalid needs_review].include?(data.fetch("status")) ? 1 : 0)
  end
  plan = RailsFormal::VerificationPortfolio.verification_plan(read_json(options.fetch(:plan)))
  graph = RailsFormal::SpecViews::EvidenceGraph.new(
    root: options.fetch(:root), resolution: read_json(options.fetch(:resolution)),
    catalog: read_json(options.fetch(:catalog)), plan: plan
  )
  data = graph.to_h
  write_json(data, options[:output])
  File.write(options[:mermaid], graph.to_mermaid + "\n") if options[:mermaid]
  exit(data.fetch("status") == "invalid" ? 1 : 0)
when "provenance"
  options = { root: ROOT }
  OptionParser.new do |parser|
    parser.banner = "Usage: spec_views.rb provenance --provenance PATH [--root PATH] [--reviewer-keys PATH] [--trusted-reviewers LIST] [--revoked-approval ID] [--now ISO8601] [--expected-commit COMMIT] [--output PATH] [--mermaid PATH] [--trace NODE] [--strict]"
    parser.on("--provenance PATH") { |value| options[:provenance] = File.expand_path(value) }
    parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
    parser.on("--reviewer-keys PATH", "JSON map of reviewer => key/authority") { |value| options[:reviewer_keys] = read_json(File.expand_path(value)) }
    parser.on("--trusted-reviewers LIST", "Comma-separated authenticated reviewer allowlist") { |value| options[:trusted_reviewers] = value.split(",").map(&:strip) }
    parser.on("--revoked-approval ID", "Revoked approval id") { |value| (options[:revoked] ||= []) << value }
    parser.on("--now ISO8601", "Evaluation time for approval validity") { |value| options[:now] = Time.iso8601(value) }
    parser.on("--expected-commit COMMIT", "Target git commit for evidence binding") { |value| options[:expected_commit] = value }
    parser.on("--trace NODE") { |value| options[:trace] = value }
    parser.on("--strict", "Exit nonzero for needs_review as well as invalid") { options[:strict] = true }
    parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
    parser.on("--mermaid PATH") { |value| options[:mermaid] = File.expand_path(value) }
  end.parse!
  raise OptionParser::MissingArgument, "--provenance is required" unless options[:provenance]

  graph = RailsFormal::SpecViews::ProvenanceGraph.new(
    root: options.fetch(:root), provenance: read_json(options.fetch(:provenance)),
    reviewer_keys: options.fetch(:reviewer_keys, {}),
    trusted_reviewers: options.fetch(:trusted_reviewers, []),
    revoked_approval_ids: options.fetch(:revoked, []),
    now: options.fetch(:now, Time.now.utc),
    expected_commit: options[:expected_commit]
  )
  data = options[:trace] ? graph.trace(options.fetch(:trace)) : graph.to_h
  write_json(data, options[:output])
  File.write(options[:mermaid], graph.to_mermaid + "\n") if options[:mermaid]
  exit(data["status"] == "invalid" || (options[:strict] && data["status"] == "needs_review") ? 1 : 0)
when "provenance-verify"
  options = { root: ROOT }
  OptionParser.new do |parser|
    parser.banner = "Usage: spec_views.rb provenance-verify --provenance PATH --graph PATH [--root PATH] [--reviewer-keys PATH] [--trusted-reviewers LIST] [--revoked-approval ID] [--now ISO8601] [--expected-commit COMMIT] [--output PATH]"
    parser.on("--provenance PATH", "Raw provenance input JSON") { |value| options[:provenance] = File.expand_path(value) }
    parser.on("--graph PATH", "Emitted provenance graph JSON") { |value| options[:graph] = File.expand_path(value) }
    parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
    parser.on("--reviewer-keys PATH", "JSON map of reviewer => key/authority") { |value| options[:reviewer_keys] = read_json(File.expand_path(value)) }
    parser.on("--trusted-reviewers LIST", "Comma-separated authenticated reviewer allowlist") { |value| options[:trusted_reviewers] = value.split(",").map(&:strip) }
    parser.on("--revoked-approval ID", "Revoked approval id") { |value| (options[:revoked] ||= []) << value }
    parser.on("--now ISO8601", "Evaluation time for approval validity") { |value| options[:now] = Time.iso8601(value) }
    parser.on("--expected-commit COMMIT", "Target git commit for evidence binding") { |value| options[:expected_commit] = value }
    parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
  end.parse!
  raise OptionParser::MissingArgument, "--provenance is required" unless options[:provenance]
  raise OptionParser::MissingArgument, "--graph is required" unless options[:graph]

  report = RailsFormal::EvidenceGraphVerifier.verify(
    root: options.fetch(:root),
    provenance: read_json(options.fetch(:provenance)),
    graph: read_json(options.fetch(:graph)),
    reviewer_keys: options.fetch(:reviewer_keys, {}),
    trusted_reviewers: options.fetch(:trusted_reviewers, []),
    revoked_approval_ids: options.fetch(:revoked, []),
    now: options.fetch(:now, Time.now.utc),
    expected_commit: options[:expected_commit]
  )
  write_json(report, options[:output])
  exit(report.fetch("status") == "passed" ? 0 : 1)
when "rule-query"
  options = { root: ROOT, changed_paths: [] }
  begin
    OptionParser.new do |parser|
      parser.banner = "Issue #41 RF41.W3 single-rule evidence and change-impact query (#198/#43).\nUsage: spec_views.rb rule-query --provenance PATH --rule ID [--changed-path PATH ...] [--root PATH] [--reviewer-keys PATH] [--trusted-reviewers LIST] [--revoked-approval ID] [--now ISO8601] [--expected-commit COMMIT] [--output PATH] [--markdown PATH]\nExit codes: 0 valid, 1 needs_review/invalid/unknown/ambiguous, 2 input/options error"
      parser.on("--provenance PATH", "Raw v3 provenance input JSON") { |value| options[:provenance] = File.expand_path(value) }
      parser.on("--rule ID", "Business rule id (BR1 or business_rule:BR1)") { |value| options[:rule] = value }
      parser.on("--changed-path PATH", "Repository-relative changed path for impact query (repeatable)") { |value| options[:changed_paths] << value }
      parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
      parser.on("--reviewer-keys PATH", "JSON map of reviewer => key/authority") { |value| options[:reviewer_keys] = read_json(File.expand_path(value)) }
      parser.on("--trusted-reviewers LIST", "Comma-separated authenticated reviewer allowlist") { |value| options[:trusted_reviewers] = value.split(",").map(&:strip) }
      parser.on("--revoked-approval ID", "Revoked approval id") { |value| (options[:revoked] ||= []) << value }
      parser.on("--now ISO8601", "Evaluation time for approval validity") { |value| options[:now] = Time.iso8601(value) }
      parser.on("--expected-commit COMMIT", "Target git commit for evidence binding") { |value| options[:expected_commit] = value }
      parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
      parser.on("--markdown PATH") { |value| options[:markdown] = File.expand_path(value) }
      parser.on("-h", "--help", "Show this help") { puts parser; exit 0 }
    end.parse!
    raise OptionParser::MissingArgument, "--provenance is required" unless options[:provenance]
    raise OptionParser::MissingArgument, "--rule is required" unless options[:rule] && !options[:rule].to_s.strip.empty?

    result = RailsFormal::EvidenceGraphQuery.from_provenance(
      root: options.fetch(:root),
      provenance: read_json(options.fetch(:provenance)),
      rule_id: options.fetch(:rule),
      changed_paths: options.fetch(:changed_paths),
      reviewer_keys: options.fetch(:reviewer_keys, {}),
      trusted_reviewers: options.fetch(:trusted_reviewers, []),
      revoked_approval_ids: options.fetch(:revoked, []),
      now: options.fetch(:now, Time.now.utc),
      expected_commit: options[:expected_commit]
    )
    write_json(result, options[:output])
    File.write(options[:markdown], RailsFormal::EvidenceGraphQuery.render_markdown(result) + "\n") if options[:markdown]
    exit(result.fetch("status") == "valid" ? 0 : 1)
  rescue OptionParser::ParseError, RailsFormal::EvidenceGraphQuery::InvalidInput,
         JSON::ParserError, SystemCallError, IOError => error
    warn "spec_views rule-query: #{error.message}"
    exit 2
  end
when "quint"
  options = {}
  OptionParser.new do |parser|
    parser.banner = "Usage: spec_views.rb quint --input PATH [--output PATH]"
    parser.on("--input PATH") { |value| options[:input] = File.expand_path(value) }
    parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
  end.parse!
  raise OptionParser::MissingArgument, "--input is required" unless options[:input]

  model = RailsFormal::SpecViews::QuintModel.parse(File.read(options.fetch(:input), encoding: "utf-8"), path: options.fetch(:input))
  write_json(model, options[:output])
  exit(model.fetch("parse_status") == "parsed" ? 0 : 1)
when "hoare"
  options = {}
  OptionParser.new do |parser|
    parser.banner = "Usage: spec_views.rb hoare --model PATH [--verify-report PATH] [--output PATH]"
    parser.on("--verify-report PATH") { |value| options[:verify_report] = File.expand_path(value) }
    parser.on("--model PATH") { |value| options[:model] = File.expand_path(value) }
    parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
  end.parse!
  raise OptionParser::MissingArgument, "--model is required" unless options[:model]

  model = read_json(options.fetch(:model))
  if options[:verify_report]
    require_relative "../lib/rails_formal/hoare_oracle"
    report = read_json(options.fetch(:verify_report))
    audit = RailsFormal::HoareOracle.verify_report(model, report)
    accepted = audit["status"] == "passed" && report["status"] == "passed" &&
      RailsFormal::HoareObligations.generate(model).eql?(report)
    write_json(audit.merge("report_accepted" => accepted), options[:output])
    exit(accepted ? 0 : 1)
  end
  report = RailsFormal::HoareObligations.generate(model)
  write_json(report, options[:output])
  exit(report.fetch("status") == "passed" ? 0 : 1)
when "liveness"
  options = {}
  OptionParser.new do |parser|
    parser.banner = "Usage: spec_views.rb liveness --machine PATH [--output PATH]"
    parser.on("--machine PATH") { |value| options[:machine] = File.expand_path(value) }
    parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
  end.parse!
  raise OptionParser::MissingArgument, "--machine is required" unless options[:machine]

  report = RailsFormal::TemporalModel.check(read_json(options.fetch(:machine)))
  write_json(report, options[:output])
  exit(report.fetch("status") == "passed_over_supplied_model" ? 0 : 1)
when "simulate"
  options = {}
  OptionParser.new do |parser|
    parser.banner = "Usage: spec_views.rb simulate [--trace TRACE.json | --model MODEL.json | --quint MODEL.qnt] [--spec-model PATH] [--initial STATE] [--script 'state,step,diff'] [--counterexample PATH] [--live-replay PATH] [--output PATH]"
    parser.on("--trace PATH") { |value| options[:trace] = File.expand_path(value) }
    parser.on("--model PATH") { |value| options[:model] = File.expand_path(value) }
    parser.on("--quint PATH") { |value| options[:quint] = File.expand_path(value) }
    parser.on("--spec-model PATH") { |value| options[:spec_model] = File.expand_path(value) }
    parser.on("--initial STATE") { |value| options[:initial] = value }
    parser.on("--script COMMANDS") { |value| options[:script] = value.split(",").map(&:strip) }
    parser.on("--counterexample PATH") { |value| options[:counterexample] = File.expand_path(value) }
    parser.on("--live-replay PATH") { |value| options[:live_replay] = File.expand_path(value) }
    parser.on("--scope PATH") { |value| options[:scope] = read_json(File.expand_path(value)) }
    parser.on("--interactive", "Read commands from stdin until quit") { options[:interactive] = true }
    parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
  end.parse!
  raise OptionParser::MissingArgument, "--trace, --model, or --quint is required" unless options[:trace] || options[:model] || options[:quint]

  if options[:quint]
    spec_model_path = options[:spec_model] || File.join(ROOT, "rails_formal/assurance/spec_model.json")
    map = RailsFormal::SpecViews::SpecificationMap.new(
      model: read_json(spec_model_path),
      refinement: read_json(File.join(ROOT, "rails_example/formal/refinement.json")),
      plan: RailsFormal::VerificationPortfolio.verification_plan(read_json(File.join(ROOT, "rails_formal/assurance/verification_plan.json"))),
      proof_bindings: read_json(File.join(ROOT, "rails_example/formal/refinement.json")).fetch("proof_bindings", {}),
      quint: RailsFormal::SpecViews::QuintModel.parse(File.read(options.fetch(:quint), encoding: "utf-8"), path: options.fetch(:quint)),
      root: ROOT
    )
    options[:model] = map.quint_simulator_model
    raise OptionParser::MissingArgument, "the Quint model has no state projection; pass --spec-model with quint_projection" unless options[:model]
  end
  simulator = RailsFormal::SpecViews::Simulator.new(
    options[:trace] && read_json(options.fetch(:trace)),
    counterexample: options[:counterexample] ? read_json(options.fetch(:counterexample)) : nil,
    model: options[:model] ? (options[:model].is_a?(Hash) ? options[:model] : read_json(options.fetch(:model))) : nil,
    initial_state: options[:initial], scope: options[:scope],
    live_replay: options[:live_replay] ? read_json(options.fetch(:live_replay)) : nil,
    trace_path: options[:trace], root: ROOT
  )
  if options[:interactive]
    simulator.repl
    exit 0
  end
  report = simulator.run_script(options.fetch(:script, %w[state]))
  write_json(report, options[:output])
  exit(report.fetch("status") == "ok" ? 0 : 3)
when "comprehension"
  options = { root: ROOT, changed_paths: [], rules: [] }
  begin
    OptionParser.new do |parser|
      parser.banner = "Usage: spec_views.rb comprehension --study STUDY.json [--rule-provenance PATH --rule ID ...] [--changed-path PATH] [--root PATH] [--reviewer-keys PATH] [--now ISO8601] [--expected-commit COMMIT] [--output PATH] [--rule-markdown PATH]"
      parser.on("--study PATH") { |value| options[:study] = File.expand_path(value) }
      parser.on("--rule-provenance PATH", "Neutral rule provenance JSON for #43 rule evidence view") { |value| options[:rule_provenance] = File.expand_path(value) }
      parser.on("--rule ID", "Business rule id to attach (repeatable)") { |value| options[:rules] << value }
      parser.on("--changed-path PATH", "Repository-relative changed path for impact view (repeatable)") { |value| options[:changed_paths] << value }
      parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
      parser.on("--reviewer-keys PATH", "JSON map of reviewer => key/authority") { |value| options[:reviewer_keys] = read_json(File.expand_path(value)) }
      parser.on("--trusted-reviewers LIST", "Comma-separated authenticated reviewer allowlist") { |value| options[:trusted_reviewers] = value.split(",").map(&:strip) }
      parser.on("--revoked-approval ID", "Revoked approval id") { |value| (options[:revoked] ||= []) << value }
      parser.on("--now ISO8601", "Evaluation time for approval validity") { |value| options[:now] = Time.iso8601(value) }
      parser.on("--expected-commit COMMIT", "Target git commit for evidence binding") { |value| options[:expected_commit] = value }
      parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
      parser.on("--rule-markdown PATH", "Human-readable rule evidence and impact display") { |value| options[:rule_markdown] = File.expand_path(value) }
      parser.on("-h", "--help", "Show this help") { puts parser; exit 0 }
    end.parse!
    raise OptionParser::MissingArgument, "--study is required" unless options[:study]
    if options[:rule_provenance] || !options[:rules].empty?
      raise OptionParser::MissingArgument, "--rule-provenance is required with --rule" if !options[:rule_provenance] && !options[:rules].empty?
      raise OptionParser::MissingArgument, "--rule is required with --rule-provenance" if options[:rule_provenance] && options[:rules].empty?
    end

    rule_evidence = nil
    if options[:rule_provenance]
      provenance = read_json(options.fetch(:rule_provenance))
      rule_evidence = options.fetch(:rules).map do |rule_id|
        RailsFormal::EvidenceGraphQuery.from_provenance(
          root: options.fetch(:root), provenance: provenance, rule_id: rule_id,
          changed_paths: options.fetch(:changed_paths),
          reviewer_keys: options.fetch(:reviewer_keys, {}),
          trusted_reviewers: options.fetch(:trusted_reviewers, []),
          revoked_approval_ids: options.fetch(:revoked, []),
          now: options.fetch(:now, Time.now.utc),
          expected_commit: options[:expected_commit]
        )
      end
      if options[:rule_markdown]
        content = rule_evidence.map { |result| RailsFormal::EvidenceGraphQuery.render_markdown(result) }.join("\n\n---\n\n")
        File.write(options[:rule_markdown], content + "\n")
      end
    end
    report = RailsFormal::SpecViews::ComprehensionGate.new(
      read_json(options.fetch(:study)), rule_evidence: rule_evidence
    ).evaluate
    write_json(report, options[:output])
    exit(report.fetch("status") == "ready_for_analysis" ? 0 : 1)
  rescue OptionParser::ParseError, RailsFormal::EvidenceGraphQuery::InvalidInput,
         JSON::ParserError, SystemCallError, IOError => error
    warn "spec_views comprehension: #{error.message}"
    exit 2
  end
when "render"
  options = {}
  parser = OptionParser.new do |p|
    p.banner = "Usage: spec_views.rb render --input MAP.json [--markdown PATH] [--state-diagram PATH] [--permission-diagram PATH] [--qa PATH] [--qa-markdown PATH] [--output REPORT.json]"
    p.on("--input PATH", "Canonical specification map JSON") { |value| options[:input] = File.expand_path(value) }
    p.on("--markdown PATH", "Markdown output path") { |value| options[:markdown] = File.expand_path(value) }
    p.on("--state-diagram PATH", "Mermaid state diagram output path") { |value| options[:state_diagram] = File.expand_path(value) }
    p.on("--permission-diagram PATH", "Mermaid permission matrix diagram output path") { |value| options[:permission_diagram] = File.expand_path(value) }
    p.on("--qa PATH", "Q&A JSON output path") { |value| options[:qa] = File.expand_path(value) }
    p.on("--qa-markdown PATH", "Q&A Markdown output path") { |value| options[:qa_markdown] = File.expand_path(value) }
    p.on("--output PATH", "Render report JSON output path") { |value| options[:output] = File.expand_path(value) }
    p.on("-h", "--help", "Show this help") do
      puts p
      puts "Issue #39 RF39.W3: render Markdown, diagrams, and source-linked Q&A solely from canonical map JSON."
      puts "Exit codes: 0 rendered, 1 invalid canonical input/model, 2 invalid options/JSON."
      exit 0
    end
  end
  begin
    parser.parse!(ARGV)
    raise OptionParser::MissingArgument, "--input is required" unless options[:input]
  rescue OptionParser::ParseError => error
    warn "spec_views render: #{error.message}"
    exit 2
  end
  begin
    raw = File.binread(options.fetch(:input)).force_encoding("utf-8")
    data = JSON.parse(raw)
  rescue SystemCallError, IOError, JSON::ParserError => error
    warn "spec_views render: cannot read canonical JSON: #{error.class}: #{error.message}"
    exit 2
  end
  begin
    renderer = RailsFormal::SpecViews::SpecificationMapRenderer.new(
      data, input_sha256: Digest::SHA256.file(options.fetch(:input)).hexdigest
    )
    markdown_content = renderer.to_markdown
    state_content = renderer.state_diagram
    permission_content = renderer.permission_diagram
    qa_content = renderer.qa_document
    qa_markdown_content = renderer.qa_markdown
    File.binwrite(options[:markdown], markdown_content + "\n") if options[:markdown]
    File.binwrite(options[:state_diagram], state_content + "\n") if options[:state_diagram]
    File.binwrite(options[:permission_diagram], permission_content + "\n") if options[:permission_diagram]
    File.binwrite(options[:qa], JSON.pretty_generate(qa_content) + "\n") if options[:qa]
    File.binwrite(options[:qa_markdown], qa_markdown_content + "\n") if options[:qa_markdown]
    report = renderer.render_report(
      markdown: options[:markdown] ? markdown_content + "\n" : nil,
      state_diagram: options[:state_diagram] ? state_content + "\n" : nil,
      permission_diagram: options[:permission_diagram] ? permission_content + "\n" : nil,
      qa_json: options[:qa] ? JSON.pretty_generate(qa_content) + "\n" : nil,
      qa_markdown: options[:qa_markdown] ? qa_markdown_content + "\n" : nil
    )
    write_json(report, options[:output])
    exit(renderer.valid? ? 0 : 1)
  rescue RailsFormal::SpecViews::InvalidModel => error
    warn "spec_views render: invalid canonical specification map: #{error.message}"
    exit 1
  end
when "query"
  options = {}
  parser = OptionParser.new do |p|
    p.banner = "Usage: spec_views.rb query --input MAP.json --question ID [--output PATH]"
    p.on("--input PATH", "Canonical specification map JSON") { |value| options[:input] = File.expand_path(value) }
    p.on("--question ID", "Permission or transition question ID") { |value| options[:question] = value }
    p.on("--output PATH", "Answer JSON output path") { |value| options[:output] = File.expand_path(value) }
    p.on("-h", "--help", "Show this help") do
      puts p
      puts "Question IDs: permission:<actor>:<action> or transition:<from>-><to>:<operation>"
      puts "Exit codes: 0 answer found and known, 1 invalid canonical input/model, 2 invalid options/JSON, 3 not found or unknown."
      exit 0
    end
  end
  begin
    parser.parse!(ARGV)
    raise OptionParser::MissingArgument, "--input is required" unless options[:input]
    raise OptionParser::MissingArgument, "--question is required" unless options[:question]
  rescue OptionParser::ParseError => error
    warn "spec_views query: #{error.message}"
    exit 2
  end
  begin
    data = read_json(options.fetch(:input))
    renderer = RailsFormal::SpecViews::SpecificationMapRenderer.new(data)
    answer = renderer.answer_question(options.fetch(:question))
    write_json(answer, options[:output])
    exit(answer["status"] == "found" ? 0 : 3)
  rescue SystemCallError, IOError, JSON::ParserError => error
    warn "spec_views query: cannot read canonical JSON: #{error.class}: #{error.message}"
    exit 2
  rescue RailsFormal::SpecViews::InvalidModel => error
    warn "spec_views query: invalid canonical specification map: #{error.message}"
    exit 1
  end
else
  warn "Usage: spec_views.rb {map|registry|graph|provenance|provenance-verify|rule-query|quint|hoare|liveness|simulate|comprehension|render|query} [options]"
  2
end
