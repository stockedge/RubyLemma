#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "json"
require "optparse"
require_relative "../lib/rails_formal/architecture"
require_relative "../lib/rails_formal/evaluation_matrix"
require_relative "../lib/rails_formal/proof_composition"

ROOT = File.expand_path("..", __dir__)

def read_json(path)
  JSON.parse(File.read(path, encoding: "utf-8"))
end

def write(report, path)
  if path
    File.write(path, JSON.pretty_generate(report) + "\n")
  else
    puts JSON.pretty_generate(report)
  end
end

def inventory(root, paths)
  paths.to_h do |key, path|
    absolute = File.join(root, path)
    exists = File.file?(absolute)
    bytes = exists ? File.binread(absolute) : nil
    [key, { "path" => path, "exists" => exists,
            "sha256" => bytes ? Digest::SHA256.hexdigest(bytes) : nil,
            "sha256_lf" => bytes ? Digest::SHA256.hexdigest(bytes.gsub("\r\n", "\n")) : nil }]
  end
end

command = ARGV.shift
case command
when "report"
  options = { boundaries: File.join(ROOT, "FORMAL_BOUNDARIES.json"), root: ROOT }
  OptionParser.new do |parser|
    parser.banner = "Usage: architecture.rb report [--boundaries PATH] [--root PATH] [--output PATH]"
    parser.on("--boundaries PATH") { |value| options[:boundaries] = File.expand_path(value) }
    parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
    parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
  end.parse!
  report = RailsFormal::Architecture.report(read_json(options.fetch(:boundaries)), root: options.fetch(:root))
  write(report, options[:output])
  exit(report.fetch("overall_status") == "broken" ? 1 : 0)
when "evaluation"
  options = { root: ROOT }
  OptionParser.new do |parser|
    parser.banner = "Usage: architecture.rb evaluation --input MATRIX.json [--root PATH] [--output PATH] [--require-valid]"
    parser.on("--input PATH") { |value| options[:input] = File.expand_path(value) }
    parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
    parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
    parser.on("--require-valid") { options[:require_valid] = true }
  end.parse!
  raise OptionParser::MissingArgument, "--input is required" unless options[:input]
  report = RailsFormal::EvaluationMatrix.evaluate(read_json(options.fetch(:input)), root: options.fetch(:root))
  write(report, options[:output])
  exit(report.fetch("status") == "valid" || !options[:require_valid] ? 0 : 3)
when "comprehension"
  require_relative "../lib/rails_formal/spec_views"
  options = { root: ROOT }
  OptionParser.new do |parser|
    parser.banner = "Usage: architecture.rb comprehension --study STUDY.json [--root PATH] [--output PATH]"
    parser.on("--study PATH") { |value| options[:study] = File.expand_path(value) }
    parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
    parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
  end.parse!
  raise OptionParser::MissingArgument, "--study is required" unless options[:study]
  study = read_json(options.fetch(:study))
  gate = RailsFormal::SpecViews::ComprehensionGate.new(study).evaluate
  report = RailsFormal::Architecture.comprehension_evidence(study, gate_report: gate, root: options.fetch(:root))
  report["study"] = options.fetch(:study).delete_prefix("#{options.fetch(:root)}/")
  report["gate"] = gate
  write(report, options[:output])
  exit 0
when "end-to-end"
  options = { root: ROOT, boundaries: File.join(ROOT, "FORMAL_BOUNDARIES.json") }
  OptionParser.new do |parser|
    parser.banner = "Usage: architecture.rb end-to-end --spec SPEC.json --chain ID [--root PATH] [--boundaries PATH] [--output PATH] [--no-lean]"
    parser.on("--spec PATH") { |value| options[:spec] = File.expand_path(value) }
    parser.on("--chain ID") { |value| options[:chain] = value }
    parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
    parser.on("--boundaries PATH") { |value| options[:boundaries] = File.expand_path(value) }
    parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
    parser.on("--no-lean") { options[:no_lean] = true }
  end.parse!
  raise OptionParser::MissingArgument, "--spec is required" unless options[:spec]
  raise OptionParser::MissingArgument, "--chain is required" unless options[:chain]
  root = options.fetch(:root)
  lean_runner = options[:no_lean] ? ->(_path, root:) { { "status" => "not_run", "error" => "skipped by --no-lean" } } : nil
  dual = RailsFormal::Architecture.dual_path(read_json(options.fetch(:spec)), root: root,
                                              spec_path: options.fetch(:spec), lean_runner: lean_runner)
  report = RailsFormal::Architecture.end_to_end(read_json(options.fetch(:boundaries)), dual,
                                                  chain_id: options.fetch(:chain), root: root)
  report["spec"] = options.fetch(:spec).delete_prefix("#{root}/")
  write(report, options[:output])
  exit(%w[verified_bounded bounded_with_contracts].include?(report.fetch("status")) ? 0 : 3)
when "proof-composition"
  options = { root: ROOT, manifest: File.join(ROOT, "rails_formal/proof_composition.json") }
  OptionParser.new do |parser|
    parser.banner = "Usage: architecture.rb proof-composition [--manifest PATH] [--root PATH] [--spec PATH] [--output PATH]"
    parser.on("--manifest PATH") { |value| options[:manifest] = File.expand_path(value) }
    parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
    parser.on("--spec PATH") { |value| options[:spec] = File.expand_path(value) }
    parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
  end.parse!
  begin
    report = RailsFormal::ProofComposition.report(options.fetch(:manifest), root: options.fetch(:root))
    if options[:spec]
      spec = read_json(options.fetch(:spec))
      dual = RailsFormal::Architecture.dual_path(spec, root: options.fetch(:root),
                                                spec_path: options.fetch(:spec))
      report["same_specification_run"] = RailsFormal::ProofComposition.verify_same_specification!(
        report, dual, root: options.fetch(:root)
      )
    end
    write(report, options[:output])
    exit(%w[verified_bounded bounded_with_contracts].include?(report.fetch("status")) ? 0 : 3)
  rescue RailsFormal::ProofComposition::InvalidComposition => error
    write({ "schema_version" => 1, "kind" => "rails_formal_proof_composition_error",
            "status" => "broken", "error" => error.message }, options[:output])
    exit 3
  end
when "bidirectional"
  options = { root: ROOT }
  OptionParser.new do |parser|
    parser.banner = "Usage: architecture.rb bidirectional [--root PATH] [--output PATH] [--spec PATH] [--no-lean] [--require-verified]"
    parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
    parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
    parser.on("--spec PATH") { |value| (options[:custom_specs] ||= []) << File.expand_path(value) }
    parser.on("--no-lean") { options[:no_lean] = true }
    parser.on("--rails") { options[:rails] = true }
    parser.on("--require-verified") { options[:require_verified] = true }
  end.parse!
  root = options.fetch(:root)
  lean_runner = options[:no_lean] ? ->(_path, root:) { { "status" => "not_run", "error" => "skipped by --no-lean" } } : nil
  default_specs = %w[
    test/fixtures/evaluation/bidirectional/paid_leave.json
    test/fixtures/evaluation/bidirectional/authorization.json
    test/fixtures/evaluation/bidirectional/policy_features.json
  ]
  specs = options[:custom_specs] || default_specs.map { |path| File.join(root, path) }
  cores = specs.map do |path|
    spec = read_json(path)
    RailsFormal::Architecture.dual_path(spec, root: root, spec_path: path.delete_prefix("#{root}/"),
                                        lean_runner: lean_runner).merge(
      "spec_path" => path.delete_prefix("#{root}/")
    )
  end
  statuses = cores.map { |core| core.fetch("status") }
  status = if statuses.any? { |value| %w[mismatch failed broken incomplete].include?(value) }
    "failed"
  elsif statuses.all? { |value| value == "verified_bounded" }
    "verified_bounded"
  else
    "conditional"
  end
  artifacts = inventory(root, {
    "ruby_to_lean_source" => "import_examples/paid_leave.rb",
    "ruby_to_lean_rbs" => "import_examples/paid_leave.rbs",
    "generated_lean" => "ImportedExamples/PaidLeave.lean",
    "generated_lean_proofs" => "ImportedExamples/PaidLeaveProofs.lean",
    "policy_features_source" => "import_examples/policy_features.rb",
    "policy_features_generated_lean" => "ImportedExamples/PolicyFeatures.lean",
    "lean_to_ruby_leave_sample" => "rails_example/app/verified/paid_leave.rb",
    "lean_to_ruby_authorization_sample" => "rails_example/app/verified/authorization.rb",
    "lean_authorization_proofs" => "Examples/Authorization.lean"
  })
  report = {
    "schema_version" => 1,
    "kind" => "rails_formal_bidirectional_demo",
    "source" => "neutral fixtures in this repository",
    "artifacts" => artifacts,
    "cores" => cores,
    "rails_boundary" => options[:rails] ? RailsFormal::Architecture.rails_boundary_status(root: root) : nil,
    "status" => status,
    "limitations" => [
      "Each core is verified only over its reduced spec and recorded vectors; no universal Ruby<->Lean round-trip is claimed.",
      "Runtime paths are differential evidence; Lean checks are kernel-checked only within the imported/generated subset.",
      "A human/agent comprehension study and arbitrary OSS evaluation remain external and are not inferred here.",
      "Unsupported Ruby, Gem, DB, and controller behavior remains contract or unverifiable in each core's guarantee_scope."
    ]
  }
  if report["rails_boundary"] && report["rails_boundary"]["status"] != "passed"
    report["status"] = "failed"
  end
  write(report, options[:output])
  exit(report.fetch("status") == "verified_bounded" || !options[:require_verified] ? 0 : 3)
else
  warn "Usage: architecture.rb {report|evaluation|comprehension|end-to-end|proof-composition|bidirectional} [options]"
  exit 2
end
