#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/workflow"
require_relative "rails_demo"

module RailsFormalWorkflowCLI
  module_function

  BANNER = "Usage: ruby tools/rails_workflow.rb {run|stage|show|validate|demo} [options]"

  def run(argv)
    argv = argv.dup
    return print_help if argv.empty? || argv.first == "-h" || argv.first == "--help" ||
                         argv.include?("--help") || argv.include?("-h")

    command = argv.shift
    case command
    when "run" then run_pipeline(argv)
    when "stage" then run_stage(argv)
    when "show" then show(argv)
    when "validate" then validate(argv)
    when "demo" then RailsFormalDemoCLI.run(argv)
    when "help" then print_help
    else
      warn "rails_workflow: unknown command #{command.inspect}"
      warn BANNER
      2
    end
  rescue OptionParser::ParseError, RailsFormal::Workflow::InvalidInput, JSON::ParserError => error
    warn "rails_workflow: #{error.message}"
    2
  rescue RailsFormal::Workflow::PolicyViolation => error
    warn "rails_workflow: rejected: #{error.message}"
    3
  rescue RailsFormal::Workflow::ManifestError => error
    warn "rails_workflow: manifest error: #{error.message}"
    4
  rescue SystemCallError, IOError => error
    warn "rails_workflow: #{error.class}: #{error.message}"
    2
  end

  def base_options
    {
      root: Dir.pwd,
      timeout: 60,
      require_revision: false,
      performance_format: "json",
      risk_baseline: nil,
      risk_baseline_digest: nil,
      select: [],
      counterexamples: [],
      revoked_approvals: [],
      trusted_reviewers: []
    }
  end

  def build_parser(options, banner)
    OptionParser.new do |parser|
      parser.banner = banner
      parser.on("--root PATH", "External Rails checkout to analyze (default: cwd)") do |value|
        options[:root] = value
      end
      parser.on("--workspace DIR", "Workflow workspace outside the scanned checkout") do |value|
        options[:workspace] = value
      end
      parser.on("--repository NAME", "Neutral repository label") { |value| options[:repository] = value }
      parser.on("--revision SHA", "Require checkout HEAD == SHA") { |value| options[:revision] = value }
      parser.on("--require-revision", "Require --revision") { options[:require_revision] = true }
      parser.on("--timeout SECONDS", Integer, "Per-stage timeout in seconds (default: 60)") do |value|
        options[:timeout] = value
      end
      parser.on("--format NAME", "stdout format: json (default) or text") do |value|
        options[:performance_format] = value
      end
      parser.on("--through STAGE", "Pipeline stage to stop after (default: report)") do |value|
        options[:through] = value
      end
      parser.on("--force", "Force rerun the requested stage") { options[:force] = true }

      parser.on("--normative PATH", "Human-approved normative requirement input JSON") do |value|
        options[:normative] = value
      end
      parser.on("--reviewer-keys PATH", "JSON map of reviewer => key/authority") do |value|
        options[:reviewer_keys] = value
      end
      parser.on("--trusted-reviewers LIST", "Comma-separated authenticated reviewer allowlist") do |value|
        options[:trusted_reviewers] << value
      end
      parser.on("--revoked-approval ID", "Revoked approval id") do |value|
        options[:revoked_approvals] << value
      end
      parser.on("--now ISO8601", "Evaluation time for approval validity") { |value| options[:now] = value }
      parser.on("--domains PATH", "JSON domains for specification registry comparison") do |value|
        options[:domains_file] = value
      end
      parser.on("--previous-normative PATH", "JSON previous normative requirements for weakening checks") do |value|
        options[:previous_normative] = value
      end
      parser.on("--smt", "Request SMT comparison in the specification registry") { options[:smt] = true }

      parser.on("--spec-model PATH", "Specification map model document") { |value| options[:spec_model] = value }
      parser.on("--refinement PATH", "Specification map refinement document") { |value| options[:refinement] = value }
      parser.on("--verification-plan-registry PATH", "Verification plan registry document") do |value|
        options[:verification_plan_registry] = value
      end
      parser.on("--quint PATH", "Quint model to include in the specification map") { |value| options[:quint] = value }
      parser.on("--property-registry PATH", "Explicit verification plan property registry JSON") do |value|
        options[:property_registry] = value
      end
      parser.on("--risk-baseline FILE", "Reviewed risk baseline file for an expectation registry") do |path|
        options[:risk_baseline] = path
      end
      parser.on("--risk-baseline-sha256 SHA256", "Expected SHA256 of the reviewed risk baseline file") do |digest|
        options[:risk_baseline_digest] = digest
      end

      parser.on("--select ID", "Selected property id for isolated execution (repeatable)") do |value|
        options[:select] << value
      end
      parser.on("--allow-execution", "Explicit consent to execute target code in an isolated copy") do
        options[:allow_execution] = true
      end
      parser.on("--execution-command JSON", "JSON argv array for isolated execution") do |value|
        parsed = JSON.parse(value)
        unless parsed.is_a?(Array) && !parsed.empty? && parsed.all? { |part| part.is_a?(String) && !part.empty? }
          raise RailsFormal::Workflow::InvalidInput, "--execution-command must be a non-empty JSON argv array"
        end
        options[:execution_command] = parsed
      end
      parser.on("--counterexample PATH", "Counterexample artifact JSON to ingest (repeatable)") do |value|
        options[:counterexamples] << value
      end

      parser.on("--manifest PATH", "Manifest path for validate") { |value| options[:manifest] = value }
      parser.on("-h", "--help", "Show this help") { return print_help }

      forbidden(parser, "--llm", "external LLM transmission is forbidden")
      forbidden(parser, "--send-to-llm", "external LLM transmission is forbidden")
      forbidden(parser, "--openai", "external LLM transmission is forbidden")
      forbidden(parser, "--gemini", "external LLM transmission is forbidden")
      forbidden(parser, "--provider NAME", "external LLM transmission is forbidden")
      forbidden(parser, "--model NAME", "external LLM transmission is forbidden")
      forbidden(parser, "--production", "production connection is forbidden")
      forbidden(parser, "--connect URL", "production/network connection is forbidden")
      forbidden(parser, "--database-url URL", "production connection is forbidden")
    end
  end

  def forbidden(parser, flag, message)
    parser.on(flag) do
      raise RailsFormal::Workflow::PolicyViolation, "#{message} (#{flag.split(/[ =]/).first})"
    end
  end

  def parse_common(argv, banner)
    options = base_options
    parser = build_parser(options, banner)
    parser.parse!(argv)
    unless argv.empty?
      raise RailsFormal::Workflow::InvalidInput, "unexpected arguments: #{argv.join(' ')}"
    end
    if options[:risk_baseline].nil? != options[:risk_baseline_digest].nil?
      raise RailsFormal::Workflow::InvalidInput, "--risk-baseline and --risk-baseline-sha256 must be used together"
    end
    if options[:risk_baseline] && !options[:property_registry]
      raise RailsFormal::Workflow::InvalidInput, "--risk-baseline requires --property-registry"
    end
    if options[:risk_baseline]
      options[:risk_baseline] = {
        path: File.expand_path(options[:risk_baseline]), digest: options[:risk_baseline_digest]
      }
    end
    unless %w[json text].include?(options.fetch(:performance_format))
      raise RailsFormal::Workflow::InvalidInput, "unknown format #{options[:performance_format].inspect}"
    end
    raise RailsFormal::Workflow::InvalidInput, "--workspace DIR is required" unless options[:workspace]

    %i[root workspace].each { |key| options[key] = File.expand_path(options.fetch(key)) }
    options
  end

  def run_pipeline(argv)
    options = parse_common(argv, "Usage: rails_workflow.rb run --root CHECKOUT --workspace DIR [--through STAGE] [options]")
    through = options[:through] || "report"
    unless RailsFormal::Workflow::STAGES.include?(through)
      raise RailsFormal::Workflow::InvalidInput, "unknown --through stage #{through.inspect}"
    end
    runner = RailsFormal::Workflow::Runner.new(
      root: options.fetch(:root), workspace: options.fetch(:workspace),
      timeout: options.fetch(:timeout), revision: options[:revision],
      require_revision: options.fetch(:require_revision, false), repository: options[:repository]
    )
    code = runner.run_pipeline(through, options)
    emit_summary(runner.summary.merge("exit_code" => code), options.fetch(:performance_format))
    code
  end

  def run_stage(argv)
    stage = argv.shift
    raise RailsFormal::Workflow::InvalidInput, "stage name is required" if stage.nil? || stage.start_with?("-")
    unless RailsFormal::Workflow::STAGES.include?(stage)
      raise RailsFormal::Workflow::InvalidInput, "unknown stage #{stage.inspect}"
    end

    options = parse_common(argv, "Usage: rails_workflow.rb stage STAGE --root CHECKOUT --workspace DIR [options]")
    runner = RailsFormal::Workflow::Runner.new(
      root: options.fetch(:root), workspace: options.fetch(:workspace),
      timeout: options.fetch(:timeout), revision: options[:revision],
      require_revision: options.fetch(:require_revision, false), repository: options[:repository]
    )
    code = runner.run_stage(stage, options)
    emit_summary(runner.summary.merge("exit_code" => code), options.fetch(:performance_format))
    code
  end

  def show(argv)
    options = base_options
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: rails_workflow.rb show --workspace DIR [--format json|text]"
      opts.on("--workspace DIR", "Workflow workspace directory") { |value| options[:workspace] = value }
      opts.on("--format NAME", "Output format: json (default) or text") { |value| options[:performance_format] = value }
      opts.on("-h", "--help", "Show this help") { return print_help }
      forbidden(opts, "--llm", "external LLM transmission is forbidden")
      forbidden(opts, "--send-to-llm", "external LLM transmission is forbidden")
      forbidden(opts, "--production", "production connection is forbidden")
    end
    parser.parse!(argv)
    raise RailsFormal::Workflow::InvalidInput, "unexpected arguments: #{argv.join(' ')}" unless argv.empty?
    raise RailsFormal::Workflow::InvalidInput, "--workspace DIR is required" unless options[:workspace]

    workspace = File.expand_path(options.fetch(:workspace))
    manifest_path = File.join(workspace, "manifest.json")
    raise RailsFormal::Workflow::InvalidInput, "manifest does not exist in workspace" unless File.file?(manifest_path)

    manifest = RailsFormal::Workflow.read_manifest_file!(manifest_path)
    summary = {
      "schema_version" => 1,
      "kind" => "rails_formal_workflow_manifest_summary",
      "workspace" => workspace,
      "manifest" => manifest_path,
      "manifest_checksum" => manifest.fetch("manifest_checksum"),
      "status" => manifest.fetch("status"),
      "target" => manifest.fetch("target"),
      "contract_sha256" => manifest.dig("contract", "sha256"),
      "timeout_seconds" => manifest.fetch("timeout_seconds"),
      "stages" => RailsFormal::Workflow::STAGES.to_h do |stage|
        record = manifest.fetch("stages")[stage]
        [stage, record ? {
          "status" => record.fetch("status"),
          "reason" => record["reason"],
          "commit" => record["commit"],
          "contract_sha256" => record["contract_sha256"],
          "evidence_sha256" => record["evidence_sha256"],
          "output_sha256" => record["output_sha256"],
          "artifact" => record["artifact"]
        } : { "status" => "not_run" }]
      end
    }
    emit_summary(summary, options.fetch(:performance_format))
    0
  end

  def validate(argv)
    options = base_options
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: rails_workflow.rb validate --manifest PATH"
      opts.on("--manifest PATH", "Workflow manifest JSON to validate") { |value| options[:manifest] = value }
      opts.on("-h", "--help", "Show this help") { return print_help }
      forbidden(opts, "--llm", "external LLM transmission is forbidden")
      forbidden(opts, "--send-to-llm", "external LLM transmission is forbidden")
      forbidden(opts, "--production", "production connection is forbidden")
    end
    parser.parse!(argv)
    raise RailsFormal::Workflow::InvalidInput, "unexpected arguments: #{argv.join(' ')}" unless argv.empty?
    raise RailsFormal::Workflow::InvalidInput, "--manifest PATH is required" unless options[:manifest]

    manifest_path = File.expand_path(options.fetch(:manifest))
    raise RailsFormal::Workflow::InvalidInput, "manifest file does not exist" unless File.file?(manifest_path)

    manifest = RailsFormal::Workflow.read_manifest_file!(manifest_path)
    puts JSON.pretty_generate(
      "schema_version" => 1,
      "kind" => "rails_formal_workflow_manifest_validation",
      "status" => "valid",
      "manifest" => manifest_path,
      "manifest_checksum" => manifest.fetch("manifest_checksum"),
      "workflow_status" => manifest.fetch("status"),
      "stage_count" => manifest.fetch("stages").length
    )
    0
  end

  def emit_summary(summary, format)
    if format == "text"
      puts "status: #{summary['status']} commit=#{summary.dig('target', 'commit')} checksum=#{summary['manifest_checksum']}"
      summary.fetch("stages").each do |stage, entry|
        puts "  #{stage}: #{entry['status']}"
      end
    else
      puts JSON.pretty_generate(summary)
    end
  end

  def print_help
    puts BANNER
    puts ""
    puts "Resumable Rails Formal workflow (Issue #198 W-RF01.2)."
    puts "Stages (in order): #{RailsFormal::Workflow::STAGES.join(' -> ')}"
    puts ""
    puts "Commands:"
    puts "  run      --root CHECKOUT --workspace DIR [--through STAGE]  Run/resume stages up to STAGE"
    puts "  stage    STAGE --root CHECKOUT --workspace DIR              Run/resume one independent stage"
    puts "  show     --workspace DIR                                    Show a validated manifest summary"
    puts "  validate --manifest PATH                                    Validate schema/checksum/artifacts"
    puts ""
    puts "Common options:"
    puts "  --root PATH                 External Rails checkout (default: cwd)"
    puts "  --workspace DIR             Output workspace outside the scanned checkout"
    puts "  --repository NAME           Neutral repository label"
    puts "  --revision SHA              Require HEAD == SHA"
    puts "  --require-revision          Require --revision"
    puts "  --timeout SECONDS           Per-stage timeout in seconds (default: 60)"
    puts "  --format json|text          stdout format for summary"
    puts "  --force                     Rerun the requested stage"
    puts ""
    puts "Approval/plan options:"
    puts "  --normative PATH            Human-approved signed normative requirement input JSON"
    puts "  --reviewer-keys PATH        Reviewer public key/authority map"
    puts "  --trusted-reviewers LIST    Comma-separated authenticated reviewers"
    puts "  --revoked-approval ID       Revoked approval id (repeatable)"
    puts "  --now ISO8601               Approval validity evaluation time"
    puts "  --spec-model/--refinement/--verification-plan-registry/--quint PATH"
    puts "  --property-registry PATH    Explicit verification property registry"
    puts "  --risk-baseline FILE        Reviewed baseline for an expectation registry"
    puts "  --risk-baseline-sha256 SHA  Expected baseline file SHA256"
    puts ""
    puts "Isolated execution options:"
    puts "  --select ID                 Selected property id (repeatable)"
    puts "  --allow-execution           Explicit consent to run target code in a temporary copy"
    puts "  --execution-command JSON    JSON argv array to execute"
    puts "  --counterexample PATH       Validated counterexample artifact (repeatable)"
    puts ""
    puts "Safety: static stages never execute target Ruby; external LLM options are rejected."
    puts "Unapproved candidates are never marked proved. Execution requires approval and explicit consent."
    puts "Exit codes: 0 success/report generated, 1 executed command failed, 2 invalid input/options,"
    puts "            3 policy/gate rejection or pending approval, 4 corrupted/stale manifest, 124 timeout."
    0
  end
end

exit RailsFormalWorkflowCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
