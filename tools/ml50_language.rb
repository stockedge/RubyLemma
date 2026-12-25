# frozen_string_literal: true

require "fileutils"
require "json"
require "optparse"
require "open3"
require "time"
require_relative "../lib/ml50/language_addition"

L = ML50::LanguageAddition

def read_json(path)
  JSON.parse(File.read(path, encoding: "bom|utf-8"))
end

def emit(value, output = nil)
  json = JSON.pretty_generate(value) + "\n"
  if output
    FileUtils.mkdir_p(File.dirname(output))
    File.write(output, json)
    puts output
  else
    puts json
  end
end

def git_head(root)
  stdout, _stderr, status = Open3.capture3("git", "-C", root, "rev-parse", "HEAD")
  return stdout.strip if status.success? && stdout.strip.match?(/\A[0-9a-f]{40}\z/)

  raise L::Invalid, "cannot resolve repository HEAD"
end

def trusted_path!(path, root)
  real = File.realpath(path)
  base = File.realpath(root)
  if Gem.win_platform?
    real = real.downcase
    base = base.downcase
  end
  raise L::Invalid, "trust material must be outside the checkout" if real.start_with?(base + "/")
  path
end

def context_for(options)
  root = options.fetch(:root)
  head = git_head(root)
  raise L::Invalid, "target commit differs from HEAD" if options[:commit] && options[:commit] != head
  keys = options[:oracle_keys] ? read_json(trusted_path!(options[:oracle_keys], root)) : {}
  receipts = options[:receipts] ? read_json(options[:receipts]) : {}
  { commit: head, oracle_keys: keys, receipts: receipts }
end

def committed_inputs!(options, proposal, commit)
  root = options.fetch(:root)
  rel = Pathname.new(options.fetch(:proposal)).relative_path_from(Pathname.new(root)).to_s.tr("\\", "/")
  paths = [rel, proposal.dig("specification", "ir_fixture_path"), proposal.dig("oracle", "fixture_path")]
  paths.concat(proposal.dig("specification", "references").map { |ref| ref.fetch("local_path") })
  %w[positive_fixtures negative_fixtures].each do |kind|
    paths.concat(proposal.dig("acceptance", kind).map { |item| item.fetch("path") })
  end
  paths.concat(proposal.fetch("evidence").map { |e| e.fetch("artifact_path") })
  paths.concat(proposal.fetch("untrusted_documents", []).map { |doc| doc.fetch("path") })
  paths.uniq.each do |path|
    local = L.safe_path(root, path, [], "input")
    raise L::Invalid, "invalid repository input" unless local
    bytes, _, status = Open3.capture3("git", "--no-replace-objects", "-C", root, "cat-file", "blob",
                                     "#{commit}:#{path}", binmode: true)
    unless status.success? && ML50::Canonical.text_sha256(bytes) == ML50::Canonical.file_sha256(local)
      raise L::Invalid, "input differs from target commit: #{path}"
    end
  end
  raise L::Invalid, "proposal changed during validation" unless read_json(options[:proposal]) == proposal
  raise L::Invalid, "HEAD changed during validation" unless git_head(root) == commit
end

options = { root: Dir.pwd, now: Time.now.utc }
command = ARGV.shift
OptionParser.new do |parser|
  parser.banner = <<~USAGE
    Usage: ruby tools/ml50_language.rb COMMAND [options]

    Commands:
      validate       Validate a versioned language proposal, pinned references, IR, fixtures, and evidence.
      spec-hash      Print the proposal and specification digests.
      approve        Create an HMAC-signed human approval record for a valid proposal.
      generate       Verify the approval and emit adapter/test skeletons plus an audit chain.
      verify-audit   Verify a hash-chained audit document.
      scan-untrusted Scan one file for instruction-like untrusted content.
      compare        Report spec weakening between a baseline and a candidate proposal.

    This tool never calls a model or the network.
  USAGE
  parser.on("--root PATH", "Repository root (default: current directory)") { |value| options[:root] = File.expand_path(value) }
  parser.on("--proposal PATH", "Language proposal JSON") { |value| options[:proposal] = File.expand_path(value) }
  parser.on("--baseline PATH", "Baseline proposal for weakening checks") { |value| options[:baseline] = File.expand_path(value) }
  parser.on("--approval PATH", "Signed approval JSON") { |value| options[:approval] = File.expand_path(value) }
  parser.on("--oracle-keys PATH", "External oracle public key policy") { |v| options[:oracle_keys] = File.expand_path(v) }
  parser.on("--receipts PATH", "Detached oracle receipts by evidence id") { |v| options[:receipts] = File.expand_path(v) }
  parser.on("--reviewer-keys PATH", "JSON map of trusted reviewer HMAC keys") { |value| options[:reviewer_keys] = File.expand_path(value) }
  parser.on("--reviewer NAME", "Human reviewer name") { |value| options[:reviewer] = value }
  parser.on("--key-file PATH", "Local file containing the reviewer HMAC key") { |value| options[:key_file] = File.expand_path(value) }
  parser.on("--approval-id ID", "Approval identifier") { |value| options[:approval_id] = value }
  parser.on("--commit SHA", "Target commit bound by the approval") { |value| options[:commit] = value }
  parser.on("--issued-at TIME", "Approval issue time (ISO 8601)") { |value| options[:issued_at] = value }
  parser.on("--expires-at TIME", "Approval expiry time (ISO 8601)") { |value| options[:expires_at] = value }
  parser.on("--rationale TEXT", "Human review rationale") { |value| options[:rationale] = value }
  parser.on("--audit PATH", "Existing audit JSON document to extend") { |value| options[:audit] = File.expand_path(value) }
  parser.on("--output-dir PATH", "Directory for generated skeletons") { |value| options[:output_dir] = File.expand_path(value) }
  parser.on("--output PATH", "Write the report JSON to PATH") { |value| options[:output] = File.expand_path(value) }
  parser.on("--file PATH", "File to scan with scan-untrusted") { |value| options[:file] = File.expand_path(value) }
  parser.on("-h", "--help", "Show this help") { puts parser; exit 0 }
end.parse!

def proposal_for(options)
  raise OptionParser::MissingArgument, "--proposal is required" unless options[:proposal]

  read_json(options[:proposal])
end

def require_valid!(proposal, options, context)
  baseline = options[:baseline] && read_json(options[:baseline])
  report = L.validate_proposal(proposal: proposal, root: options[:root], baseline: baseline, **context)
  raise ML50::LanguageAddition::Invalid, report.fetch("blockers").join("\n") unless report.fetch("status") == "valid"

  report
end

begin
  case command
  when "validate"
    proposal = proposal_for(options)
    baseline = options[:baseline] ? read_json(options[:baseline]) : nil
    report = L.validate_proposal(proposal: proposal, root: options[:root], baseline: baseline, **context_for(options))
    emit(report, options[:output])
    exit(report.fetch("status") == "valid" ? 0 : 3)
  when "spec-hash"
    proposal = proposal_for(options)
    report = L.validate_proposal(proposal: proposal, root: options[:root], **context_for(options))
    emit({
      "proposal_id" => proposal["proposal_id"],
      "version" => proposal["version"],
      "proposal_sha256" => report.fetch("proposal_sha256"),
      "spec_sha256" => report.fetch("spec_sha256"),
      "status" => report.fetch("status")
    }, options[:output])
    exit(report.fetch("status") == "valid" ? 0 : 3)
  when "approve"
    proposal = proposal_for(options)
    raise OptionParser::MissingArgument, "--reviewer is required" unless options[:reviewer]
    raise OptionParser::MissingArgument, "--key-file is required" unless options[:key_file]
    raise OptionParser::MissingArgument, "--approval-id is required" unless options[:approval_id]

    context = context_for(options)
    report = require_valid!(proposal, options, context)
    committed_inputs!(options, proposal, context[:commit])
    key = File.read(trusted_path!(options[:key_file], options[:root]), encoding: "bom|utf-8").strip
    raise OptionParser::InvalidArgument, "--key-file must contain at least 16 characters" if key.length < 16

    issued_at = options[:issued_at] || options[:now].iso8601
    expires_at = options[:expires_at] || (options[:now] + (365 * 24 * 60 * 60)).iso8601
    record = L.build_approval(
      proposal: proposal, reviewer: options[:reviewer], key: key,
      approval_id: options[:approval_id], commit: context[:commit],
      issued_at: issued_at, expires_at: expires_at,
      rationale: options[:rationale] || "Reviewed the pinned specification, fixtures, IR schema, and independent oracle.",
      proposal_report: report
    )
    emit(record, options[:output])
  when "generate"
    proposal = proposal_for(options)
    raise OptionParser::MissingArgument, "--approval is required" unless options[:approval]
    raise OptionParser::MissingArgument, "--reviewer-keys is required" unless options[:reviewer_keys]
    raise OptionParser::MissingArgument, "--output-dir is required" unless options[:output_dir]

    approval = read_json(options[:approval])
    context = context_for(options)
    reviewer_keys = read_json(trusted_path!(options[:reviewer_keys], options[:root]))
    audit_entries = options[:audit] && File.exist?(options[:audit]) ? read_json(options[:audit]).fetch("entries", []) : []
    baseline = options[:baseline] ? read_json(options[:baseline]) : nil
    report = L.advance(
      proposal: proposal, approval: approval, reviewer_keys: reviewer_keys,
      **context, root: options[:root],
      baseline: baseline, audit: audit_entries
    )
    if report.fetch("status") == "generated"
      committed_inputs!(options, proposal, context[:commit])
      report.fetch("files").each do |relative, content|
        path = File.expand_path(relative, options[:output_dir])
        unless path.start_with?("#{options[:output_dir]}#{File::SEPARATOR}")
          raise ML50::LanguageAddition::Invalid, "generated path escapes output directory: #{relative}"
        end
        FileUtils.mkdir_p(File.dirname(path))
        File.write(path, content)
      end
    end
    emit(report, options[:output])
    exit(report.fetch("ok") ? 0 : 3)
  when "verify-audit"
    raise OptionParser::MissingArgument, "--audit is required" unless options[:audit]

    document = read_json(options[:audit])
    report = L.verify_audit(Array(document["entries"]))
    emit(report, options[:output])
    exit(report.fetch("valid") ? 0 : 3)
  when "scan-untrusted"
    raise OptionParser::MissingArgument, "--file is required" unless options[:file]

    findings = ML50::Untrusted.scan(File.read(options[:file], encoding: "utf-8"))
    report = { "status" => findings.empty? ? "clean" : "quarantined", "findings" => findings, "executed" => false }
    emit(report, options[:output])
    exit 0
  when "compare"
    raise OptionParser::MissingArgument, "--baseline is required" unless options[:baseline]
    raise OptionParser::MissingArgument, "--proposal is required" unless options[:proposal]

    report = L.spec_weakening(baseline: read_json(options[:baseline]), candidate: read_json(options[:proposal]))
    emit(report, options[:output])
    exit(report.fetch("weakened") ? 3 : 0)
  else
    warn "Unknown or missing command #{command.inspect}. Use --help."
    exit 2
  end
rescue OptionParser::ParseError, ML50::LanguageAddition::Invalid, ML50::Schema::InvalidSchema,
       JSON::ParserError, KeyError => error
  warn "ml50_language: #{error.message}"
  exit 2
end
