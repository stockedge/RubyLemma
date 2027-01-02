#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "optparse"
require "rbconfig"
require_relative "../lib/rails_formal/assurance"

# Validate unsigned historical run records as replay hints, then execute the
# fixed current tests independently. This command never signs or registers its
# report as ledger evidence.
module AssuranceCandidateReplay
  HASH_PATTERN = /\A[0-9a-f]{64}\z/
  COMMIT_PATTERN = /\A[0-9a-f]{40}\z/
  CASES = {
    "dependency_registry" => "test/dependency_registry_test.rb",
    "native_evidence_reexecution" => "test/native_evidence_reexecution_test.rb"
  }.freeze
  EXPECTED_SUMMARIES = {
    "dependency_registry" => { "runs" => 53, "assertions" => 465 },
    "native_evidence_reexecution" => { "runs" => 11, "assertions" => 114 }
  }.freeze
  LEDGER_EVIDENCE_IDS = {
    "dependency_registry" => "E21-1",
    "native_evidence_reexecution" => "E21-R-reexec"
  }.freeze

  module_function

  def git(root, *args)
    output, _error, status = Open3.capture3("git", *args, chdir: root)
    raise "git #{args.first} failed" unless status.success?

    output.strip
  end

  def tree_digest(root, commit, path)
    unless path.is_a?(String) && !path.empty? && !path.start_with?("/", "\\") &&
           path.split(/[\\\/]/).none? { |part| part.empty? || part == "." || part == ".." }
      raise "candidate path is not a safe repository-relative path"
    end

    bytes, _error, status = Open3.capture3("git", "show", "#{commit}:#{path}", chdir: root)
    raise "candidate path is absent from its recorded commit: #{path}" unless status.success?

    Digest::SHA256.hexdigest(bytes)
  end

  def validate_summary!(result, case_name:, label:)
    expected = EXPECTED_SUMMARIES.fetch(case_name)
    count_fields = %w[runs assertions failures errors skips]
    counts_are_integers = result.is_a?(Hash) && count_fields.all? do |field|
      result[field].instance_of?(Integer)
    end
    unless result.is_a?(Hash) && result["status"] == "passed" && counts_are_integers &&
           result["failures"].zero? && result["errors"].zero? && result["skips"].zero? &&
           expected.all? { |field, value| result[field] == value }
      raise "#{label} summary does not match the independent #{case_name} expectation"
    end

    true
  end

  def canonical_dependency_paths(root, case_name, head:)
    resolution_relative = "rails_formal/assurance/resolution.json"
    resolution_path = File.join(root, resolution_relative)
    current_resolution_digest = Digest::SHA256.file(resolution_path).hexdigest
    raise "canonical resolution differs from current HEAD" unless
      current_resolution_digest == tree_digest(root, head, resolution_relative)
    resolution = JSON.parse(File.read(resolution_path, encoding: "utf-8"))
    evidence_id = LEDGER_EVIDENCE_IDS.fetch(case_name)
    evidence = resolution.fetch("issues").fetch("21").fetch("evidence").find do |item|
      item["id"] == evidence_id
    end
    raise "canonical evidence #{evidence_id} is missing" unless evidence

    dependencies = evidence.dig("execution", "dependencies")
    raise "canonical dependencies for #{evidence_id} are malformed" unless dependencies.is_a?(Hash)
    paths = dependencies.keys
    required = RailsFormal::Assurance.ruby_require_closure(CASES.fetch(case_name), root)
    raise "canonical dependencies omit a required Ruby file" unless (required - paths).empty?

    paths.sort
  rescue JSON::ParserError => error
    raise "canonical resolution JSON is invalid: #{error.message}"
  end

  def validate_dependency_set!(dependencies, expected_paths:, label:)
    actual_paths = dependencies.is_a?(Hash) ? dependencies.keys : nil
    unless actual_paths && actual_paths.all? { |path| path.is_a?(String) } &&
           actual_paths.sort == expected_paths.sort
      raise "#{label} dependency set does not match the canonical registry"
    end

    true
  end

  def validate_current_inputs!(root, head, case_name)
    input = CASES.fetch(case_name)
    paths = [input] + canonical_dependency_paths(root, case_name, head: head)
    paths.uniq.each do |path|
      current_path = File.join(root, path)
      raise "current replay input is missing: #{path}" unless File.file?(current_path)
      actual = Digest::SHA256.file(current_path).hexdigest
      expected = tree_digest(root, head, path)
      raise "current replay input differs from HEAD: #{path}" unless actual == expected
    end
    true
  end

  def parse_candidate(path, case_name:, root:, head:)
    expected_input = CASES.fetch(case_name)
    bytes = File.binread(path)
    record = JSON.parse(bytes)
    raise "candidate is not a run record" unless
      record["kind"] == "rails_formal_run_evidence" && record["schema_version"].instance_of?(Integer) &&
      record["schema_version"] == 1
    raise "signed candidates are not accepted by this local-only command" if
      record.keys.any? { |key| key.match?(/signature|attestation/i) }
    raise "candidate input is wrong for #{case_name}" unless record["input"] == expected_input
    expected_command = "ruby -w #{expected_input}"
    expected_argv = ["ruby", "-w", expected_input]
    raise "candidate command or argv mismatch" unless
      record["command"] == expected_command && record["argv"] == expected_argv
    raise "candidate run is not a clean passed execution" unless
      record["result"] == "passed" && record["exit_code"].instance_of?(Integer) && record["exit_code"] == 0 &&
      record["dirty_worktree"] == false && record["inputs_unchanged"] == true &&
      record.dig("worktree", "before", "clean") == true &&
      record.dig("worktree", "after", "clean") == true
    result = record["structured_result"]
    validate_summary!(result, case_name: case_name, label: "candidate")

    commit = record["commit"]
    raise "candidate commit is malformed" unless commit.is_a?(String) && commit.match?(COMMIT_PATTERN)
    ancestor = Open3.capture3("git", "merge-base", "--is-ancestor", commit, head, chdir: root).last
    raise "candidate commit is not an ancestor of the current checkout" unless ancestor.success?
    input_digest = record["input_sha256"]
    raise "candidate input digest is malformed" unless input_digest.is_a?(String) && input_digest.match?(HASH_PATTERN)
    dependencies = record["dependencies"]
    expected_dependencies = canonical_dependency_paths(root, case_name, head: head)
    validate_dependency_set!(dependencies, expected_paths: expected_dependencies, label: "candidate")
    raise "candidate input digest does not match its Git tree" unless
      tree_digest(root, commit, expected_input) == input_digest

    dependencies.each do |dependency, digest|
      raise "candidate dependency digest is malformed: #{dependency}" unless
        digest.is_a?(String) && digest.match?(HASH_PATTERN)
      raise "candidate dependency does not match its Git tree: #{dependency}" unless
        tree_digest(root, commit, dependency) == digest
    end

    {
      "case" => case_name,
      "candidate_sha256" => Digest::SHA256.hexdigest(bytes),
      "recorded_commit" => commit,
      "input" => expected_input,
      "input_sha256" => input_digest,
      "dependency_count" => dependencies.length,
      "recorded_result" => result.slice("status", "runs", "assertions", "failures", "errors", "skips")
    }
  rescue JSON::ParserError => error
    raise "candidate JSON is invalid: #{error.message}"
  end

  def replay(case_name, root:)
    head = git(root, "rev-parse", "HEAD")
    validate_current_inputs!(root, head, case_name)
    input = CASES.fetch(case_name)
    stdout, stderr, status = Open3.capture3(RbConfig.ruby, "-w", input, chdir: root)
    result = RailsFormal::Assurance.structured_result(
      "input" => input,
      "result" => status.success? ? "passed" : "failed",
      "exit_code" => status.exitstatus,
      "stdout_tail" => stdout,
      "stderr_tail" => stderr
    )
    raise "current replay failed for #{case_name} (exit #{status.exitstatus})" unless status.success?
    validate_summary!(result, case_name: case_name, label: "current replay")

    {
      "input" => input,
      "command" => [RbConfig.ruby, "-w", input],
      "result" => "passed",
      "exit_code" => status.exitstatus,
      "structured_result" => result,
      "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
      "stderr_sha256" => Digest::SHA256.hexdigest(stderr)
    }
  end

  def validate(dependency_path:, native_path:, output_path:, root:)
    root = File.realpath(root)
    output = safe_output_path!(output_path, root: root)
    head = git(root, "rev-parse", "HEAD")
    worktree_lines = git(root, "status", "--porcelain").lines.map(&:strip).reject(&:empty?)
    dependency = parse_candidate(dependency_path, case_name: "dependency_registry", root: root, head: head)
    native = parse_candidate(native_path, case_name: "native_evidence_reexecution", root: root, head: head)
    raise "candidate record reuse detected" if dependency["candidate_sha256"] == native["candidate_sha256"]

    report = {
      "schema_version" => 1,
      "kind" => "rails_formal_unsigned_candidate_replay",
      "authority" => "local_replay_only",
      "ledger_update" => false,
      "signature_transfer" => false,
      "head" => head,
      "worktree_clean" => worktree_lines.empty?,
      "dirty_paths" => worktree_lines,
      "candidates" => [dependency, native],
      "current_replays" => [replay("dependency_registry", root: root), replay("native_evidence_reexecution", root: root)]
    }
    write_report_exclusive!(output, report)
    report
  end

  def safe_output_path!(path, root:, parent_realpath: File.method(:realpath))
    expanded = File.expand_path(path)
    parent = parent_realpath.call(File.dirname(expanded))
    output = File.join(parent, File.basename(expanded))
    root_prefix = root.end_with?(File::SEPARATOR) ? root : root + File::SEPARATOR
    inside = if Gem.win_platform?
               output.casecmp?(root) || output.downcase.start_with?(root_prefix.downcase)
             else
               output == root || output.start_with?(root_prefix)
             end
    raise "report output must resolve outside the repository" if inside
    raise "report output already exists; refusing to overwrite" if File.exist?(output) || File.symlink?(output)

    output
  rescue Errno::ENOENT => error
    raise "report output parent must already exist: #{error.message}"
  end

  def write_report_exclusive!(path, report)
    File.open(path, File::WRONLY | File::CREAT | File::EXCL, 0o600) do |file|
      file.write(JSON.pretty_generate(report) + "\n")
      file.flush
    end
  end
end

if $PROGRAM_NAME == __FILE__
  options = {}
  parser = OptionParser.new do |opts|
    opts.banner = "Usage: assurance_candidate_replay.rb --dependency-record PATH --native-record PATH --output PATH"
    opts.on("--dependency-record PATH") { |value| options[:dependency] = value }
    opts.on("--native-record PATH") { |value| options[:native] = value }
    opts.on("--output PATH") { |value| options[:output] = value }
  end
  begin
    parser.parse!
    raise OptionParser::MissingArgument, "--dependency-record" unless options[:dependency]
    raise OptionParser::MissingArgument, "--native-record" unless options[:native]
    raise OptionParser::MissingArgument, "--output" unless options[:output]
    report = AssuranceCandidateReplay.validate(
      dependency_path: options[:dependency], native_path: options[:native],
      output_path: options[:output], root: File.expand_path("..", __dir__)
    )
    puts "validated unsigned local candidates and fresh replays at #{report.fetch('head')}"
  rescue OptionParser::ParseError, ArgumentError, RuntimeError, SystemCallError => error
    warn "assurance_candidate_replay: #{error.message}"
    exit 1
  end
end
