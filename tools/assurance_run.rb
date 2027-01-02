#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "optparse"
require "shellwords"
require "time"
require "uri"
require_relative "../lib/rails_formal/assurance"
require_relative "../lib/rails_formal/checkout_git"

# Record a real local command execution as evidence. The manifest binds the
# command, exit code, commit, input file digest, dependency digests, captured
# output hashes, and a parsed structured result. `tools/assurance_attest.rb`
# can then sign the record so acceptance checks can distinguish it from a
# hand-written JSON document with a matching hash.
module AssuranceRunCLI
  module_function

  def digest_file(path)
    RailsFormal::ProofCarrying.digest_file(path)
  end

  def redact(text)
    dsn = ENV["RAILS_FORMAL_POSTGRES_DSN"].to_s
    unless dsn.empty?
      text = text.gsub(dsn) { "[REDACTED]" }
      begin
        password = URI.parse(dsn).password
        if password && !password.empty?
          [password, URI::DEFAULT_PARSER.unescape(password)].uniq.each do |secret|
            text = text.gsub(secret) { "[REDACTED]" }
          end
        end
      rescue URI::InvalidURIError
        # The exact value has already been removed.
      end
    end
    text.gsub(%r{postgres(?:ql)?://[^\s"']+}i, "[REDACTED]")
  end

  def git(root, *args)
    output, status = Open3.capture2(RailsFormal::CheckoutGit::ENVIRONMENT, "git", *args, chdir: root)
    raise "failed to inspect Git #{args.first}" unless status.success?

    output
  end

  def safe_tail(output)
    text = redact(output)
    text[-2000..] || text
  end

  def worktree(root)
    lines = git(root, "status", "--porcelain").lines.map(&:strip).reject(&:empty?)
    {
      "clean" => lines.empty?,
      "paths" => lines.map { |line| line.sub(/\A..\s+/, "") }.sort
    }
  end

  def run(argv)
    options = {
      root: File.expand_path("..", __dir__), input: nil, output: nil,
      dependencies: [], tool_versions: {}, probes: [], binding_sha256: nil,
      equivalence_claim_sha256: nil, expected_proposition_sha256: nil
    }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: assurance_run.rb --input PATH [--dependency PATH]... " \
                   "[--tool-version NAME=VERSION]... [--probe-tool NAME]... --output PATH -- COMMAND [ARGS...]"
      opts.on("--probe-tool NAME") { |name| options[:probes] << name }
      opts.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
      opts.on("--input PATH") { |value| options[:input] = value }
      opts.on("--binding-sha256 SHA256") { |value| options[:binding_sha256] = value }
      opts.on("--equivalence-claim-sha256 SHA256") { |value| options[:equivalence_claim_sha256] = value }
      opts.on("--expected-proposition-sha256 SHA256") { |value| options[:expected_proposition_sha256] = value }
      opts.on("--dependency PATH") { |value| options[:dependencies] << value }
      opts.on("--tool-version NAME=VERSION") do |value|
        name, version = value.split("=", 2)
        raise OptionParser::InvalidArgument, "--tool-version needs NAME=VERSION" if
          name.to_s.strip.empty? || version.to_s.strip.empty?
        options[:tool_versions][name.strip] = version.strip
      end
      opts.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
    end
    command = argv.dup
    parser.order!(command)
    command.shift if command.first == "--"
    raise OptionParser::MissingArgument, "--input is required" unless options[:input]
    raise OptionParser::MissingArgument, "--output is required" unless options[:output]
    raise OptionParser::MissingArgument, "a command is required" if command.empty?
    %i[binding_sha256 equivalence_claim_sha256 expected_proposition_sha256].each do |field|
      value = options[field]
      raise ArgumentError, "--#{field.to_s.tr('_', '-')} must be a SHA-256 digest" if
        value && !value.match?(/\A[0-9a-f]{64}\z/)
    end
    if options[:equivalence_claim_sha256].nil? != options[:expected_proposition_sha256].nil?
      raise ArgumentError, "equivalence claim and expected proposition digests must be supplied together"
    end
    if command.any? { |arg| redact(arg) != arg }
      raise ArgumentError, "database credentials must be passed via environment only"
    end

    root = options.fetch(:root)
    input_path = File.expand_path(options.fetch(:input), root)
    raise "input is missing: #{options.fetch(:input)}" unless File.file?(input_path)
    dependencies = options.fetch(:dependencies).to_h do |path|
      absolute = File.expand_path(path, root)
      raise "dependency is missing: #{path}" unless File.file?(absolute)

      [path, digest_file(absolute)]
    end
    RailsFormal::Assurance.ruby_require_closure(options.fetch(:input), root).each do |path|
      dependencies[path] ||= digest_file(File.expand_path(path, root))
    end

    probes = options.fetch(:probes).uniq
    observed = probe_versions(probes, root)
    observed.each do |name, version|
      declared = options[:tool_versions][name]
      raise "version mismatch for #{name}" if declared && declared != version
      options[:tool_versions][name] = version
    end
    before = worktree(root)
    commit = git(root, "rev-parse", "HEAD").strip
    input_digest = digest_file(input_path)
    started = Time.now.utc
    stdout, stderr, status = Open3.capture3(RailsFormal::CheckoutGit::ENVIRONMENT, *command, chdir: root)
    finished = Time.now.utc
    raise "tool versions changed during execution" unless observed == probe_versions(probes, root)
    after = worktree(root)
    parsed = RailsFormal::Assurance.structured_result(
      { "input" => options.fetch(:input),
        "result" => status.success? ? "passed" : "failed", "exit_code" => status.exitstatus,
        "stdout_tail" => stdout, "stderr_tail" => stderr }
    )
    unchanged = commit == git(root, "rev-parse", "HEAD").strip && input_digest == digest_file(input_path) &&
      dependencies.all? { |path, sha| digest_file(File.expand_path(path, root)) == sha }
    result = unchanged && parsed["status"] == "passed" ? "passed" : "failed"
    record = {
      "schema_version" => 1,
      "kind" => "rails_formal_run_evidence",
      "command" => Shellwords.join(command),
      "argv" => command,
      "result" => result,
      "exit_code" => status.exitstatus,
      "started_at" => started.iso8601,
      "finished_at" => finished.iso8601,
      "duration_seconds" => (finished - started).round(3),
      "commit" => commit,
      "dirty_worktree" => !before["clean"] || !after["clean"],
      "inputs_unchanged" => unchanged,
      "worktree" => { "before" => before, "after" => after },
      "input" => options.fetch(:input),
      "input_sha256" => input_digest,
      "binding_sha256" => options[:binding_sha256],
      "equivalence_claim_sha256" => options[:equivalence_claim_sha256],
      "expected_proposition_sha256" => options[:expected_proposition_sha256],
      "dependencies" => dependencies,
      "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
      "stderr_sha256" => Digest::SHA256.hexdigest(stderr),
      "stdout_tail" => safe_tail(stdout),
      "stderr_tail" => safe_tail(stderr),
      "structured_result" => parsed,
      "toolchain" => {
        "ruby" => RUBY_VERSION,
        "platform" => RUBY_PLATFORM,
        "lean" => File.file?(File.join(root, "lean-toolchain")) ?
          File.read(File.join(root, "lean-toolchain"), encoding: "utf-8").strip : nil
      },
      "tool_versions" => options.fetch(:tool_versions),
      "probed_tool_versions" => observed,
      "environment" => %w[
        QUINT_BIN QUINT_CLI_WSL VEIL_WSL_PATH VEIL_WSL_HOME Z3_BIN CVC5_BIN
        BUNDLE_GEMFILE PYTHON_BIN RAILS_REPLAY_RUBY_BIN RUBY4_BIN RUBYLIB
        KANI_BIN CBMC_BIN
      ].to_h { |name| [name, ENV[name]] }.compact
    }
    record.delete_if { |_key, value| value.nil? }
    serialized = JSON.pretty_generate(record)
    raise "sensitive data in run metadata" if redact(serialized) != serialized
    File.write(options.fetch(:output), serialized + "\n")
    puts "#{result}: #{record.fetch('command')} (#{record.fetch('duration_seconds')}s, exit #{record.fetch('exit_code')})"
    result == "passed" ? 0 : 1
  rescue OptionParser::ParseError, ArgumentError, RuntimeError => error
    warn "assurance_run: #{error.message}"
    1
  end

  # Probes identify the runner environment. Proof of actual tool use still
  # comes from the command's own verification artifacts.
  def probe_versions(names, root)
    return {} if names.empty?

    names.each do |name|
      raise "unsupported tool probe: #{name}" unless %w[kani cbmc z3 quint quint_wsl].include?(name)
    end
    require_relative "assurance_gate_matrix"
    versions = AssuranceGateMatrix.observed_tool_versions(root: root)
    names.to_h do |name|
      version = versions[name]
      raise "no measured version for #{name}" unless version.to_s.match?(/\A\d+\.\d+\.\d+\z/)

      [name, version]
    end
  end
end

exit AssuranceRunCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
