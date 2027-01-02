#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "optparse"
require "time"
require_relative "../lib/rails_formal/assurance"

# Builds and verifies the per-condition G-gate evidence matrix for the
# strengthened issue set. The matrix is deliberately a projection of the
# checked-ledger evidence: every completed criterion points at the exact
# resolution evidence item, its signed run artifact, its command, commit,
# input/dependency/artifact digests, measured result, and observed tool
# versions. It never treats a total test count, a path, a self-declared status,
# or a bare hash as a substitute for the per-condition binding.
module AssuranceGateMatrix
  TARGET_ISSUES = [21, 30, 31, 34, 35, 49, 54, 60, 62, 63].freeze
  COMPLETED_STATUSES = %w[proved model_checked tested translation_validated documented_boundary].freeze
  HASH_PATTERN = /\A[0-9a-f]{64}\z/

  REQUIRED_TOOLS = {
    21 => %w[ruby kani cbmc],
    30 => %w[ruby z3],
    31 => %w[ruby quint],
    34 => %w[ruby lean],
    35 => %w[ruby quint],
    49 => %w[ruby lean],
    54 => %w[ruby],
    60 => %w[ruby kani cbmc],
    62 => %w[ruby],
    63 => %w[ruby lean]
  }.freeze

  # G4 is independent review. #30/#62 were explicitly rejected and must keep
  # G4 not_run; #34 was re-reviewed after the wall-clock fix and is verified.
  REJECTED_G4 = [30, 62].freeze

  GAP_REASONS = {
    "G4" => "Independent review has not been performed. G4 remains not_run; " \
            "the review packet is rails_formal/assurance/g_gate_review_packet.md.",
    "62.C4" => "The real-data/neutral-fixture evaluation required by #47 remains open. " \
               "A hand-written aggregate fixture is not evidence for C4."
  }.freeze

  module_function

  def root_default
    File.expand_path("..", __dir__)
  end

  def sha256(bytes)
    Digest::SHA256.hexdigest(bytes)
  end

  def file_sha256(path)
    RailsFormal::ProofCarrying.digest_file(path)
  end

  def json_sha256(value)
    sha256(JSON.generate(value))
  end

  def dependencies_sha256(dependencies)
    return nil unless dependencies.is_a?(Hash)

    json_sha256(dependencies.keys.sort.to_h { |key| [key, dependencies[key]] })
  end

  def observed_tool_versions(root: root_default)
    versions = { "ruby" => RUBY_VERSION }

    lean_toolchain = File.join(root, "lean-toolchain")
    versions["lean"] = File.read(lean_toolchain, encoding: "utf-8").strip if File.file?(lean_toolchain)

    lake = first_line("lake", "--version")
    versions["lake"] = lake if lake

    z3 = ENV["Z3_BIN"].to_s
    if !z3.empty? && File.file?(z3)
      version = first_line(z3, "--version")
      versions["z3"] = version[/Z3 version (\S+)/, 1] || version if version
    end

    quint = ENV["QUINT_BIN"].to_s
    if !quint.empty?
      command = Gem.win_platform? ? ["cmd", "/c", quint, "--version"] : [quint, "--version"]
      version = first_line(*command)
      versions["quint"] = version if version
    end

    if wsl_available?
      wsl_environment = [
        "wsl", "-e", "env", "HOME=#{ENV.fetch('VEIL_WSL_HOME', '/home/issei')}",
        "PATH=/opt/kani/kani-0.68.0/bin:#{ENV.fetch('VEIL_WSL_PATH', '/usr/local/bin:/usr/bin:/bin')}",
      ]
      kani = first_line(*wsl_environment, "kani-driver", "--version")
      version = kani&.[](/\AKani Rust Verifier (\d+\.\d+\.\d+)(?:\s|\z)/, 1)
      versions["kani"] = version if version
      cbmc = first_line(*wsl_environment, "cbmc", "--version")
      version = cbmc&.[](/\A(\d+\.\d+\.\d+)(?:\s|\z)/, 1)
      versions["cbmc"] = version if version
      quint_cli = ENV["QUINT_CLI_WSL"].to_s
      unless quint_cli.empty?
        quint_wsl = first_line(*wsl_environment, "node", quint_cli, "--version")
        versions["quint_wsl"] = quint_wsl if quint_wsl
      end
    end

    versions
  end

  def first_line(*command)
    stdout, _stderr, status = Open3.capture3(*command)
    return nil unless status.success?

    line = stdout.lines.map(&:strip).reject(&:empty?).first
    line unless line.to_s.empty?
  rescue Errno::ENOENT
    nil
  end

  def wsl_available?
    _stdout, _stderr, status = Open3.capture3("wsl", "-e", "bash", "-lc", "true")
    status.success?
  rescue Errno::ENOENT
    false
  end

  def build(root: root_default)
    catalog = JSON.parse(File.read(File.join(root, "rails_formal/assurance/issues.json"), encoding: "utf-8"))
    contracts = JSON.parse(File.read(File.join(root, "rails_formal/assurance/criterion_contracts.json"), encoding: "utf-8"))
    resolution = JSON.parse(File.read(File.join(root, "rails_formal/assurance/resolution.json"), encoding: "utf-8"))
    audit = JSON.parse(File.read(File.join(root, "rails_formal/assurance/audit_findings.json"), encoding: "utf-8"))
    snapshot = JSON.parse(File.read(File.join(root, "rails_formal/assurance/github_issue_state.json"), encoding: "utf-8"))
    tool_versions = observed_tool_versions(root: root)

    issues = catalog.fetch("issues").select { |issue| TARGET_ISSUES.include?(issue.fetch("number")) }
    matrix_issues = issues.to_h do |issue|
      number = issue.fetch("number")
      entry = resolution.fetch("issues").fetch(number.to_s)
      criteria = issue.fetch("criterion_ids").each_with_index.to_h do |id, index|
        contract = contracts.fetch("criteria").fetch(id)
        status = entry.fetch("criteria").fetch(index)
        evidence = Array(entry["evidence"]).select do |item|
          Array(item["supported_criteria"]).include?(id)
        end
        rows = evidence.map { |item| evidence_row(item, root: root) }
        gap = if COMPLETED_STATUSES.include?(status)
                nil
              else
                gap_reason(id)
              end
        [id, {
          "body_id" => contract.fetch("body_id"),
          "kind" => contract["kind"],
          "mandatory" => contract["mandatory"],
          "status" => status,
          "expected_proposition" => contract.fetch("expected_proposition"),
          "expected_proposition_sha256" => sha256(contract.fetch("expected_proposition")),
          "contract_sha256" => RailsFormal::Assurance.canonical_contract_sha256(contract),
          "evidence" => rows,
          "gap" => gap
        }]
      end
      [number.to_s, {
        "title" => issue.fetch("title"),
        "ledger_status" => entry.fetch("status"),
        "github_state" => snapshot.fetch("issues").find { |record| record.fetch("number") == number }&.fetch("state", nil),
        "audit_verdict" => audit.dig("issues", number.to_s, "verdict"),
        "criteria" => criteria
      }]
    end

    {
      "schema_version" => 1,
      "kind" => "rails_formal_g_gate_matrix",
      "generated_at" => Time.now.utc.iso8601,
      "head" => git(root, "rev-parse", "HEAD"),
      "branch" => git(root, "rev-parse", "--abbrev-ref", "HEAD"),
      "source" => {
        "catalog_sha256" => file_sha256(File.join(root, "rails_formal/assurance/issues.json")),
        "contracts_sha256" => file_sha256(File.join(root, "rails_formal/assurance/criterion_contracts.json")),
        "resolution_sha256" => file_sha256(File.join(root, "rails_formal/assurance/resolution.json")),
        "audit_sha256" => file_sha256(File.join(root, "rails_formal/assurance/audit_findings.json")),
        "snapshot_sha256" => file_sha256(File.join(root, "rails_formal/assurance/github_issue_state.json"))
      },
      "tool_versions" => tool_versions,
      "required_tools" => REQUIRED_TOOLS.transform_keys(&:to_s),
      "issues" => matrix_issues
    }
  end

  def evidence_row(item, root:, record: nil)
    execution = item["execution"]
    row = {
      "id" => item["id"],
      "kind" => item["kind"],
      "path" => item["path"],
      "command" => item["command"],
      "result" => item["result"],
      "sha256" => item["sha256"],
      "commit" => item["commit"],
      "supported_criteria" => Array(item["supported_criteria"])
    }
    if item["kind"] == "document"
      row["document"] = { "path" => item["path"], "sha256" => item["sha256"] }
      return row
    end
    return row unless execution.is_a?(Hash)

    artifact = RailsFormal::Assurance.resolve_inside(root, execution.fetch("path"))
    record ||= File.file?(artifact) ? JSON.parse(File.read(artifact, encoding: "utf-8")) : {}
    row.merge(
      "execution" => {
        "path" => execution["path"],
        "sha256" => execution["sha256"],
        "command" => execution["command"],
        "result" => execution["result"],
        "exit_code" => execution["exit_code"],
        "commit" => execution["commit"],
        "input" => execution["input"],
        "input_sha256" => execution["input_sha256"],
        "dependencies_sha256" => dependencies_sha256(execution["dependencies"]),
        "dependency_count" => Array(execution["dependencies"]).length,
        "structured_result" => record["structured_result"],
        "stdout_sha256" => record["stdout_sha256"],
        "stderr_sha256" => record["stderr_sha256"],
        "toolchain" => record["toolchain"],
        "tool_versions" => recorded_tool_versions(record),
        "environment" => record["environment"] || {}
      }
    )
  end

  def recorded_tool_versions(record)
    # --tool-version alone is a declaration. Only --probe-tool records a measurement.
    declared = record["tool_versions"] || {}
    measured = record["probed_tool_versions"] || {}
    versions = declared.slice("kani", "cbmc", "z3", "quint", "quint_wsl").select do |name, version|
      version.is_a?(String) && version.match?(/\A\d+\.\d+\.\d+\z/) && measured[name] == version
    end
    versions["ruby"] ||= record.dig("toolchain", "ruby")
    lean = record.dig("toolchain", "lean").to_s
    versions["lean"] ||= lean[/v?(\d+\.\d+\.\d+)/, 1] || lean unless lean.empty?
    # A configured path or fixture version cannot identify the executable
    # used by a historical process. Never backfill from the verifying host.
    versions.select { |_, version| version.is_a?(String) && !version.strip.empty? }
  end

  def gap_reason(id)
    suffix = id.split(".", 2).last
    GAP_REASONS[suffix] || GAP_REASONS[id] || "No completed evidence is recorded in resolution.json."
  end

  def verify!(matrix, root: root_default)
    catalog = JSON.parse(File.read(File.join(root, "rails_formal/assurance/issues.json"), encoding: "utf-8"))
    contracts = JSON.parse(File.read(File.join(root, "rails_formal/assurance/criterion_contracts.json"), encoding: "utf-8"))
    resolution = JSON.parse(File.read(File.join(root, "rails_formal/assurance/resolution.json"), encoding: "utf-8"))

    raise "matrix kind is wrong" unless matrix["kind"] == "rails_formal_g_gate_matrix"
    raise "matrix schema is wrong" unless matrix["schema_version"] == 1

    expected_source = {
      "catalog_sha256" => file_sha256(File.join(root, "rails_formal/assurance/issues.json")),
      "contracts_sha256" => file_sha256(File.join(root, "rails_formal/assurance/criterion_contracts.json")),
      "resolution_sha256" => file_sha256(File.join(root, "rails_formal/assurance/resolution.json")),
      "audit_sha256" => file_sha256(File.join(root, "rails_formal/assurance/audit_findings.json")),
      "snapshot_sha256" => file_sha256(File.join(root, "rails_formal/assurance/github_issue_state.json"))
    }
    raise "matrix is stale: source digests do not match the checked-in ledger" unless
      matrix["source"] == expected_source

    observed = observed_tool_versions(root: root)
    raise "matrix tool versions are stale or incomplete" unless matrix.fetch("tool_versions") == observed

    issues = catalog.fetch("issues").select { |issue| TARGET_ISSUES.include?(issue.fetch("number")) }
    raise "matrix target issue set is wrong" unless
      matrix.fetch("issues").keys.sort == issues.map { |issue| issue.fetch("number").to_s }.sort

    bindings = []
    issues.each do |issue|
      number = issue.fetch("number")
      entry = resolution.fetch("issues").fetch(number.to_s)
      matrix_issue = matrix.fetch("issues").fetch(number.to_s)
      raise "issue ##{number}: title mismatch" unless matrix_issue["title"] == issue["title"]
      raise "issue ##{number}: ledger status mismatch" unless
        matrix_issue["ledger_status"] == entry["status"]
      expected_ids = issue.fetch("criterion_ids")
      raise "issue ##{number}: criterion ids mismatch" unless matrix_issue.fetch("criteria").keys == expected_ids

      expected_ids.each_with_index do |id, index|
        row = matrix_issue.fetch("criteria").fetch(id)
        contract = contracts.fetch("criteria").fetch(id)
        status = entry.fetch("criteria").fetch(index)
        raise "issue ##{number}: #{id} status mismatch" unless row["status"] == status
        raise "issue ##{number}: #{id} expected proposition mismatch" unless
          row["expected_proposition"] == contract["expected_proposition"] &&
          row["expected_proposition_sha256"] == sha256(contract["expected_proposition"])
        raise "issue ##{number}: #{id} contract digest mismatch" unless
          row["contract_sha256"] == RailsFormal::Assurance.canonical_contract_sha256(contract)

        if COMPLETED_STATUSES.include?(status)
          raise "issue ##{number}: #{id} has no evidence binding" if Array(row["evidence"]).empty?
          raise "issue ##{number}: #{id} has an unresolved gap" unless row["gap"].nil?

          bindings << [issue, id, row, contract, entry]
        else
          raise "issue ##{number}: #{id} is #{status} but carries evidence" unless Array(row["evidence"]).empty?
          raise "issue ##{number}: #{id} is #{status} without an explicit gap" if row["gap"].to_s.strip.empty?
        end
      end
    end

    g4 = matrix.fetch("issues").values.flat_map { |issue| issue.fetch("criteria").to_a }.select do |id, _row|
      id.end_with?(".G4")
    end.to_h
    raise "G4 matrix is incomplete" unless g4.length == TARGET_ISSUES.length

    g4.each do |id, row|
      number = id.split(".").first.to_i
      case row["status"]
      when "not_run"
        raise "issue ##{number}: G4 not_run needs an explicit gap" if row["gap"].to_s.strip.empty?
        unless REJECTED_G4.include?(number)
          raise "issue ##{number}: only a rejected issue may keep G4 not_run"
        end
      when "tested"
        kinds = Array(row["evidence"]).map { |item| item["kind"] }
        unless kinds.include?("document") && kinds.include?("test")
          raise "issue ##{number}: tested G4 needs document and test evidence"
        end
        raise "issue ##{number}: rejected G4 must remain not_run" if REJECTED_G4.include?(number)
      else
        raise "issue ##{number}: G4 has unsupported status #{row['status'].inspect}"
      end
    end

    # Check coverage across the entire ledger before reading any run artifact.
    # A stale early run must not mask a dropped or repeated witness elsewhere.
    bindings.each do |issue, id, row, _, entry|
      expected = entry.fetch("evidence").select { |item| Array(item["supported_criteria"]).include?(id) }
      ids = row.fetch("evidence").map { |item| item.fetch("id") }
      unless ids.uniq == ids && ids.tally == expected.map { |item| item.fetch("id") }.tally
        raise "issue ##{issue.fetch('number')}: #{id} evidence ids mismatch"
      end
    end

    bindings.each do |issue, id, row, contract, entry|
      number = issue.fetch("number")
      row.fetch("evidence").each do |evidence|
        verify_evidence!(issue, id, evidence, contract, entry, root: root)
      end
      observed_tools = row.fetch("evidence").flat_map do |evidence|
        evidence.fetch("execution", {}).fetch("tool_versions", {}).keys
      end.uniq
      required_tools = id.end_with?(".G4", ".G5") ? %w[ruby] : REQUIRED_TOOLS.fetch(number)
      required_tools.each do |tool|
        raise "issue ##{number}: #{id} does not bind the #{tool} version" unless observed_tools.include?(tool)
      end
    end

    true
  end

  def verify_evidence!(issue, id, evidence, contract, entry, root:)
    number = issue.fetch("number")
    source = Array(entry["evidence"]).find { |item| item["id"] == evidence["id"] }
    raise "issue ##{number}: #{id} evidence #{evidence['id']} is not in resolution.json" unless source
    %w[kind path command result sha256 commit].each do |field|
      raise "issue ##{number}: #{id} evidence #{evidence['id']} #{field} mismatch" unless
        evidence[field] == source[field]
    end
    raise "issue ##{number}: #{id} evidence #{evidence['id']} does not declare the criterion" unless
      Array(source["supported_criteria"]).include?(id)

    if evidence["kind"] == "document"
      expected_documents = Array(contract["expected_documents"] || [contract["expected_document"]]).compact
      expected = expected_documents.find do |item|
        item["path"] == evidence["path"] && item["sha256"] == evidence["sha256"]
      end
      raise "issue ##{number}: #{id} document does not match the contract expected document" unless expected

      absolute = File.join(root, evidence.fetch("path"))
      raise "issue ##{number}: #{id} document is missing: #{evidence['path']}" unless File.file?(absolute)
      raise "issue ##{number}: #{id} document digest is stale" unless
        file_sha256(absolute) == evidence["sha256"]
      return true
    end

    execution = evidence.fetch("execution")
    expected_execution = source.fetch("execution")
    expected = RailsFormal::Assurance.expected_execution_for(contract, expected_execution)
    raise "issue ##{number}: #{id} evidence does not match the contract expected execution" unless expected

    # A local and a clean run may have the same input and command.
    { "kind" => source.fetch("kind"), "artifact_path" => expected_execution.fetch("path"),
      "artifact_sha256" => expected_execution.fetch("sha256") }.each do |field, actual|
      next unless expected.key?(field)
      raise "issue ##{number}: #{id} contract #{field} mismatch" unless expected[field] == actual
    end
    %w[path sha256 command result exit_code commit input input_sha256].each do |field|
      raise "issue ##{number}: #{id} artifact #{field} differs from ledger" unless
        execution.fetch(field).eql?(expected_execution.fetch(field))
    end
    artifact = RailsFormal::Assurance.resolve_inside(root, execution.fetch("path"))
    raise "issue ##{number}: #{id} artifact is missing: #{execution['path']}" unless File.file?(artifact)
    raise "issue ##{number}: #{id} artifact digest is stale" unless
      file_sha256(artifact) == execution["sha256"]
    record = JSON.parse(File.read(artifact, encoding: "utf-8"))
    %w[result command exit_code commit input input_sha256].each do |field|
      next if field == "command" && RailsFormal::Assurance.execution_command_matches?(record[field], execution[field])

      raise "issue ##{number}: #{id} run artifact #{field} mismatch" unless record[field] == execution[field]
    end
    raise "issue ##{number}: #{id} run artifact dependencies mismatch" unless
      record["dependencies"] == source.dig("execution", "dependencies")
    raise "issue ##{number}: #{id} execution is not passed" unless
      execution["result"] == "passed" && execution["exit_code"].eql?(0)
    result = RailsFormal::Assurance.structured_result(record)
    raise "issue ##{number}: #{id} structured result is not passed" unless result["status"] == "passed"
    raise "issue ##{number}: #{id} structured result has skips" if result["skips"].to_i.positive?

    projected = evidence_row(source, root: root, record: record).fetch("execution")
    raise "issue ##{number}: #{id} execution metadata differs from artifact" unless execution.eql?(projected)
    versions = execution.fetch("tool_versions")
    raise "issue ##{number}: #{id} does not bind the ruby version" if versions["ruby"].to_s.strip.empty?

    true
  end

  def git(root, *arguments)
    output, _stderr, status = Open3.capture3("git", *arguments, chdir: root)
    raise "git #{arguments.join(' ')} failed" unless status.success?

    output.strip
  end

  def write(matrix, path)
    File.write(path, JSON.pretty_generate(matrix) + "\n", encoding: "utf-8")
    path
  end
end

if $PROGRAM_NAME == __FILE__
  command = ARGV.shift
  options = { root: AssuranceGateMatrix.root_default }
  case command
  when "build", "verify"
    OptionParser.new do |parser|
      parser.banner = "Usage: assurance_gate_matrix.rb {build|verify} [--root PATH] [--input PATH] [--output PATH]"
      parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
      parser.on("--input PATH") { |value| options[:input] = File.expand_path(value) }
      parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
    end.parse!
  else
    warn "Usage: assurance_gate_matrix.rb {build|verify} [--root PATH] [--input PATH] [--output PATH]"
    exit 2
  end

  begin
    if command == "build"
      matrix = AssuranceGateMatrix.build(root: options.fetch(:root))
      if options[:output]
        AssuranceGateMatrix.write(matrix, options.fetch(:output))
        puts "wrote #{options[:output]}"
      else
        puts JSON.pretty_generate(matrix)
      end
    else
      input = options[:input] ||
              File.join(options.fetch(:root), "rails_formal/assurance/g_gate_matrix.json")
      matrix = JSON.parse(File.read(input, encoding: "utf-8"))
      AssuranceGateMatrix.verify!(matrix, root: options.fetch(:root))
      puts "g-gate matrix verified: #{matrix.fetch('issues').length} issues, " \
           "#{matrix.fetch('issues').values.sum { |issue| issue.fetch('criteria').length }} criteria"
    end
  rescue StandardError => error
    warn "assurance_gate_matrix: #{error.message}"
    exit 1
  end
end
