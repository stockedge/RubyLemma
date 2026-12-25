#!/usr/bin/env ruby
# frozen_string_literal: true

# #21 / #60 evidence verifier. It runs the dependency audit (signature,
# target-commit, certificate/proof, FFI-boundary, version, and output checks)
# and can additionally re-execute every attested native verifier argv through
# the recorded trusted runner.
#
# Usage:
#   ruby tools/verify_native_evidence.rb \
#     --contract test/fixtures/contracts/native_evidence/native_evidence_contract.json \
#     --lockfile test/fixtures/contracts/multi_gem.lock \
#     --native test/fixtures/contracts/native_evidence/native_evidence_verification.json \
#     --reexecute
require "digest"
require "json"
require "optparse"
require_relative "../lib/rails_formal/dependency_registry"
require_relative "../lib/rails_formal/native_contract"

options = { root: Dir.pwd }
OptionParser.new do |parser|
  parser.banner = "Usage: verify_native_evidence.rb --contract CONTRACT.json --lockfile Gemfile.lock [--native NATIVE.json] [--root PATH] [--target-commit SHA] [--trust-store PATH] [--reexecute] [--output PATH]"
  parser.on("--contract PATH") { |value| options[:contract] = File.expand_path(value) }
  parser.on("--lockfile PATH") { |value| options[:lockfile] = File.expand_path(value) }
  parser.on("--native PATH") { |value| options[:native] = File.expand_path(value) }
  parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
  parser.on("--target-commit SHA") { |value| options[:target_commit] = value }
  parser.on("--trust-store PATH") { |value| options[:trust_store] = File.expand_path(value) }
  parser.on("--reexecute") { options[:reexecute] = true }
  parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
end.parse!
raise OptionParser::MissingArgument, "--contract is required" unless options[:contract]
raise OptionParser::MissingArgument, "--lockfile is required" unless options[:lockfile]

root = options.fetch(:root)
contract = JSON.parse(File.read(options.fetch(:contract), encoding: "utf-8"))
native = options[:native] ? JSON.parse(File.read(options.fetch(:native), encoding: "utf-8")) : nil
report = begin
  RailsFormal::DependencyRegistry.audit(
    contract: contract, lockfile: options.fetch(:lockfile), native_registry: native, root: root,
    target_commit: options[:target_commit], trust_store: options[:trust_store]
  )
rescue RailsFormal::DependencyRegistry::InvalidRegistry => error
  { "status" => "invalid", "dependencies" => [], "issues" => [error.message] }
end

reexecution = []
replay_issues = []
if options[:reexecute] && report.fetch("status") == "invalid"
  replay_issues << "dependency audit failed"
elsif options[:reexecute]
  audited = report.fetch("dependencies").select { |entry| entry["native_verification"] }
  ids = Array(native&.fetch("dependencies", nil)).map { |entry| entry["id"] }
  replay_issues << "dependency audit failed" unless report.fetch("status") == "registered"
  replay_issues << "no native dependencies to replay" if ids.empty?
  unless ids.uniq == ids && ids.sort == audited.map { |entry| entry.fetch("id") }.sort
    replay_issues << "native dependencies differ from the audited set"
  end

  # Read the exact signed bytes once and validate the entire batch before starting any runner.
  if replay_issues.empty?
    batch = audited.filter_map do |entry|
      check = entry.fetch("native_verification")
      reference = check["attestation"]
      unless check["external_evidence_valid"] && check["real_execution"] &&
             reference.is_a?(Hash) && reference["signature_status"] == "verified"
        replay_issues << "#{entry.fetch('id')}: missing verified external evidence"
        next
      end
      bytes = File.binread(File.expand_path(reference.fetch("path"), root))
      unless Digest::SHA256.hexdigest(bytes) == reference.fetch("sha256")
        replay_issues << "#{entry.fetch('id')}: attestation changed after audit"
        next
      end
      [entry.fetch("id"), JSON.parse(bytes)]
    rescue SystemCallError, JSON::ParserError, KeyError
      replay_issues << "#{entry.fetch('id')}: cannot read audited attestation"
      nil
    end
    if replay_issues.empty?
      executor = RailsFormal::NativeContract.wsl_executor
      batch.each do |id, attestation|
        result = RailsFormal::NativeContract.reexecute(attestation: attestation, executor: executor, root: root)
        reexecution << { "id" => id, "result" => result }
      end
    end
  end
end

output = {
  "schema_version" => 1,
  "kind" => "rails_formal_native_evidence_verification",
  "audit" => report,
  "reexecution" => reexecution,
  "reexecution_issues" => replay_issues,
  "status" => if report.fetch("status") == "registered" && replay_issues.empty? &&
                 reexecution.all? { |item| item.dig("result", "status") == "matched" }
                "verified"
              else
                "failed"
              end
}
if options[:output]
  File.write(options[:output], JSON.pretty_generate(output) + "\n")
else
  puts JSON.pretty_generate(output)
end
exit(output.fetch("status") == "verified" ? 0 : 3)
