#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "tempfile"

root = File.expand_path("..", __dir__)
contract_path = File.expand_path(ARGV.fetch(0, "rails_example/formal/refinement.json"), root)
contract = JSON.parse(File.read(contract_path))
abort "unsupported refinement contract version" unless contract.fetch("schema_version") == 1

# Review the complete mapping, including claims, assumptions, declaration names
# and source pins. A replacement contract cannot authorize its own projection.
reviewed_digest = "91e2948ec947051b692e0c870084fa62b575724014d67e8168063b5398c7ac68"
contract_digest = Digest::SHA256.hexdigest(JSON.generate(contract))
abort "unreviewed refinement contract or proof binding" unless contract_digest == reviewed_digest

qnt_relative = "rails_example/quint/rails_core.qnt"
qnt = File.read(File.join(root, qnt_relative))
contract.fetch("abstract_state").each_key do |field|
  pattern = /^\s*(?:var|(?:pure\s+)?val)\s+#{Regexp.escape(field)}\s*(?::|=)/
  abort "abstract state field #{field} is absent from the Quint model" unless qnt.match?(pattern)
end

controller_relative = "rails_example/app/controllers/rails_leave_requests_controller.rb"
controller = File.read(File.join(root, controller_relative))
contract.fetch("operations").each do |name, operation|
  next unless operation["controller"]

  method = operation.fetch("controller").split("#").last
  abort "controller operation #{name} (#{method}) is absent" unless controller.match?(/^\s*def #{Regexp.escape(method)}\b/)
end

effect_relative = contract.fetch("effect_contract")
effects = JSON.parse(File.read(File.join(root, effect_relative)))
alphabet = effects.fetch("alphabet")
effects.fetch("traces").each do |name, trace|
  abort "effect trace #{name} uses an unknown event" unless (trace - alphabet).empty?
  abort "effect trace #{name} has an open transaction" if trace.count("transaction_begin") != trace.count("transaction_commit")
end

contract.fetch("runtime_evidence").each do |relative|
  abort "runtime evidence source is missing: #{relative}" unless File.file?(File.join(root, relative))
end

bindings = contract.fetch("proof_bindings")
lean_bindings = [{ "lean_module" => bindings.fetch("lean_module"), "lean_theorems" => bindings.fetch("lean_theorems") }] +
  Array(bindings["additional_lean_bindings"])

lean_bindings.each do |entry|
  mod = entry.fetch("lean_module")
  abort "invalid Lean module name" unless mod.match?(/\A[A-Z][A-Za-z0-9_]*(?:\.[A-Z][A-Za-z0-9_]*)*\z/)
  theorems = entry.fetch("lean_theorems")
  abort "refinement contract needs at least one Lean theorem binding" unless theorems.is_a?(Array) && !theorems.empty?
  theorems.each do |theorem|
    abort "invalid Lean theorem name #{theorem.inspect}" unless theorem.match?(/\A[A-Z][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_']*)+\z/)
  end
end

bound_files = (
  lean_bindings.map { |entry| "#{entry.fetch('lean_module').tr('.', '/')}.lean" } +
  [
    bindings.fetch("runtime_trace_checker"),
    bindings.fetch("rails_replayer"),
    bindings.fetch("trace_adapter"),
    qnt_relative,
    controller_relative,
    effect_relative,
    contract.fetch("proof_target"),
    "Rails/TraceRefinement.lean",
    "Rails/QuintCorrespondence.lean",
    "Rails/ApplicationWorld.lean",
    "test/fixtures/contracts/rails_sql_differential.json",
    "Rails/EffectTargetTypes.lean",
    "rails_example/formal/effect_boundaries.json",
    "lib/rails_formal/effect_target_extractor.rb",
    "tools/generate_effect_target_lean.rb",
    "lean-toolchain",
    *contract.fetch("runtime_evidence"),
    *Array(contract["generated_ast"])
  ]
).uniq
bound_files.each do |relative|
  abort "proof binding source is missing: #{relative}" unless File.file?(File.join(root, relative))
end

contract.fetch("assumptions").each { |item| abort "empty refinement assumption" if item.strip.empty? }
contract.fetch("observations").each do |item|
  abort "unknown observation #{item}" unless item.is_a?(String) && !item.empty?
end

# Hash the LF-normalized bytes so a Windows checkout and a Linux CI checkout
# agree; the reviewed artifact is the repository blob, not the local EOL style.
digests = bound_files.to_h do |relative|
  content = File.binread(File.join(root, relative)).gsub("\r\n", "\n")
  [relative, Digest::SHA256.hexdigest(content)]
end
expected = contract.fetch("expected_source_sha256")
mismatch = (expected.keys | digests.keys).reject { |path| expected[path] == digests[path] }
abort "bound source digest changed: #{mismatch.join(', ')}" unless mismatch.empty?

modules = lean_bindings.map { |entry| entry.fetch("lean_module") }.uniq
build_log, build_status = Open3.capture2e("lake", "build", "--wfail", *modules, chdir: root)
abort "Lean refinement modules failed to rebuild: #{build_log}" unless build_status.success?

Tempfile.create(["rails-refinement-contract", ".lean"]) do |lean_file|
  lean_bindings.each { |entry| lean_file.write("import #{entry.fetch('lean_module')}\n") }
  lean_bindings.each do |entry|
    entry.fetch("lean_theorems").each { |theorem| lean_file.write("#check #{theorem}\n") }
  end
  lean_file.close
  stdout, stderr, status = Open3.capture3("lake", "env", "lean", lean_file.path, chdir: root)
  stdout = stdout.dup.force_encoding(Encoding::UTF_8)
  stderr = stderr.dup.force_encoding(Encoding::UTF_8)
  unless status.success?
    warn stdout
    warn stderr
    abort "Lean refinement theorem binding failed to compile"
  end
end

puts JSON.generate(status: "contract_valid", binding_status: "pinned",
                   contract_sha256: contract_digest, property_scope: contract.fetch("property_scope"),
                   abstract_fields: contract.fetch("abstract_state"),
                   observations: contract.fetch("observations"), operations: contract.fetch("operations"),
                   assumptions: contract.fetch("assumptions"), effect_trace_count: effects.fetch("traces").length,
                   proof_bindings: { lean_module: bindings.fetch("lean_module"),
                                     lean_theorems: bindings.fetch("lean_theorems"),
                                     additional_lean_bindings: bindings.fetch("additional_lean_bindings", []),
                                     runtime_trace_checker: bindings.fetch("runtime_trace_checker") },
                   bound_source_sha256: digests, claims: contract.fetch("claims"))
