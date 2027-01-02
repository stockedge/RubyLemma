# frozen_string_literal: true

require "open3"
require_relative "../lib/ml50/adapters"
require_relative "../lib/ml50/lean_audit"
require_relative "../lib/ml50/profile_evidence"

root = File.expand_path("..", __dir__)
Dir.chdir(root)
command = [ML50::Adapters::PYTHON_BIN, "-I", "-B", "tools/ml50_ruby.py"]
output, errors, status = Open3.capture3(*command)
abort errors unless status.success? && errors.empty?
report = JSON.parse(output)
lines = report.delete("audit")
names = %w[source_matches same_day leap_century ruby_truth ruby_division policy_fee overridden balance_bound]
axioms, statements = ML50::LeanAudit.consume(lines, names, namespace: "ML50.ExtendedIR.RubyLeave")
abort "unexpected Lean output" unless lines.empty?
report.merge!("axioms" => axioms, "statements" => statements, "command" => ["python", *command.drop(1)],
              "tcb" => %w[CRuby Prism RBS Date ML50RubyAdapter RubyCore lean_ruby CPython Lean.kernel Lean.runtime Ruby],
              "trust" => "local differential, no signed release attestation")
ML50::ProfileEvidence.bind!(report, 125)
puts JSON.generate(report)
