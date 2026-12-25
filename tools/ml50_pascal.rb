# frozen_string_literal: true

require "open3"
require_relative "../lib/ml50/adapters"
require_relative "../lib/ml50/lean_audit"
require_relative "../lib/ml50/profile_evidence"

command = [ML50::Adapters::PYTHON_BIN, "-I", "-B", "tools/ml50_pascal.py"]
output, errors, status = Open3.capture3(*command)
abort errors unless status.success? && errors.empty?
report = JSON.parse(output)
lines = report.delete("audit")
names = %w[source_matches nil_first set_membership blocked_first charge_bounds discount_bounds quotient_range paid_iff reconstruct]
axioms, statements = ML50::LeanAudit.consume(lines, names, namespace: "ML50.ExtendedIR.Pascal")
abort "unexpected Lean output" unless lines.empty?
report.merge!("axioms" => axioms, "statements" => statements, "command" => ["python", *command.drop(1)],
              "tcb" => %w[FPC RTL linker CPython Lean.kernel Lean.runtime Ruby],
              "trust" => "local differential, no signed release attestation")
ML50::ProfileEvidence.bind!(report, 120)
puts JSON.generate(report)
