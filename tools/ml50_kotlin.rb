# frozen_string_literal: true

require "open3"
require_relative "../lib/ml50/adapters"
require_relative "../lib/ml50/lean_audit"
require_relative "../lib/ml50/profile_evidence"

command = [ML50::Adapters::PYTHON_BIN, "-I", "-B", "tools/ml50_kotlin.py"]
output, errors, status = Open3.capture3(*command)
abort errors unless status.success? && errors.empty?
report = JSON.parse(output)
lines = report.delete("audit")
names = %w[source_matches null_short_circuit only_null int_range admin_access guest_denied reader_policy reader_access admin_wrap guest_wrap reorder_reader]
axioms, statements = ML50::LeanAudit.consume(lines, names, namespace: "ML50.ExtendedIR.Kotlin")
abort "unexpected Lean output" unless lines.empty?
report.merge!("axioms" => axioms, "statements" => statements, "command" => ["python", *command.drop(1)],
              "tcb" => %w[Kotlin JVM javap CPython Lean.kernel Lean.runtime Ruby],
              "trust" => "local differential, no signed release attestation")
ML50::ProfileEvidence.bind!(report, 137)
puts JSON.generate(report)
