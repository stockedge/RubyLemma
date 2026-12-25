# frozen_string_literal: true

require "open3"
require_relative "../lib/ml50/adapters"
require_relative "../lib/ml50/lean_audit"
require_relative "../lib/ml50/profile_evidence"

command = [ML50::Adapters::PYTHON_BIN, "-I", "-B", "tools/ml50_ada.py"]
output, errors, status = Open3.capture3(*command)
abort errors unless status.success? && errors.empty?
report = JSON.parse(output)
lines = report.delete("audit")
names = %w[source_matches post_preserved wrong_answer_rejected subtype_failure precondition_failure next_ticket decision_spec reverse_predicate]
axioms, statements = ML50::LeanAudit.consume(lines, names, namespace: "ML50.ExtendedIR.Ada")
abort "unexpected Lean output" unless lines.empty?
report.merge!("axioms" => axioms, "statements" => statements, "command" => ["python", *command.drop(1)],
              "tcb" => %w[GNAT GCC libgnat CPython Lean.kernel Lean.runtime Ruby],
              "trust" => "local differential, no signed release attestation")
ML50::ProfileEvidence.bind!(report, 130)
puts JSON.generate(report)
