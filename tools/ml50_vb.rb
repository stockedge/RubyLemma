# frozen_string_literal: true

require "open3"
require_relative "../lib/ml50/adapters"
require_relative "../lib/ml50/lean_audit"
require_relative "../lib/ml50/profile_evidence"

command = [ML50::Adapters::PYTHON_BIN, "-I", "-B", "tools/ml50_vb.py"]
output, errors, status = Open3.capture3(*command)
abort errors unless status.success? && errors.empty?
report = JSON.parse(output)
lines = report.delete("audit")
names = %w[source_matches empty_equivalent binary_case absent_skips overflow_first zero_units minimum_overflow exact_half_bound division_distinct decision_correct]
axioms, statements = ML50::LeanAudit.consume(lines, names, namespace: "ML50.ExtendedIR.VisualBasic")
abort "unexpected Lean output" unless lines.empty?
report.merge!("axioms" => axioms, "statements" => statements,
              "command" => ["python", *command.drop(1)],
              "tcb" => %w[Roslyn Program.cs CPython dotnet Lean.kernel Lean.runtime Ruby],
              "trust" => "local differential, no signed release attestation")
ML50::ProfileEvidence.bind!(report, 116)
puts JSON.generate(report)
