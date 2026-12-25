# frozen_string_literal: true

require "json"
require "time"
require_relative "../lib/rails_formal/rspec_expectation_extractor"

repo_root = File.expand_path("..", __dir__)
unseen_specs = %w[
  rails_example/spec/leave_approval_spec.rb
  rails_example/spec/rails_leave_approval_spec.rb
]

reports = unseen_specs.map do |rel|
  res = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(
    spec_path: File.join(repo_root, rel),
    repo_root: repo_root
  )
  exps = res.fetch("expectations")
  {
    "spec_rel_path" => rel,
    "source_digest" => res["source_digest"],
    "runtime_passed" => res.dig("runtime_probe", "passed"),
    "rspec_summary" => res.dig("runtime_probe", "rspec_summary"),
    "total_expectations" => exps.length,
    "extracted_count" => exps.count { |e| e["extraction_status"] == "extracted" },
    "unsupported_count" => exps.count { |e| e["extraction_status"] != "extracted" },
    "passed_expectations" => exps.count { |e| e["execution_status"] == "passed" },
    "failed_expectations" => exps.count { |e| e["execution_status"] == "failed" },
    "unsupported_reasons" => exps.select { |e| e["extraction_status"] != "extracted" }.map { |e| e["unsupported_reason"] }.uniq
  }
end

out = {
  "schema_version" => 1,
  "kind" => "rails_formal_work8_unseen_rails_spec_evaluation",
  "evaluated_at" => Time.now.utc.iso8601,
  "verifier_modified_for_target" => false,
  "counted_as_unknown_oss_defect_discovery" => false,
  "reports" => reports
}

out_path = File.join(repo_root, "rails_formal", "evidence", "work8_unseen_rails_spec_eval.json")
File.write(out_path, JSON.pretty_generate(out) + "\n", encoding: "utf-8")
reports.each do |r|
  puts "SPEC=#{r['spec_rel_path']} RUNTIME_PASS=#{r['runtime_passed']} TOTAL=#{r['total_expectations']} EXTRACTED=#{r['extracted_count']} UNSUP=#{r['unsupported_count']} PASSED=#{r['passed_expectations']}"
end
