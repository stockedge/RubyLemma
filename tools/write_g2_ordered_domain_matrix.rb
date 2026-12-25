#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "open3"
require "rbconfig"
require_relative "../lib/rails_formal/g2_ordered_domain_acceptance_matrix"

root = File.expand_path("..", __dir__)
output = File.expand_path(ARGV.fetch(0, "rails_formal/evidence/g2_ordered_domain_acceptance_matrix.json"), root)
matrix = RailsFormal::G2OrderedDomainAcceptanceMatrix.build_matrix
validator = RailsFormal::G2OrderedDomainAcceptanceMatrix

probe_path = File.join(root, "tools", "g2_real_runtime_probe.rb")
probe_command = [RbConfig.ruby, "tools/g2_real_runtime_probe.rb"]
stdout, stderr, status = Open3.capture3(RbConfig.ruby, probe_path, chdir: root)
probe_exit_code = status.exitstatus || 1

observation = begin
  parsed = JSON.parse(stdout.to_s.dup.force_encoding(Encoding::UTF_8))
  parsed.is_a?(Hash) ? parsed : nil
rescue JSON::ParserError
  nil
end

unless observation &&
       observation["kind"] == validator::REAL_RUNTIME_OBSERVATION_KIND &&
       observation["schema_version"] == validator::SCHEMA_VERSION
  observation = {
    "schema_version" => validator::SCHEMA_VERSION,
    "kind" => validator::REAL_RUNTIME_OBSERVATION_KIND,
    "status" => "failed",
    "exit_code" => probe_exit_code.zero? ? 1 : probe_exit_code,
    "reason" => "real-runtime probe output was not valid observation JSON (exit #{probe_exit_code})",
    "probe_command" => probe_command,
    "executed_command" => nil,
    "executed_command_exit_code" => nil,
    "versions" => {},
    "rails_application_booted" => false,
    "native_extension" => { "loaded" => false, "features" => [] },
    "databases" => {},
    "quint" => { "executed" => false, "status" => "not_run" },
    "domains" => [],
    "all_domain_checks_passed" => false,
    "attempted_runtimes" => [],
    "limitations" => ["Real-runtime probe did not produce parseable structured evidence."]
  }
  stderr_text = stderr.to_s.dup.force_encoding(Encoding::UTF_8).strip
  observation["child_stderr"] = stderr_text unless stderr_text.empty?
end

observation["probe_exit_code"] = probe_exit_code
observation["probe_command"] = probe_command unless observation["probe_command"].is_a?(Array)

if observation["status"] == "executed"
  consistent = probe_exit_code.zero? &&
               observation["exit_code"] == 0 &&
               observation["executed_command_exit_code"] == 0 &&
               observation["all_domain_checks_passed"] == true
  unless consistent
    observation["status"] = "failed"
    observation["reason"] = "probe reported executed but process/exit/check consistency failed"
    observation["exit_code"] = probe_exit_code.zero? ? 1 : probe_exit_code
  end
elsif probe_exit_code.zero?
  observation["status"] = "failed"
  observation["reason"] = "probe exited 0 without status executed"
  observation["exit_code"] = 1
end

matrix = validator.attach_real_runtime_observation(matrix, observation)
validator.validate_matrix!(matrix)
File.write(output, JSON.pretty_generate(matrix) + "\n", encoding: "utf-8")
claims = matrix.fetch("runtime_claim")
puts "G2_MATRIX=#{output} DOMAINS=#{matrix['domain_count']} KIND=#{matrix['execution_kind']} " \
     "REAL_RUNTIME=#{matrix.dig('real_runtime_observation', 'status')} " \
     "REAL_RAILS=#{claims['real_rails_executed']} REAL_DB=#{claims['real_db_executed']} " \
     "NATIVE_EXT=#{claims['native_extension_executed']} QUINT=#{claims['quint_executed']} " \
     "EVIDENCE_LEVEL=#{claims['evidence_level']}"
