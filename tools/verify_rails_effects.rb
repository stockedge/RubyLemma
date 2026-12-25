#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "tmpdir"
require "optparse"
require_relative "rspec_to_quint"
require_relative "../rails_example/app/effects/leave_effects"

SUPPORTED = %w[initial create_request approve expect_status expect_used].freeze
path = ARGV.fetch(0) { abort "Usage: ruby tools/verify_rails_effects.rb SPEC_FILE" }
document = RSpecToQuint.parse(path)
unsupported = document.fetch("scenarios").flat_map do |scenario|
  scenario.fetch("actions").map { |action| action.fetch("type") }.uniq - SUPPORTED
end.uniq
abort "unsupported Rails/RSpec effects: #{unsupported.join(', ')}" unless unsupported.empty?

document.fetch("scenarios").each do |scenario|
  scenario.fetch("actions").each do |action|
    next unless action.fetch("type") == "create_request"

    unless [1, 2].include?(action.fetch("request_id")) && action.fetch("employee_id") == 1 && action.fetch("actor_id") == 1
      abort "unsupported Rails create_request mapping in #{scenario.fetch('name')}: " \
            "request_id must be 1 or 2 and actor_id/employee_id must both be the modeled owner 1"
    end
  end
end

quint_bin = ENV.fetch("QUINT_BIN", "quint")
abort "QUINT_BIN not found: #{quint_bin}" unless system(quint_bin, "--version", out: File::NULL, err: File::NULL)
document.fetch("scenarios").each_with_index do |scenario, index|
  quint_path = File.join(Dir.tmpdir, "rails-effects-#{Process.pid}-#{index}.qnt")
  File.write(quint_path, RSpecToQuint.emit_quint("scenarios" => [scenario]))
  typecheck_ok = system(quint_bin, "typecheck", quint_path)
  File.delete(quint_path) if File.exist?(quint_path)
  abort "Quint typecheck failed for scenario #{scenario.fetch('name')}" unless typecheck_ok
end

puts JSON.pretty_generate(
  "result" => "static_subset_and_typecheck_only",
  "source" => path,
  "scenarios" => document.fetch("scenarios").map { |scenario| { "name" => scenario.fetch("name"), "operations" => scenario.fetch("actions").map { |a| a.fetch("type") } } },
  "allowed_effect_alphabet" => LeaveEffects::EFFECTS,
  "lean_contract_traces" => RailsEffectContract::TRACES.keys,
  "unsupported" => %w[arbitrary_sql joins_subqueries_savepoints transaction_rollback callbacks_external_jobs_mailers_cache_writes_concurrent_isolation_time_randomness],
  "note" => "This command validates static extraction and Quint typechecking only. Rails SQL observations are compared with Lean's abstract trace separately during selected Rails replays; neither step proves arbitrary Ruby/Rails/SQL semantic equivalence."
)
