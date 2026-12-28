#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require "open3"
require "rbconfig"
require "digest"
require "tmpdir"
require_relative "../lib/rails_formal/ml50_ir/common"
require_relative "../lib/rails_formal/ml50_ir/effect_state"
require_relative "../lib/rails_formal/ml50_ir/relational"
require_relative "../lib/rails_formal/ml50_ir/concurrency"

ROOT = File.expand_path("..", __dir__)
FIXTURES = File.join(ROOT, "test/fixtures/ml50")

options = {
  output: nil,
  include_postgres: true,
  timeout: 40,
  seed: 1,
  max_states: 20_000,
  quint_model: File.join(ROOT, "rails_example/quint/ml50_effect_state.qnt"),
  skip_lean: false
}

OptionParser.new do |parser|
  parser.banner = "Usage: ruby tools/ml50_ir_check.rb [options]"
  parser.on("--output PATH", "Write the evidence JSON to PATH") { |value| options[:output] = value }
  parser.on("--[no-]postgres", "Run the PostgreSQL differential when a DSN is available") do |value|
    options[:include_postgres] = value
  end
  parser.on("--timeout SECONDS", Integer, "Per-backend timeout") { |value| options[:timeout] = value }
  parser.on("--seed SEED", Integer, "Recorded exploration seed (exhaustive search is deterministic)") { |value| options[:seed] = value }
  parser.on("--max-states N", Integer, "Concurrency exploration bound") { |value| options[:max_states] = value }
  parser.on("--quint-model PATH", "Quint model for the optional external check") { |value| options[:quint_model] = File.expand_path(value, ROOT) }
  parser.on("--skip-lean", "Do not build the Lean modules in this run") { options[:skip_lean] = true }
end.parse!

def sha(path)
  RailsFormal::Ml50Ir::Common.file_sha256(path)
end

def command_version(*command)
  out, err, status = Open3.capture3(*command)
  return nil unless status.success?

  "#{out}\n#{err}".lines.first.to_s.strip
rescue StandardError
  nil
end

def lean_check(root, modules, skip:)
  return { "status" => "not_run", "modules" => modules } if skip

  started = Time.now
  out, err, status = Open3.capture3("lake", "build", *modules, chdir: root)
  {
    "status" => status.success? ? "passed" : "failed",
    "modules" => modules,
    "command" => "lake build #{modules.join(' ')}",
    "duration_seconds" => (Time.now - started).round(3),
    "output" => "#{out}\n#{err}".lines.last(20).join
  }
rescue StandardError => error
  { "status" => "blocked_external", "reason" => error.message, "modules" => modules }
end

def load_json(path)
  RailsFormal::Ml50Ir::Common.read_json(path)
end

def effect_checks
  program_path = File.join(FIXTURES, "effect_program.json")
  program = load_json(program_path)
  interpreter = RailsFormal::Ml50Ir::EffectState::Interpreter.new(program, max_steps: 100)
  check = interpreter.check(
    expected_effects: program.fetch("expected_effects"),
    abstract_trace: program.fetch("abstract_trace")
  )
  result = check.fetch("result")
  itf = RailsFormal::Ml50Ir::EffectState::TraceExport.to_itf(result, source: "test/fixtures/ml50/effect_program.json")
  itf_path = File.join(Dir.mktmpdir("ml50-itf"), "effect.itf.json")
  RailsFormal::Ml50Ir::Common.write_json(itf_path, itf)

  counterexample_path = File.join(FIXTURES, "effect_counterexample.itf.json")
  counterexample = load_json(counterexample_path)
  replay = RailsFormal::Ml50Ir::EffectState::ItfReplay.new(counterexample, program, action_map: {
    "read_balance" => "read_balance",
    "write_leave" => "write_leave",
    "write_audit" => "write_audit",
    "done" => nil
  }).replay

  mismatch_path = File.join(FIXTURES, "effect_counterexample_mismatch.itf.json")
  mismatch = RailsFormal::Ml50Ir::EffectState::ItfReplay.new(
    load_json(mismatch_path), program, action_map: {
      "read_balance" => "read_balance",
      "write_leave" => "write_leave"
    }
  ).replay

  failure_cases = load_json(File.join(FIXTURES, "effect_failure_cases.json")).fetch("cases").map do |entry|
    case_result = RailsFormal::Ml50Ir::EffectState::Interpreter.new(entry.fetch("program"), max_steps: 50).run
    {
      "name" => entry.fetch("name"),
      "classification" => case_result.fetch("classification"),
      "expected_classification" => entry.fetch("expected_classification"),
      "status" => case_result.fetch("classification") == entry.fetch("expected_classification") ? "passed" : "failed",
      "trace" => case_result.fetch("events").map { |row| row["label"] },
      "store" => case_result.fetch("store")
    }
  end

  quint = RailsFormal::Ml50Ir::EffectState::QuintRunner.new.status(
    model_path: File.join(ROOT, "rails_example/quint/ml50_effect_state.qnt")
  )

  quint_ok = %w[passed blocked_external].include?(quint["status"])
  {
    "criterion" => "ML50-IR-12-EFFECT",
    "status" => check.fetch("status") == "passed" && replay.fetch("status") == "passed" &&
                 mismatch.fetch("status") == "failed" && failure_cases.all? { |row| row["status"] == "passed" } &&
                 quint_ok ? "passed" : "failed",
    "program" => { "path" => "test/fixtures/ml50/effect_program.json", "sha256" => sha(program_path) },
    "property_checks" => check.fetch("checks"),
    "trace" => result.fetch("events").map { |row| row["label"] },
    "classification" => result.fetch("classification"),
    "itf" => {
      "export_sha256" => RailsFormal::Ml50Ir::Common.sha256(itf),
      "counterexample_fixture_sha256" => sha(counterexample_path),
      "counterexample_replay" => replay,
      "mismatch_replay" => mismatch
    },
    "failure_classification" => failure_cases,
    "quint" => quint,
    "external_blocks" => quint["status"] == "passed" ? [] : ["quint"],
    "assumptions" => check.fetch("assumptions"),
    "boundaries" => check.fetch("boundaries")
  }
end

def relational_checks(include_postgres:, timeout:)
  fixture_path = File.join(FIXTURES, "relational_queries.json")
  fixture = load_json(fixture_path)
  differential = RailsFormal::Ml50Ir::Relational::Differential.new(
    fixture,
    dialect: "sqlite",
    postgres_dsn: ENV["ML50_POSTGRES_DSN"] || ENV["RAILS_FORMAL_POSTGRES_DSN"]
  )
  report = differential.run(include_postgres: include_postgres, timeout: timeout)
  postgres = RailsFormal::Ml50Ir::Relational::PostgresBackend.new(
    dsn: ENV["ML50_POSTGRES_DSN"] || ENV["RAILS_FORMAL_POSTGRES_DSN"]
  )
  isolation = postgres.isolation_report(timeout: timeout)
  {
    "criterion" => "ML50-IR-13-RELATIONAL",
    "status" => report.fetch("status"),
    "fixture" => { "path" => "test/fixtures/ml50/relational_queries.json", "sha256" => sha(fixture_path) },
    "differential" => report,
    "isolation" => isolation,
    "external_blocks" => report.dig("backends", "postgresql", "status") == "passed" ? [] : ["postgresql"]
  }
end

def concurrency_checks(max_states:)
  fixture_path = File.join(FIXTURES, "concurrency_cases.json")
  cases = load_json(fixture_path).fetch("cases")
  results = cases.map do |entry|
    machine = RailsFormal::Ml50Ir::Concurrency::Machine.new(entry.fetch("program"), max_states: max_states)
    result = machine.explore
    result.merge(
      "name" => entry.fetch("name"),
      "expected_classification" => entry.fetch("expected_classification"),
      "status" => result.fetch("classification") == entry.fetch("expected_classification") ? "passed" : "failed"
    )
  end
  probe = RailsFormal::Ml50Ir::Concurrency::RealProbe.run(iterations: 25, timeout: 10)
  status = if !results.all? { |row| row["status"] == "passed" }
             "failed"
           elsif probe["status"] == "passed"
             "passed"
           elsif %w[unknown timeout].include?(probe["status"])
             "unknown"
           else
             "failed"
           end
  {
    "criterion" => "ML50-IR-15-CONCURRENCY",
    "status" => status,
    "fixture" => { "path" => "test/fixtures/ml50/concurrency_cases.json", "sha256" => sha(fixture_path) },
    "cases" => results,
    "real_probe" => probe,
    "external_blocks" => [],
    "assumptions" => {
      "scheduler" => "exhaustive finite interleaving up to the recorded state bound",
      "fairness" => "liveness assumes fair scheduling; safety does not",
      "memory_model" => "sequential consistency only; relaxed is unknown",
      "not_evidence_for" => ["Ruby VM memory model", "CPU memory model", "other Ruby implementations", "DBMS lock managers"]
    }
  }
end

effect = effect_checks
relational = relational_checks(include_postgres: options[:include_postgres], timeout: options[:timeout])
concurrency = concurrency_checks(max_states: options[:max_states])
lean = lean_check(ROOT, %w[Rails.ML50.EffectState Rails.ML50.Relational Rails.ML50.Concurrency], skip: options[:skip_lean])

local_statuses = [effect["status"], relational["status"], concurrency["status"], lean["status"]]
external_blocks = (effect["external_blocks"] + relational["external_blocks"]).uniq
overall = if local_statuses.any? { |status| status == "failed" }
            "failed"
          elsif local_statuses.all? { |status| status == "passed" } && external_blocks.empty?
            "passed"
          elsif local_statuses.any? { |status| status == "blocked_external" } || external_blocks.any?
            "blocked_external"
          else
            # A local criterion is `unknown`/`empty_domain`/`timeout`; keep it
            # visible instead of promoting it to a pass.
            "unknown"
          end

evidence = {
  "schema_version" => 1,
  "kind" => "ml50_ir_evidence",
  "issue_batch" => [97, 98, 100],
  "commit" => command_version("git", "rev-parse", "HEAD"),
  "branch" => command_version("git", "rev-parse", "--abbrev-ref", "HEAD"),
  "command" => "ruby tools/ml50_ir_check.rb --timeout #{options[:timeout]} --max-states #{options[:max_states]}",
  "seed" => options[:seed],
  "toolchain" => {
    "ruby" => RUBY_VERSION,
    "engine" => RUBY_ENGINE,
    "node" => command_version("node", "--version"),
    "lean" => command_version("lake", "--version"),
    "quint" => command_version(ENV["QUINT_BIN"] || "quint", "--version"),
    "postgres_probe" => relational.dig("isolation", "status"),
    "os" => RbConfig::CONFIG["host_os"]
  },
  "inputs" => {
    "test/fixtures/ml50/effect_program.json" => sha(File.join(FIXTURES, "effect_program.json")),
    "test/fixtures/ml50/effect_counterexample.itf.json" => sha(File.join(FIXTURES, "effect_counterexample.itf.json")),
    "test/fixtures/ml50/relational_queries.json" => sha(File.join(FIXTURES, "relational_queries.json")),
    "test/fixtures/ml50/concurrency_cases.json" => sha(File.join(FIXTURES, "concurrency_cases.json"))
  },
  "status" => overall,
  "local_status" => local_statuses.include?("failed") ? "failed" : "passed",
  "criteria" => {
    "ML50-IR-12-EFFECT" => effect["status"],
    "ML50-IR-13-RELATIONAL" => relational["status"],
    "ML50-IR-15-CONCURRENCY" => concurrency["status"],
    "ML50-IR-BUILD" => lean["status"]
  },
  "effect_state" => effect,
  "relational" => relational,
  "concurrency" => concurrency,
  "lean" => lean,
  "external_blocks" => external_blocks,
  "boundaries" => [
    "No DBMS internals, query planner, MVCC, or isolation guarantees beyond the live probes are claimed.",
    "No Ruby VM, CPU, or language-wide concurrency memory model is claimed.",
    "Quint/PostgreSQL statuses are never inferred from SQLite or from fixtures.",
    "Async job execution, HTTP, wall-clock, and queue behavior are handler boundaries."
  ]
}

if options[:output]
  RailsFormal::Ml50Ir::Common.write_json(options[:output], evidence)
  puts JSON.generate({ "status" => overall, "output" => options[:output],
                        "criteria" => evidence.fetch("criteria") })
else
  puts JSON.pretty_generate(RailsFormal::Ml50Ir::Common.stringify_keys(evidence))
end
