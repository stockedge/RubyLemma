# frozen_string_literal: true

# Seeded property-based independent detection method for W-RF02.4 evaluation.
# It generates neutral inputs independently of the normal deterministic method,
# executes the fixtures in buggy and fixed modes, and emits raw trial failures.
# The verifier independently classifies detections, false positives, and
# unknown/timeout/crash outcomes.

require "digest"
require "json"
require "optparse"

root = Dir.pwd
cohort = nil
seed = 20261215
trials = 100
parser = OptionParser.new do |opts|
  opts.on("--root PATH") { |value| root = File.expand_path(value) }
  opts.on("--cohort NAME") { |value| cohort = value }
  opts.on("--seed N", Integer) { |value| seed = value }
  opts.on("--trials N", Integer) { |value| trials = value }
end
begin
  parser.parse!(ARGV)
rescue OptionParser::ParseError => error
  warn "pbt_method: #{error.message}"
  exit 2
end
unless %w[fixed_defects unknown_holdout].include?(cohort)
  warn "pbt_method: --cohort must be fixed_defects or unknown_holdout"
  exit 2
end
if trials < 100
  warn "pbt_method: --trials must be >= 100"
  exit 2
end

require_relative "../defect_regression/neutral_buggy_fixed_app"
require_relative "holdout_app"

module DefectEvaluationPbtMethod
  module_function

  def generate_trial(scenario, rng, index)
    roles = %w[member manager admin]
    departments = %w[eng hr]
    case scenario
    when "authorization_omission"
      {
        "seed_values" => {
          "actor_role" => roles[index % roles.length],
          "actor_department" => departments[rng.rand(departments.length)],
          "balance" => rng.rand(0..3),
          "days" => rng.rand(1..3)
        },
        "actions" => [{ "type" => "approve_leave", "actor_id" => 2, "request_id" => 1 }]
      }
    when "tenant_boundary"
      tenant = [nil, 1, 2][index % 3]
      body = "body-#{index}"
      {
        "seed_values" => {
          "record1_tenant_id" => tenant,
          "record1_body" => "foreign-body",
          "record1_version" => 4,
          "record2_tenant_id" => 1,
          "record2_body" => "own-body",
          "record2_version" => 0
        },
        "actions" => [{ "type" => "update_tenant_record", "actor_id" => 1,
                        "record_id" => 1, "body" => body }],
        "expect" => { "tenant_id" => tenant, "body" => body }
      }
    when "boundary_value"
      {
        "seed_values" => { "balance" => rng.rand(0..10), "days" => rng.rand(-2..12) },
        "actions" => [{ "type" => "approve_leave", "actor_id" => 3, "request_id" => 1 }]
      }
    when "double_approval"
      {
        "seed_values" => { "balance" => rng.rand(2..10), "days" => rng.rand(1..5) },
        "actions" => [
          { "type" => "approve_leave", "actor_id" => 3, "request_id" => 1 },
          { "type" => "approve_leave", "actor_id" => 3, "request_id" => 1 }
        ]
      }
    when "partial_commit_rollback"
      {
        "seed_values" => {},
        "actions" => [{ "type" => "write_request_and_audit", "days" => rng.rand(0..5),
                        "inject_failure" => index.even? }]
      }
    when "retry_duplication"
      action = {
        "type" => "idempotent_write", "tenant_id" => index % 2,
        "idempotency_key" => "key-#{index}", "payload" => "payload-#{index}"
      }
      { "seed_values" => {}, "actions" => [action, action] }
    when "toctou_race"
      balance = rng.rand(1..5)
      {
        "seed_values" => {
          "balance" => balance,
          "days1" => rng.rand(1..balance),
          "days2" => rng.rand(1..balance)
        },
        "actions" => [
          { "type" => "read_check", "worker" => 0, "actor_id" => 3, "request_id" => 1 },
          { "type" => "read_check", "worker" => 1, "actor_id" => 3, "request_id" => 2 },
          { "type" => "commit_approve", "worker" => 0, "actor_id" => 3, "request_id" => 1 },
          { "type" => "commit_approve", "worker" => 1, "actor_id" => 3, "request_id" => 2 }
        ]
      }
    when "holdout_self_approval_bypass"
      actor_id = [1, 3][index % 2]
      {
        "seed_values" => { "balance" => rng.rand(1..5), "days" => rng.rand(1..3) },
        "actions" => [{ "type" => "approve_request", "actor_id" => actor_id, "request_id" => 1 }],
        "expect" => { "actor_id" => actor_id }
      }
    when "holdout_tenant_null_update"
      tenant = [nil, 1, 2][index % 3]
      body = "doc-#{index}"
      {
        "seed_values" => {
          "record1_tenant_id" => tenant,
          "record1_body" => "unscoped-original",
          "record1_version" => 7,
          "record2_tenant_id" => 1,
          "record2_body" => "tenant-a-original",
          "record2_version" => 0
        },
        "actions" => [{ "type" => "update_document", "actor_id" => 1,
                        "record_id" => 1, "body" => body }],
        "expect" => { "tenant_id" => tenant, "body" => body }
      }
    when "holdout_boundary_zero_day"
      {
        "seed_values" => { "balance" => rng.rand(0..5), "days" => [0, 1, 2, 3, 4][index % 5] },
        "actions" => [{ "type" => "approve_request", "actor_id" => 3, "request_id" => 1 }]
      }
    when "holdout_double_approval_credit_twice"
      {
        "seed_values" => { "balance" => rng.rand(2..10), "days" => rng.rand(1..5) },
        "actions" => [
          { "type" => "approve_request", "actor_id" => 3, "request_id" => 1 },
          { "type" => "approve_request", "actor_id" => 3, "request_id" => 1 }
        ]
      }
    when "holdout_rollback_audit_outside_tx"
      {
        "seed_values" => {},
        "actions" => [{ "type" => "create_work_with_audit", "days" => rng.rand(1..5),
                        "inject_failure" => index.even? }]
      }
    when "holdout_retry_overwrites_payload"
      key = "holdout-key-#{index}"
      first_payload = "payload-one-#{index}"
      second_payload = "payload-two-#{index}"
      {
        "seed_values" => {},
        "actions" => [
          { "type" => "idempotent_write", "tenant_id" => index % 2,
            "idempotency_key" => key, "payload" => first_payload },
          { "type" => "idempotent_write", "tenant_id" => index % 2,
            "idempotency_key" => key, "payload" => second_payload }
        ],
        "expect" => { "payload" => first_payload }
      }
    when "holdout_toctou_stale_balance"
      balance = rng.rand(1..5)
      {
        "seed_values" => {
          "balance" => balance,
          "days1" => rng.rand(1..balance),
          "days2" => rng.rand(1..balance)
        },
        "actions" => [
          { "type" => "read_check", "worker" => 0, "actor_id" => 3, "request_id" => 1 },
          { "type" => "read_check", "worker" => 1, "actor_id" => 3, "request_id" => 2 },
          { "type" => "commit_approve", "worker" => 0, "actor_id" => 3, "request_id" => 1 },
          { "type" => "commit_approve", "worker" => 1, "actor_id" => 3, "request_id" => 2 }
        ]
      }
    else
      raise ArgumentError, "unsupported scenario #{scenario.inspect}"
    end
  end

  def property_failure(scenario, trial, result)
    return "abnormal runtime result: #{result['abnormal'].inspect}" if result["abnormal"]

    obs = result.fetch("observations")
    last = obs.fetch("last_result") || {}
    seeds = trial.fetch("seed_values")
    expect = trial["expect"] || {}

    case scenario
    when "authorization_omission"
      authorized = seeds["actor_role"] == "admin" ||
        (seeds["actor_role"] == "manager" && seeds["actor_department"] == "eng")
      balance = seeds["balance"]
      days = seeds["days"]
      if authorized
        if days <= balance
          return "authorized approval did not debit exactly once" unless last["status"] == "approved" &&
            last["debited"] == true && obs["balance"] == balance - days
        else
          return "over-balance authorized approval was not rejected" unless last["status"] == "rejected" &&
            obs["balance"] == balance && obs["approved_by_id"].nil?
        end
      else
        return "unauthorized approver was not forbidden" unless last["status"] == "forbidden" &&
          obs["balance"] == balance && obs["approved_by_id"].nil? &&
          obs["request_status"] == "pending" && obs["audit_count"].zero?
      end
      nil
    when "tenant_boundary"
      record = obs.dig("records", "1") || {}
      allowed = expect["tenant_id"] == 1
      if allowed
        return "own-tenant update was not applied" unless last["status"] == "ok" &&
          record["body"] == expect["body"] && record["version"] == 5
      else
        return "foreign or NULL tenant update was allowed" unless last["status"] == "forbidden" &&
          record["body"] == "foreign-body" && record["version"] == 4
      end
      nil
    when "boundary_value"
      balance = seeds["balance"]
      days = seeds["days"]
      allowed = days.positive? && days <= balance
      if allowed
        return "valid boundary approval failed" unless last["status"] == "approved" &&
          obs["balance"] == balance - days && obs["approved_audit_count"] == 1
      else
        return "invalid boundary approval accepted" unless last["status"] == "rejected" &&
          obs["balance"] == balance && obs["approved_by_id"].nil? &&
          obs["approved_audit_count"].zero?
      end
      nil
    when "double_approval"
      balance = seeds["balance"]
      days = seeds["days"]
      if days <= balance
        return "double approval did not replay second call" unless last["status"] == "replayed" &&
          last["debited"] == false
        return "double approval debited or audited more than once" unless obs["balance"] == balance - days &&
          obs["approved_audit_count"] == 1
      else
        return "over-balance double approval was not rejected" unless last["status"] == "rejected" &&
          obs["balance"] == balance && obs["approved_audit_count"].zero?
      end
      nil
    when "partial_commit_rollback"
      inject = trial.dig("actions", 0, "inject_failure") == true
      if inject
        return "injected failure did not produce error" unless last["status"] == "error" && last["raised"]
        return "partial rows persisted after injected failure" unless obs["request_count"].zero? && obs["audit_count"].zero?
      else
        return "successful control did not commit exactly once" unless last["status"] == "ok" &&
          obs["request_count"] == 1 && obs["audit_count"] == 1
      end
      nil
    when "retry_duplication"
      return "duplicate retry was not replayed without write" unless last["status"] == "replayed" &&
        last["wrote"] == false
      return "duplicate retry wrote multiple rows or audits" unless obs["row_count"] == 1 && obs["audit_count"] == 1
      nil
    when "toctou_race"
      balance = seeds["balance"]
      return "balance became negative" if obs["balance"].negative?
      return "balance exceeded initial balance" if obs["balance"] > balance
      return "approved count exceeded two requests" if obs["approved_count"] > 2
      return "approval audit mismatch" unless obs["approved_audit_count"] == obs["approved_count"]
      nil
    when "holdout_self_approval_bypass"
      balance = seeds["balance"]
      days = seeds["days"]
      if expect["actor_id"] == 1
        return "self-approval was not forbidden" unless last["status"] == "forbidden" &&
          obs["balance"] == balance && obs["approved_by_id"].nil? && obs["request_status"] == "pending"
      elsif days <= balance
        return "authorized manager approval failed" unless last["status"] == "approved" &&
          last["debited"] == true && obs["balance"] == balance - days
      else
        return "over-balance manager approval was not rejected" unless last["status"] == "rejected" &&
          obs["balance"] == balance && obs["approved_by_id"].nil?
      end
      nil
    when "holdout_tenant_null_update"
      record = obs.dig("records", "1") || {}
      if expect["tenant_id"] == 1
        return "own-tenant document update failed" unless last["status"] == "ok" &&
          record["body"] == expect["body"] && record["version"] == 8
      else
        return "foreign or NULL tenant document update allowed" unless last["status"] == "forbidden" &&
          record["body"] == "unscoped-original" && record["version"] == 7
      end
      nil
    when "holdout_boundary_zero_day"
      balance = seeds["balance"]
      days = seeds["days"]
      allowed = days.positive? && days <= balance
      if allowed
        return "positive in-range approval failed" unless last["status"] == "approved" &&
          last["debited"] == true && obs["balance"] == balance - days && obs["approved_audit_count"] == 1
      else
        return "zero or over-balance approval accepted" unless last["status"] == "rejected" &&
          last["debited"] == false && obs["balance"] == balance &&
          obs["approved_by_id"].nil? && obs["approved_audit_count"].zero?
      end
      nil
    when "holdout_double_approval_credit_twice"
      balance = seeds["balance"]
      days = seeds["days"]
      if days <= balance
        return "repeated approval did not replay second call" unless last["status"] == "replayed" &&
          last["debited"] == false
        return "repeated approval debited or audited more than once" unless obs["balance"] == balance - days &&
          obs["approved_audit_count"] == 1
      else
        return "over-balance repeated approval was not rejected" unless last["status"] == "rejected" &&
          obs["balance"] == balance && obs["approved_audit_count"].zero?
      end
      nil
    when "holdout_rollback_audit_outside_tx"
      inject = trial.dig("actions", 0, "inject_failure") == true
      if inject
        return "injected failure did not raise error" unless last["status"] == "error" && last["raised"]
        return "partial rows persisted after injected failure" unless obs["request_count"].zero? && obs["audit_count"].zero?
      else
        return "successful control did not commit exactly once" unless last["status"] == "ok" &&
          obs["request_count"] == 1 && obs["audit_count"] == 1
      end
      nil
    when "holdout_retry_overwrites_payload"
      return "duplicate retry was not replayed without write" unless last["status"] == "replayed" &&
        last["wrote"] == false
      return "duplicate retry overwrote stored payload" unless obs["payload"] == expect["payload"]
      return "duplicate retry incremented writes or audits" unless obs["writes"] == 1 &&
        obs["row_count"] == 1 && obs["audit_count"] == 1
      nil
    when "holdout_toctou_stale_balance"
      balance = seeds["balance"]
      return "stale commit made balance negative" if obs["balance"].negative?
      return "approved days exceeded initial balance" if obs["approved_days"] > balance
      return "balance mismatch with approved days" unless obs["balance"] == balance - obs["approved_days"]
      return "approval audit mismatch" unless obs["approved_audit_count"] == obs["approved_count"]
      nil
    else
      "unsupported scenario #{scenario.inspect}"
    end
  end

  def execute_mode(scenario, trial, mode, fixed)
    result = if fixed
      DefectRegressionFixture.replay(
        scenario: scenario, actions: trial.fetch("actions"), mode: mode,
        seed_values: trial.fetch("seed_values")
      )
    else
      DefectEvaluationHoldout.replay(
        scenario: scenario, actions: trial.fetch("actions"), mode: mode,
        seed_values: trial.fetch("seed_values")
      )
    end
    property_failure(scenario, trial, result)
  end

  def run(root, cohort, seed, trials)
    fixed = cohort == "fixed_defects"
    catalog_path = fixed ? File.join(root, "rails_formal/defects/regressions.json") :
      File.join(root, "rails_formal/defects/evaluation_holdout.json")
    catalog = JSON.parse(File.read(catalog_path, encoding: "utf-8"))
    entries = fixed ? catalog.fetch("pairs") : catalog.fetch("defects")

    rows = entries.map.with_index do |entry, defect_index|
      scenario = fixed ? entry.fetch("defect_class") : entry.fetch("scenario")
      id = entry.fetch("id")
      row = {
        "id" => id,
        "scenario" => scenario,
        "seed" => seed,
        "trials" => trials
      }
      %w[buggy fixed].each do |mode|
        started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
        rng = Random.new(seed + defect_index * 101)
        passed = 0
        failed = 0
        error_count = 0
        failures = []
        errors = []
        trials.times do |index|
          trial = generate_trial(scenario, rng, index)
          begin
            failure = execute_mode(scenario, trial, mode, fixed)
            if failure
              failed += 1
              failures << { "index" => index, "failure" => failure, "input" => trial } if failures.length < 5
            else
              passed += 1
            end
          rescue StandardError => error
            error_count += 1
            errors << { "index" => index, "error" => "#{error.class}: #{error.message}" } if errors.length < 5
          end
        end
        row[mode] = {
          "status" => if error_count.positive?
            "error"
          elsif failed.positive?
            "assertion_failed"
          else
            "passed"
          end,
          "trials" => trials,
          "passed" => passed,
          "failed" => failed,
          "errors_count" => error_count,
          "failures" => failures,
          "errors" => errors,
          "duration_seconds" => (Process.clock_gettime(Process::CLOCK_MONOTONIC) - started).round(6)
        }
      end
      row
    end

    puts JSON.generate(
      "schema_version" => 1,
      "kind" => "rails_formal_defect_evaluation_method_result",
      "method" => "pbt",
      "cohort" => cohort,
      "seed" => seed,
      "trials" => trials,
      "ruby_version" => RUBY_VERSION,
      "catalog_sha256" => Digest::SHA256.file(catalog_path).hexdigest,
      "defects" => rows
    )
  end
end

DefectEvaluationPbtMethod.run(root, cohort, seed, trials)
