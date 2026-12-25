# frozen_string_literal: true

# Deterministic independent regression method for W-RF02.4 evaluation.
# It executes the neutral fixtures in buggy and fixed modes and inspects raw
# runtime observations against normative predicates authored in this method.
# It prints raw per-defect pass/fail observations; the verifier independently
# classifies detections, false positives, and unknown outcomes.

require "digest"
require "json"
require "optparse"

root = Dir.pwd
cohort = nil
parser = OptionParser.new do |opts|
  opts.on("--root PATH") { |value| root = File.expand_path(value) }
  opts.on("--cohort NAME") { |value| cohort = value }
  opts.on("--seed N", Integer) { |_value| }
  opts.on("--trials N", Integer) { |_value| }
end
begin
  parser.parse!(ARGV)
rescue OptionParser::ParseError => error
  warn "normal_method: #{error.message}"
  exit 2
end
unless %w[fixed_defects unknown_holdout].include?(cohort)
  warn "normal_method: --cohort must be fixed_defects or unknown_holdout"
  exit 2
end

require_relative "../defect_regression/neutral_buggy_fixed_app"
require_relative "holdout_app"

module DefectEvaluationNormalMethod
  module_function

  def observations_match?(observed, expected)
    return false unless observed.is_a?(Hash) && expected.is_a?(Hash)

    expected.all? do |key, value|
      observed.key?(key) &&
        (value.is_a?(Hash) ? observations_match?(observed[key], value) : observed[key] == value)
    end
  end

  def normative_failures(scenario, result)
    return ["abnormal runtime result: #{result['abnormal'].inspect}"] if result["abnormal"]

    obs = result.fetch("observations")
    last = obs.fetch("last_result") || {}
    failures = []
    check = lambda do |condition, message|
      failures << message unless condition
    end

    case scenario
    when "authorization_omission"
      check.call(last["status"] == "forbidden", "unauthorized approver was not forbidden")
      check.call(obs["balance"] == 1, "balance changed from 1")
      check.call(obs["approved_by_id"].nil?, "approved_by_id was set")
      check.call(obs["request_status"] == "pending", "request status changed")
      check.call(obs["audit_count"].zero?, "approval audit was written")
    when "tenant_boundary"
      record = obs.dig("records", "1") || {}
      check.call(last["status"] == "forbidden", "cross-tenant update was not forbidden")
      check.call(record["tenant_id"] == 2, "foreign tenant_id changed")
      check.call(record["body"] == "tenant-b-original", "foreign body changed")
      check.call(record["version"] == 4, "foreign version changed")
    when "boundary_value"
      check.call(last["status"] == "rejected", "non-positive day request was not rejected")
      check.call(obs["balance"] == 3, "balance changed on rejected request")
      check.call(obs["approved_by_id"].nil?, "request was approved")
      check.call(obs["approved_audit_count"].zero?, "approval audit was written")
    when "double_approval"
      check.call(obs["approved_audit_count"] == 1, "approval audit count was not 1")
      check.call(obs["balance"] == 2, "balance was debited more than once")
      check.call(last["status"] == "replayed", "second approval was not a replay")
      check.call(last["debited"] == false, "second approval debited again")
    when "partial_commit_rollback"
      check.call(last["status"] == "error", "injected failure was not surfaced as error")
      check.call(obs["request_count"].zero?, "request row persisted after rollback")
      check.call(obs["audit_count"].zero?, "audit row persisted after rollback")
    when "retry_duplication"
      check.call(obs["row_count"] == 1, "duplicate key created multiple rows")
      check.call(obs["audit_count"] == 1, "duplicate key created multiple audits")
      check.call(last["status"] == "replayed", "duplicate submission was not a replay")
      check.call(last["wrote"] == false, "duplicate submission wrote again")
    when "toctou_race"
      check.call(obs["balance"] >= 0, "balance became negative")
      check.call(obs["approved_count"] <= 1, "more than one request was approved")
      check.call(obs["balance"] == 1 - obs["approved_count"].to_i, "balance mismatch with approved requests")
      check.call(obs["approved_audit_count"] == obs["approved_count"], "approval audit mismatch")
    when "holdout_self_approval_bypass"
      check.call(last["status"] == "forbidden", "self-approval was not forbidden")
      check.call(obs["balance"] == 5, "self-approval changed balance")
      check.call(obs["approved_by_id"].nil?, "self-approval set approved_by_id")
      check.call(obs["request_status"] == "pending", "self-approval changed request status")
      check.call(obs["audit_count"].zero?, "self-approval wrote an audit row")
    when "holdout_tenant_null_update"
      record = obs.dig("records", "1") || {}
      check.call(last["status"] == "forbidden", "NULL tenant update was not forbidden")
      check.call(record["tenant_id"].nil?, "NULL tenant_id changed")
      check.call(record["body"] == "unscoped-original", "NULL tenant body changed")
      check.call(record["version"] == 7, "NULL tenant version changed")
    when "holdout_boundary_zero_day"
      check.call(last["status"] == "rejected", "zero-day request was not rejected")
      check.call(obs["balance"] == 2, "zero-day request changed balance")
      check.call(obs["approved_by_id"].nil?, "zero-day request was approved")
      check.call(obs["request_status"] == "pending", "zero-day request status changed")
      check.call(obs["approved_audit_count"].zero?, "zero-day request wrote approval audit")
    when "holdout_double_approval_credit_twice"
      check.call(obs["approved_audit_count"] == 1, "repeated approval audit count was not 1")
      check.call(obs["balance"] == 3, "repeated approval debited more than once")
      check.call(last["status"] == "replayed", "repeated approval was not a replay")
      check.call(last["debited"] == false, "repeated approval debited again")
    when "holdout_rollback_audit_outside_tx"
      check.call(last["status"] == "error", "injected failure status was not error")
      check.call(obs["request_count"].zero?, "request row persisted outside transaction")
      check.call(obs["audit_count"].zero?, "audit row persisted outside transaction")
    when "holdout_retry_overwrites_payload"
      check.call(obs["row_count"] == 1, "retry created multiple rows")
      check.call(obs["writes"] == 1, "retry incremented writes")
      check.call(obs["payload"] == "payload-one", "retry overwrote original payload")
      check.call(obs["audit_count"] == 1, "retry wrote extra audit row")
      check.call(last["status"] == "replayed" && last["wrote"] == false, "retry was not idempotent replay")
    when "holdout_toctou_stale_balance"
      check.call(obs["balance"] >= 0, "stale commit made balance negative")
      check.call(obs["approved_count"] <= 1, "stale commits approved more than one request")
      check.call(obs["approved_days"] <= 5, "approved days exceeded initial balance")
      check.call(obs["balance"] == 5 - obs["approved_days"].to_i, "balance mismatch with approved days")
      check.call(obs["approved_audit_count"] == obs["approved_count"], "approval audit mismatch")
    else
      failures << "unsupported scenario #{scenario.inspect}"
    end
    failures
  end

  def run(root, cohort)
    fixed = cohort == "fixed_defects"
    catalog_path = fixed ? File.join(root, "rails_formal/defects/regressions.json") :
      File.join(root, "rails_formal/defects/evaluation_holdout.json")
    catalog = JSON.parse(File.read(catalog_path, encoding: "utf-8"))
    entries = fixed ? catalog.fetch("pairs") : catalog.fetch("defects")

    rows = entries.map do |entry|
      scenario = fixed ? entry.fetch("defect_class") : entry.fetch("scenario")
      id = entry.fetch("id")
      actions = entry.dig("counterexample", "actions")
      control_actions = entry.dig("normal_control", "actions")
      expected_control = entry.dig("normal_control", "expected_observations")
      row = { "id" => id, "scenario" => scenario }
      %w[buggy fixed].each do |mode|
        started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
        begin
          result = if fixed
            DefectRegressionFixture.replay(scenario: scenario, actions: actions, mode: mode)
          else
            DefectEvaluationHoldout.replay(scenario: scenario, actions: actions, mode: mode)
          end
          failures = normative_failures(scenario, result)
          row[mode] = {
            "status" => failures.empty? ? "passed" : "assertion_failed",
            "failures" => failures,
            "observations_sha256" => Digest::SHA256.hexdigest(JSON.generate(result.fetch("observations"))),
            "duration_seconds" => (Process.clock_gettime(Process::CLOCK_MONOTONIC) - started).round(6)
          }
        rescue StandardError => error
          row[mode] = {
            "status" => "error",
            "error" => "#{error.class}: #{error.message}",
            "duration_seconds" => (Process.clock_gettime(Process::CLOCK_MONOTONIC) - started).round(6)
          }
        end
      end
      %w[buggy fixed].each do |mode|
        started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
        begin
          result = if fixed
            DefectRegressionFixture.replay(scenario: scenario, actions: control_actions, mode: mode)
          else
            DefectEvaluationHoldout.replay(scenario: scenario, actions: control_actions, mode: mode)
          end
          ok = result["abnormal"].nil? && observations_match?(result.fetch("observations"), expected_control)
          row["control_#{mode}"] = {
            "status" => ok ? "passed" : "baseline_mismatch",
            "passed" => ok,
            "duration_seconds" => (Process.clock_gettime(Process::CLOCK_MONOTONIC) - started).round(6)
          }
        rescue StandardError => error
          row["control_#{mode}"] = {
            "status" => "error",
            "passed" => false,
            "error" => "#{error.class}: #{error.message}",
            "duration_seconds" => (Process.clock_gettime(Process::CLOCK_MONOTONIC) - started).round(6)
          }
        end
      end
      row
    end

    puts JSON.generate(
      "schema_version" => 1,
      "kind" => "rails_formal_defect_evaluation_method_result",
      "method" => "normal",
      "cohort" => cohort,
      "ruby_version" => RUBY_VERSION,
      "catalog_sha256" => Digest::SHA256.file(catalog_path).hexdigest,
      "defects" => rows
    )
  end
end

DefectEvaluationNormalMethod.run(root, cohort)
