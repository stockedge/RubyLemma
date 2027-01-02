# frozen_string_literal: true

require_relative "defect_approval_models"

module DefectTransactionModels
  module_function

  ROOT = DefectApprovalModels::ROOT
  CODES = %w[forbidden ok approved replayed error created read_ok rejected stale_read].freeze
  KEYS = [[1, "a"], [1, "b"], [2, "a"]].freeze

  def domains
    schedules = %w[r0 r1 c0 c1].permutation.select do |seq|
      [0, 1].all? { |i| seq.index("r#{i}") < seq.index("c#{i}") }
    end
    {
      "tenant_boundary" => [1, 2].repeated_permutation(2).to_a,
      "double_approval" => [[1, 1, 1]],
      "partial_commit_rollback" => [true, false].repeated_permutation(2).to_a,
      "retry_duplication" => [0, 1, 2].repeated_permutation(3).to_a,
      "toctou_race" => schedules
    }.transform_values { |seqs| seqs.flat_map { |seq| (1..seq.size).map { |n| seq.take(n) } }.uniq }
  end

  def transition(name, steps)
    initial = { "tenant_boundary" => [0, 4, 0, 0], "double_approval" => [0, 4, 0, 0],
                "partial_commit_rollback" => [0, 0, 0, 0], "retry_duplication" => [0] * 7,
                "toctou_race" => [0, 1, 0, 0, -1, -1] }
    steps.reduce(initial.fetch(name).inspect) do |state, step|
      case name
      when "tenant_boundary" then "tenant(#{state}, #{step})"
      when "double_approval" then "approve(#{state})"
      when "partial_commit_rollback" then "writePair(#{state}, #{step})"
      when "retry_duplication" then "submit(#{state}, #{step + 4})"
      when "toctou_race" then "#{step.start_with?('r') ? 'readBalance' : 'commit'}(#{state}, #{step[1]})"
      end
    end
  end

  def action(name, step)
    case name
    when "tenant_boundary"
      { "type" => "update_tenant_record", "actor_id" => 1, "record_id" => step, "body" => "changed" }
    when "double_approval"
      { "type" => "approve_leave", "actor_id" => 3, "request_id" => 1 }
    when "partial_commit_rollback"
      { "type" => "write_request_and_audit", "days" => 1, "inject_failure" => step }
    when "retry_duplication"
      tenant, key = KEYS.fetch(step)
      { "type" => "idempotent_write", "tenant_id" => tenant, "idempotency_key" => key, "payload" => "same" }
    when "toctou_race"
      worker = Integer(step[1])
      { "type" => step.start_with?("r") ? "read_check" : "commit_approve",
        "actor_id" => 3, "worker" => worker, "request_id" => worker + 1 }
    end
  end

  def difference?(name, steps)
    case name
    when "tenant_boundary" then steps.include?(1)
    when "double_approval" then steps.length > 1
    when "partial_commit_rollback" then steps.include?(true)
    when "retry_duplication" then steps.uniq.size < steps.size
    when "toctou_race" then steps.size == 4 && steps.take(2).sort == %w[r0 r1]
    end
  end

  def observe(name, steps, mode)
    actions = steps.map { |step| action(name, step) }
    result = DefectRegressionFixture.replay(scenario: name, mode: mode, actions: actions)
    raise "incomplete replay" unless result["abnormal"].nil? && result["executed_steps"] == steps.length
    obs = result.fetch("observations")
    last = obs.fetch("last_result")
    code = CODES.index(last.fetch("status")) or raise "unknown response"
    values = case name
             when "tenant_boundary"
               a, b = obs.fetch("records").fetch_values("1", "2")
               [a, b].each_with_index do |row, i|
                 written = steps.include?(i + 1) && (i == 1 || mode == "buggy")
                 original = %w[tenant-b-original tenant-a-original].fetch(i)
                 raise "unexpected tenant body" unless row.fetch("body") == (written ? "changed" : original)
               end
               [a.fetch("version"), b.fetch("version"), 0]
             when "double_approval"
               [obs.fetch("balance"), obs.fetch("approved_by_id") == 3 ? 1 : 0, obs.fetch("approved_audit_count")]
             when "partial_commit_rollback"
               raise "unexpected exception" unless last["raised"] == (steps.last ? "injected transaction failure" : nil)
               [obs.fetch("request_count"), obs.fetch("audit_count"), 0]
             when "retry_duplication"
               [obs.fetch("row_count"), obs.fetch("audit_count"), last.fetch("id")]
             when "toctou_race"
               obs.fetch_values("balance", "approved_count", "approved_audit_count")
             end
    [[code, *values], result.fetch("status")]
  end

  def run
    cases = domains.flat_map { |name, seqs| seqs.map { |steps| [name, steps] } }
    expressions = cases.map { |name, steps| transition(name, steps) }
    source = File.binread(File.join(ROOT, "transactions.qnt")).sub("/* traces */", expressions.join(",\n"))
    evidence = []
    models = Dir.mktmpdir("rf02-transactions") do |dir|
      argv = [ENV.fetch("QUINT_BIN", "quint"), "run", "transactions.qnt", "--backend=typescript",
              "--invariant=valid", "--max-samples=1", "--max-steps=1", "--seed=199", "--out-itf", "tx-{seq}.itf.json"]
      DefectApprovalModels.execute(dir, argv, source, evidence)
      paths = Dir.glob(File.join(dir, "tx-*.itf.json"))
      raise "missing or ambiguous trace" unless paths.one?
      evidence.first[:trace_sha256] = Digest::SHA256.file(paths.first).hexdigest
      states = JSON.parse(File.binread(paths.first)).fetch("states")
      rows = states.fetch(0).fetch("outcomes")
      raise "incomplete trace" unless states.size == 2 && rows.size == cases.size && states.last.fetch("outcomes") == rows
      rows.map { |row| row.take(4).map { |v| Integer(v.fetch("#bigint"), 10) } }
    end
    results = cases.each_with_index.map do |(name, steps), index|
      fixed, status = observe(name, steps, "fixed")
      buggy, bad_status = observe(name, steps, "buggy")
      diff = difference?(name, steps)
      row = { scenario: name, steps: steps, model: models.fetch(index), fixed: fixed, buggy: buggy,
              expected_difference: diff, fixed_status: status, buggy_status: bad_status }
      unless fixed.eql?(row[:model]) && (buggy != fixed) == diff && status == "safe" &&
             bad_status == (diff ? "violation" : "safe")
        raise "unexpected observation #{row.inspect}"
      end
      row
    end
    { task: "W-RF02.3", cases: results, evidence: evidence, status_codes: CODES,
      fixture_sha256: Digest::SHA256.file(File.join(ROOT, "neutral_buggy_fixed_app.rb")).hexdigest,
      runner_sha256: Digest::SHA256.file(__FILE__).hexdigest, active_record: ActiveRecord.version.to_s,
      sqlite: SQLite3::SQLITE_VERSION, ruby: RUBY_DESCRIPTION }
  end
end

puts JSON.pretty_generate(DefectTransactionModels.run) if $PROGRAM_NAME == __FILE__
