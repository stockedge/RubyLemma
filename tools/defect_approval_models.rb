# frozen_string_literal: true

require_relative "rails_formal"
require_relative "../test/fixtures/defect_regression/neutral_buggy_fixed_app"

module DefectApprovalModels
  module_function

  ROOT = File.expand_path("../test/fixtures/defect_regression", __dir__)
  THEOREMS = %w[forbidden member_denied self_denied other_department_denied invalid_days exact_balance].freeze
  # Independent access matrix for a member-owned, pending request.
  ACTORS = [
    ["member", true, true, false], ["member", true, false, false],
    ["manager", false, false, false], ["manager", true, false, true],
    ["admin", false, false, true], ["admin", true, false, true]
  ].freeze

  def execute(dir, argv, source, evidence)
    path = File.join(dir, argv.fetch(2))
    File.binwrite(path, source)
    out, err, code = RailsFormalCLI.capture(argv, chdir: dir, timeout: 120)
    evidence << { argv: argv, exit: code, source_sha256: Digest::SHA256.hexdigest(source),
                  log_sha256: Digest::SHA256.hexdigest(out + "\n" + err) }
    raise "model execution failed: #{out} #{err}" unless code == 0
    out
  end

  def models(inputs, evidence)
    Dir.mktmpdir("rf02-models") do |dir|
      lean = File.binread(File.join(ROOT, "Approval.lean"))
      THEOREMS.each { |n| lean << "#print axioms RF02.#{n}\n" }
      calls = inputs.map { |role, dept, owner, b, d| "RF02.approve #{role.inspect} #{dept} #{owner} #{b} (#{d})" }
      lean << "#eval IO.println (Lean.toJson [#{calls.join(",\n")}]).compress\n"
      out = execute(dir, [ENV.fetch("LEAN_BIN", "lean"), "-DwarningAsError=true", "Approval.lean"], lean, evidence)
      lines = out.lines.map(&:strip)
      observations = JSON.parse(lines.pop)
      raise "unexpected proof dependencies" unless lines == THEOREMS.map { |n|
        "'RF02.#{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
      }

      calls = inputs.map { |args| "decide(#{args.map(&:inspect).join(", ")})" }
      quint = File.binread(File.join(ROOT, "approval.qnt")).sub("/* inputs */", calls.join(",\n"))
      execute(dir, [ENV.fetch("QUINT_BIN", "quint"), "run", "approval.qnt", "--backend=typescript",
                    "--invariant=nonnegative", "--max-samples=1", "--max-steps=1", "--seed=199",
                    "--out-itf", "approval-{seq}.itf.json"], quint, evidence)
      traces = Dir.glob(File.join(dir, "approval-*.itf.json"))
      raise "missing or ambiguous trace" unless traces.one?
      evidence.last[:trace_sha256] = Digest::SHA256.file(traces.first).hexdigest
      states = JSON.parse(File.binread(traces.first)).fetch("states")
      rows = states.fetch(0).fetch("outcomes")
      raise "unexpected model step" unless states.size == 2 && states.last.fetch("outcomes") == rows
      [observations, rows.map { |row| row.map { |v| Integer(v.fetch("#bigint"), 10) } }]
    end
  end

  def observe(name, mode, input)
    role, dept, owner, balance, days = input
    actor = owner ? 1 : 2
    result = DefectRegressionFixture.replay(scenario: name, mode: mode,
      seed_values: { "balance" => balance, "days" => days, "actor_role" => role,
                     "actor_department" => dept ? "eng" : "sales" },
      actions: [{ "type" => "approve_leave", "actor_id" => actor, "request_id" => 1 }])
    raise "incomplete replay" unless result["executed_steps"] == 1 && result["abnormal"].nil?
    obs = result.fetch("observations")
    status = { "forbidden" => 0, "rejected" => 1, "approved" => 2 }.fetch(obs.fetch("last_result").fetch("status"))
    raise "wrong approver" unless obs.fetch("approved_by_id") == (status == 2 ? actor : nil)
    audit = DefectRegressionFixture::AuditEntry
    raise "unexpected audit count" unless audit.count == (status.zero? ? 0 : 1)
    audits = audit.where(event: "leave_approved", request_id: 1).count
    [status, obs.fetch("balance"), audits]
  end

  def run
    inputs = []
    expected = []
    ACTORS.product([0, 3], [-1, 0, 1, 3, 4]).each do |(role, dept, owner, allowed), b, d|
      inputs << [role, dept, owner, b, d]
      expected << if !allowed
                    [0, b, 0]
                  elsif (1..b).cover?(d)
                    [2, b - d, 1]
                  else
                    [1, b, 0]
                  end
    end
    evidence = []
    lean, quint = models(inputs, evidence)
    { lean: lean, quint: quint }.each do |name, rows|
      next if rows.eql?(expected)

      index = inputs.each_index.find { |i| !rows[i].eql?(expected[i]) }
      raise "#{name} disagreement at #{index ? inputs[index].inspect : 'domain size'}"
    end
    scenarios = %w[authorization_omission boundary_value].to_h do |name|
      fixed = inputs.map { |i| observe(name, "fixed", i) }
      buggy = inputs.map { |i| observe(name, "buggy", i) }
      differences = inputs.each_index.reject { |i| buggy[i].eql?(expected[i]) }
      predicted = inputs.each_index.select do |i|
        name == "authorization_omission" ? expected[i][0].zero? : expected[i][0] == 1 && inputs[i].last <= 0
      end
      raise "unexpected #{name} results" unless fixed.eql?(expected) && !predicted.empty? && differences == predicted
      [name, { fixed: fixed, buggy: buggy, differences: differences }]
    end
    { task: "W-RF02.3", scope: "single pending request, member owner, SQLite", inputs: inputs,
      ruby: RUBY_DESCRIPTION, active_record: ActiveRecord.version.to_s, sqlite: SQLite3::SQLITE_VERSION,
      runner_sha256: Digest::SHA256.file(__FILE__).hexdigest,
      inputs_sha256: Digest::SHA256.hexdigest(JSON.generate(inputs)),
      expected: expected, lean: lean, quint: quint, theorems: THEOREMS, evidence: evidence,
      fixture_sha256: Digest::SHA256.file(File.join(ROOT, "neutral_buggy_fixed_app.rb")).hexdigest,
      scenarios: scenarios }
  end
end

puts JSON.pretty_generate(DefectApprovalModels.run) if $PROGRAM_NAME == __FILE__
