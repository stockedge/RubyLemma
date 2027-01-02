# frozen_string_literal: true

require_relative "rule_review"
require_relative "leave_effects"
require_relative "leave_case_replay"
require_relative "leave_regression"
require_relative "leave_review"

module RailsFormal
  module LeaveRuleReview
    module_function

    # These are observation sites, not a proof of dynamic dispatch.
    SITES = [
      ["policy", "Rf36NeutralPolicy", "approve?", %w[database.cases]],
      ["policy", "Rf36NeutralPolicy", "effects_for", %w[ruby.observations quint.observations lean.observations]],
      ["service", "Rf36LeaveService", "call", %w[database.frames database.cases]]
    ].freeze

    def diagnostics(report, sites)
      runs = report.fetch("runs")
      summaries = runs.to_h do |name, run|
        entry = run.slice("argv", "exit", "status", "error", "source_sha256", "log_sha256",
                          "trace_sha256", "differences", "policy_differences")
        entry["log"] = "#{name}.log" if run.key?("log_sha256")
        entry["trace"] = "effects.itf.json" if run.key?("trace_sha256")
        [name, entry]
      end
      missing = []
      sites.each do |site|
        site["observations"] = site.fetch("observation_sites").to_h do |path|
          name, field = path.split(".")
          run = runs.fetch(name)
          rows = run[field]
          count = rows.is_a?(Hash) ? rows.size : 0
          missing << path if count.zero?
          [path, { "count" => count, "run_status" => run.fetch("status") }]
        end
      end
      { runs: summaries, incomplete: report.fetch("incomplete"), mismatched: report.fetch("mismatched"),
        missing_observations: missing.uniq }
    end

    # RF-DEF-0000 is local to this single-entry draft. No shared ID is allocated.
    def write_candidate(output, digest, witness)
      entry = {
        id: "RF-DEF-0000", counterexample_id: digest[0, 24], classification: "unverified",
        title: "RF36 SQLite service mismatch in #{witness.fetch(:frame)}",
        target_property: "Rf36LeaveService.call",
        artifact: { path: "rule-evidence.json", sha256: digest },
        provenance: { kind: "unverified", notes: "Local replay only. No verified origin or fixed revision." }
      }
      draft = { schema_version: 1, kind: "rails_formal_defect_registry", registry_version: "1.0.0", defects: [entry] }
      File.open(File.join(output, "defect-candidate.json"), "wbx") { |file| file.write(JSON.pretty_generate(draft)) }
    end
    private_class_method :write_candidate

    def run(target, policy, service, output, risk_baseline: nil, digest: nil)
      root = File.realpath(target)
      parent = File.realpath(File.dirname(output))
      if parent.casecmp?(root) || parent.downcase.start_with?(root.downcase + "/")
        raise ArgumentError, "output must be outside target"
      end
      raise ArgumentError, "expected a new output directory" if File.exist?(output) || File.symlink?(output)

      paths = { "policy" => policy, "service" => service }
      sources = paths.transform_values do |path|
        raise ArgumentError, "expected relative Ruby paths" unless ReadOnlyInventory.relative_path?(path) && path.end_with?(".rb")
        file = File.join(root, path)
        raise ArgumentError, "expected regular files inside target" unless File.realpath(file) == file && File.file?(file)

        File.binread(file)
      end
      review = RuleReview.run(root, risk_baseline: risk_baseline, digest: digest)
      registry = review.fetch("rule_risks")
      properties = registry.fetch("properties").to_h { |row| [row.fetch("id"), row] }
      sites = SITES.map do |role, owner, method, observations|
        rules = review.dig("extraction", "extracted_rules").select do |rule|
          rule["path"] == paths.fetch(role) && rule["owner"] == owner &&
            rule["symbol"] == method && rule["construct"] == "method_definition"
        end
        raise ArgumentError, "expected one #{owner}.#{method}" unless rules.one?

        rule = rules.first
        source_digest = Digest::SHA256.hexdigest(sources.fetch(role))
        raise ArgumentError, "source changed during extraction" unless rule.dig("source", "sha256") == source_digest

        properties.fetch(rule.fetch("id")).merge("observation_sites" => observations)
      end
      revisions = paths.to_h do |role, path|
        [role, LeaveReplay.source_revision(File.join(root, path), sources.fetch(role))]
      end
      revision = revisions.values.uniq.one? ? revisions.fetch("policy") : "unknown"
      Dir.mktmpdir("rf36-inputs") do |dir|
        copies = sources.to_h do |role, bytes|
          file = File.join(dir, "#{role}.rb")
          File.binwrite(file, bytes)
          [role, file]
        end
        LeaveEffects.run(copies.fetch("policy"), output, service: copies.fetch("service"))
      end
      bytes = File.binread(File.join(output, "report.json"))
      report = JSON.parse(bytes)
      db = report.dig("runs", "database")
      unless report["target_sha256"] == Digest::SHA256.hexdigest(sources.fetch("policy")) &&
             db.fetch("service_sha256") == Digest::SHA256.hexdigest(sources.fetch("service"))
        raise ArgumentError, "replay source mismatch"
      end
      result = {
        kind: "leave_rule_review", task: "RF36.W3", status: "needs_review", normative_approved: false,
        source_commit: revision, source_revisions: revisions, extraction_status: review.fetch("status"),
        risk_inputs_sha256: registry.fetch("risk_inputs_sha256"),
        evidence_sha256: registry.fetch("evidence_sha256"), rules: sites,
        report_sha256: Digest::SHA256.hexdigest(bytes), execution: report.fetch("status"),
        expectation_sha256: report.fetch("expectation_sha256"), ruby: RUBY_DESCRIPTION,
        database: db.slice("active_record", "sqlite", "inputs_sha256", "differences", "policy_differences"),
        balance_review: LeaveReview.database_balance(LeaveEffects::ROOT, report),
        theorem: report.dig("runs", "lean", "theorem"),
        scope: "Lean and Quint cover ordered effect lists only. No Ruby or SQL refinement proof.",
        limitations: %w[unsigned static_dispatch_unconfirmed portfolio_incomplete]
      }
      result[:risk_baseline_sha256] = registry.fetch("risk_baseline_sha256") if risk_baseline
      result[:counterexample] = LeaveCaseReplay.run(db, sources, output)
      if db["status"] == "mismatch" && db.fetch("differences").any?
        result[:database_counterexample] = LeaveCaseReplay.single_frame(db, sources, output)
      end
      LeaveRegression.write(result[:counterexample], File.join(LeaveEffects::ROOT, "independent_expectation.json"),
                            result.fetch(:expectation_sha256), output)
      effects_spec = LeaveRegression.write_effects(report.fetch("runs").fetch("ruby"), result.fetch(:expectation_sha256), output)
      result[:effects_regression] = effects_spec if effects_spec
      database_spec = LeaveRegression.write_database(db, result.fetch(:expectation_sha256), output)
      result[:database_regression] = database_spec if database_spec
      result.merge!(diagnostics(report, sites))
      result[:limitations] << "source_commit_unknown" if revision == "unknown"
      path = File.join(output, "rule-evidence.json")
      evidence = JSON.pretty_generate(result)
      File.open(path, "wbx") { |file| file.write(evidence) }
      if result[:execution] == "mismatch" && result.dig(:database_counterexample, :status) == "reproduced"
        write_candidate(output, Digest::SHA256.hexdigest(evidence), result.fetch(:database_counterexample))
      end
      path
    end
  end
end
