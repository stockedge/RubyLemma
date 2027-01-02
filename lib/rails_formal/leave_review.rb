# frozen_string_literal: true

require "digest"
require "json"
require_relative "../../tools/rails_formal"

module RailsFormal
  # A review aid only. These observations cannot approve a contract or
  # substitute for the suite results.
  module LeaveReview
    module_function

    # Advisory only. Compare adjacent requests with all other inputs fixed.
    def balance_review(cases, controls, rules, reference, digest)
      hold = { "recommendation" => "withhold" }
      unless reference.is_a?(Hash) && reference["requirements_sha256"] == digest &&
             rules.key?(reference["rule"].to_s) && %w[inclusive strict].include?(reference["boundary"])
        return hold.merge("reason" => "missing or stale boundary reference")
      end

      groups = cases.keys.group_by { |id| controls.fetch(id).fetch("input").except("requested") }
      comparisons = groups.filter_map do |context, ids|
        total, used = context.values_at("total", "used")
        next unless [total, used, context["actor_id"], context["requester_id"]].all?(Integer)
        next unless context["role"] == "manager" && context["actor_id"] != context["requester_id"]
        next unless context["actor_tenant"] == context["request_tenant"] && used.between?(0, total)

        balance = total - used
        next unless balance > 1
        by_quantity = ids.group_by { |id| controls.dig(id, "input", "requested") }
        quantities = [balance - 1, balance, balance + 1]
        next unless quantities.all? { |n| by_quantity[n]&.one? }

        examples = quantities.map do |n|
          id = by_quantity.fetch(n).first
          row = controls.fetch(id)
          { "case_id" => id, "requested" => n, "inclusive" => n <= balance, "strict" => n < balance,
            "observed" => row.fetch("observed"), "proposed" => row.fetch("proposed") }
        end
        match = %w[inclusive strict].find do |candidate|
          examples.all? { |e| e["observed"] == { "allowed" => e[candidate] } }
        end
        { "context" => context, "balance" => balance, "examples" => examples,
          "distinguishing_control" => by_quantity.fetch(balance).first,
          "observed_match" => match || "neither" }
      end
      return hold.merge("reason" => "need one unambiguous boundary comparison") unless comparisons.one?

      comparison = comparisons.first
      candidate = reference.fetch("boundary")
      examples = comparison.fetch("examples")
      comparison["unexplained_controls"] = examples.filter_map do |example|
        explained = %w[inclusive strict].any? { |rule| example["observed"] == { "allowed" => example.fetch(rule) } }
        example.fetch("case_id") unless explained
      end
      consistent = examples.all? { |e| e["proposed"] == { "allowed" => e[candidate] } }
      unless consistent
        return comparison.merge(hold, "reason" => "reconcile the referenced rule and independent controls")
      end

      comparison["reference_conflicts"] = examples.filter_map do |example|
        example.fetch("case_id") unless example["observed"] == example["proposed"]
      end
      comparison.merge!("referenced_boundary" => candidate, "rule" => reference.fetch("rule"),
                       "basis" => rules.fetch(reference.fetch("rule").to_s).split.join(" "),
                       "requirements_sha256" => digest)
      if comparison.fetch("observed_match") == "neither"
        return comparison.merge(hold,
                                "reason" => "neither boundary explains these decisions; review inputs and call order")
      end

      comparison.merge("recommendation" => candidate,
                       "question" => "May this manager approve a request that uses the entire remaining balance?")
    end
    private_class_method :balance_review

    # Use the decisions from this database replay, never a second policy run.
    def database_balance(fixture, report)
      hold = { "recommendation" => "withhold", "reason" => "incomplete or unbound database controls" }
      db = report.fetch("runs").fetch("database")
      return hold unless %w[matched mismatch].include?(db["status"]) && db["exit"] == 0
      return hold unless db["policy_sha256"] == report.fetch("target_sha256")
      return hold unless db["source_sha256"] == Digest::SHA256.file(File.join(fixture, "database_probe.rb")).hexdigest

      bytes = File.binread(File.join(fixture, "independent_expectation.json"))
      return hold unless Digest::SHA256.hexdigest(bytes) == report.fetch("expectation_sha256")

      document = JSON.parse(bytes)
      cases = document.fetch("expectation").fetch("policy_cases")
      frames = db.fetch("cases")
      return hold unless frames.keys == cases.keys

      inputs = JSON.generate(cases.values.map { |row| row.fetch("call") })
      return hold unless Digest::SHA256.hexdigest(inputs) == db.fetch("inputs_sha256")

      controls = cases.to_h do |id, row|
        frame = frames.fetch(id)
        return hold unless frame.fetch("call").eql?(row.fetch("call")) && frame.fetch("expected").eql?(row.fetch("expected"))

        [id, { "input" => row.fetch("call"), "proposed" => row.fetch("expected"), "observed" => frame.fetch("decision") }]
      end
      text = File.binread(File.join(fixture, "REQUIREMENTS.md")).force_encoding("UTF-8")
      rules = text.scan(/^(\d+)\. (.+(?:\n   .+)*)/).to_h
      advice = balance_review(cases, controls, rules, document.dig("source", "balance_review"), Digest::SHA256.hexdigest(text))
      advice.merge("source" => "test/fixtures/rf36/REQUIREMENTS.md", "version" => text[/^Version: (.+)$/, 1])
    rescue SystemCallError, JSON::ParserError, KeyError, TypeError, ArgumentError
      hold
    end

    def review_inputs_match?(fixture, report)
      %w[REQUIREMENTS.md independent_expectation.json policy_probe.rb].all? do |name|
        report.dig(:inputs, "test/fixtures/rf36/#{name}") == Digest::SHA256.file(File.join(fixture, name)).hexdigest
      end
    end
    private_class_method :review_inputs_match?

    def collect(fixture, report)
      bound_inputs = review_inputs_match?(fixture, report)
      requirements = File.binread(File.join(fixture, "REQUIREMENTS.md")).force_encoding("UTF-8")
      requirements_digest = Digest::SHA256.hexdigest(requirements)
      rules = requirements.scan(/^(\d+)\. (.+(?:\n   .+)*)/).to_h
      document = JSON.parse(File.binread(File.join(fixture, "independent_expectation.json")))
      proposed = document.fetch("expectation")
      command = [RbConfig.ruby, "policy_probe.rb", "neutral_policy.rb", "independent_expectation.json"]
      review = { "normative_approved" => false, "approval" => report.fetch(:approval),
                 "target_sha256" => report.fetch(:target_sha256), "target_commit" => report.fetch(:target_commit),
                 "minimum_sha256" => report.dig(:pbt_rerun, :files, "minimum.json"),
                 "source" => "test/fixtures/rf36/REQUIREMENTS.md", "version" => requirements[/^Version: (.+)$/, 1],
                 "command" => command, "status" => "incomplete" }
      out, err, code = RailsFormalCLI.capture(command, chdir: fixture, timeout: 30)
      review["exit"] = code
      return review.merge("error" => err) unless code.zero?

      probe = JSON.parse(out)
      return review.merge("error" => "target changed") unless probe.fetch("target_sha256") == report.fetch(:target_sha256)

      actual = probe.fetch("value")
      controls = {}
      add = lambda do |id, input, expected, observed, sections|
        basis = sections.map { |n| "#{n}. #{rules.fetch(n.to_s).gsub(/\s+/, ' ')}" }.join(" ")
        controls[id] = { "input" => input, "proposed" => expected, "observed" => observed, "basis" => basis }
      end
      proposed.fetch("policy_cases").each do |id, row|
        expected = row.fetch("expected")
        sections = expected.key?("error_class") ? [5] : [1, 2, 3, 4]
        add.call(id, row.fetch("call"), expected, actual.fetch("policy_cases").fetch(id), sections)
      end
      proposed.fetch("effects").each do |state, sequence|
        add.call("effects_#{state}", { "approved" => state == "approved" }, sequence, actual.fetch("effects").fetch(state), [6])
      end
      converter = proposed.fetch("converter")
      add.call("converter", converter.fetch("input"), converter.fetch("expected"), actual.fetch("converter"), [7])
      differences = controls.reject { |_, row| row.fetch("proposed").eql?(row.fetch("observed")) }.keys
      advice = if bound_inputs && review_inputs_match?(fixture, report)
        balance_review(proposed.fetch("policy_cases"), controls, rules,
                       document.dig("source", "balance_review"), requirements_digest)
      else
        { "recommendation" => "withhold", "reason" => "review inputs do not match the replay" }
      end
      review.merge("status" => "observed", "controls" => controls, "differences" => differences,
                   "balance_review" => advice)
    rescue Timeout::Error, SystemCallError, JSON::ParserError, KeyError, TypeError => error
      (review || { "status" => "incomplete", "normative_approved" => false }).merge("error" => error.message)
    end
  end
end
