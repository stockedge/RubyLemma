# frozen_string_literal: true

require "digest"
require "json"
require_relative "../../tools/rails_formal"

module RailsFormal
  # A review aid only. These observations cannot approve a contract or
  # substitute for the suite results.
  module LeaveReview
    module_function

    def collect(fixture, report)
      requirements = File.read(File.join(fixture, "REQUIREMENTS.md"), encoding: "UTF-8")
      rules = requirements.scan(/^(\d+)\. (.+(?:\n   .+)*)/).to_h
      proposed = JSON.parse(File.read(File.join(fixture, "independent_expectation.json"))).fetch("expectation")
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
      review.merge("status" => "observed", "controls" => controls, "differences" => differences)
    rescue Timeout::Error, SystemCallError, JSON::ParserError, KeyError, TypeError => error
      (review || { "status" => "incomplete", "normative_approved" => false }).merge("error" => error.message)
    end
  end
end
