# frozen_string_literal: true

require "digest"
require "json"
require "fileutils"
require "time"

module RailsFormal
  class Governance
    REVIEW_STATES = %w[unreviewed accepted rejected].freeze

    def self.candidates(evidence_document)
      evidence_document.fetch("evidence").filter_map do |evidence|
        data = evidence.fetch("data", {})
        next unless evidence.fetch("class") == "test_expectation" && data["action"]

        action = data.fetch("action")
        next unless %w[expect_status expect_used].include?(action["type"])

        predicate = action["type"] == "expect_status" ? "lastStatus == #{action.fetch('value')}" : "used == #{action.fetch('value')}"
        candidate = {
          "kind" => "scenario_observation",
          "class" => "test_expectation",
          "predicate" => predicate,
          "scope" => { "scenario" => data.fetch("scenario"), "action_index" => data.fetch("action_index") },
          "evidence_ids" => [evidence.fetch("id")],
          "assumptions" => ["scenario initial state and preceding operations are exactly those in the source RSpec example"],
          "verification" => { "status" => "not_run", "method" => nil, "artifact" => nil },
          "review" => { "status" => "unreviewed", "reviewer" => nil, "reason" => nil },
          "history" => []
        }
        candidate["id"] = Digest::SHA256.hexdigest(JSON.generate(candidate))[0, 24]
        candidate
      end
    end

    def self.hypothesis(proposal, evidence_document)
      required = %w[predicate evidence_ids assumptions expected_counterexamples generator]
      missing = required.reject { |key| proposal.key?(key) }
      raise ArgumentError, "hypothesis proposal missing: #{missing.join(', ')}" unless missing.empty?
      raise ArgumentError, "generator must be llm or manual" unless %w[llm manual].include?(proposal.fetch("generator"))
      raise ArgumentError, "hypothesis predicate must be a nonempty string" unless
        proposal.fetch("predicate").is_a?(String) && !proposal.fetch("predicate").strip.empty?
      evidence_ids = proposal.fetch("evidence_ids")
      raise ArgumentError, "hypothesis evidence IDs must be a nonempty unique array" unless
        evidence_ids.is_a?(Array) && !evidence_ids.empty? && evidence_ids.uniq == evidence_ids
      known_ids = evidence_document.fetch("evidence").map { |item| item.fetch("id") }
      raise ArgumentError, "hypothesis references unknown evidence" unless (evidence_ids - known_ids).empty? && !evidence_ids.empty?
      raise ArgumentError, "hypothesis assumptions must be an array of strings" unless
        proposal.fetch("assumptions").is_a?(Array) && proposal.fetch("assumptions").all? { |value| value.is_a?(String) }
      counterexamples = proposal.fetch("expected_counterexamples")
      raise ArgumentError, "hypothesis needs at least one expected counterexample string" unless
        counterexamples.is_a?(Array) && !counterexamples.empty? && counterexamples.all? { |value| value.is_a?(String) && !value.strip.empty? }

      candidate = {
        "kind" => "hypothesis",
        "class" => "hypothesis",
        "predicate" => proposal.fetch("predicate"),
        "proposed_quint_expression" => proposal["quint_expression"],
        "scope" => { "model" => proposal["model"] },
        "evidence_ids" => evidence_ids,
        "assumptions" => proposal.fetch("assumptions"),
        "expected_counterexamples" => proposal.fetch("expected_counterexamples"),
        "generator" => proposal.fetch("generator"),
        "provider" => proposal["provider"],
        "provider_model" => proposal["model"],
        "provider_resolved_model" => proposal["provider_resolved_model"],
        "provider_response_id" => proposal["provider_response_id"],
        "provider_usage" => proposal["usage"],
        "verification" => { "status" => "not_run", "method" => nil, "artifact" => nil },
        "review" => { "status" => "unreviewed", "reviewer" => nil, "reason" => nil },
        "history" => []
      }
      candidate["id"] = Digest::SHA256.hexdigest(JSON.generate(candidate))[0, 24]
      candidate
    end

    def self.review!(candidate, decision:, reviewer:, reason:)
      raise ArgumentError, "decision must be accepted or rejected" unless %w[accepted rejected].include?(decision)
      raise ArgumentError, "reviewer and reason are required" if reviewer.to_s.strip.empty? || reason.to_s.strip.empty?
      raise ArgumentError, "candidate must pass verification before review" unless candidate.dig("verification", "status") == "passed"

      old = candidate.dig("review", "status")
      candidate["history"] << { "from" => old, "to" => decision, "reviewer" => reviewer,
                                 "reason" => reason, "at" => Time.now.utc.iso8601 }
      candidate["review"] = { "status" => decision, "reviewer" => reviewer, "reason" => reason }
      candidate
    end

    def self.write_json(path, object)
      FileUtils.mkdir_p(File.dirname(path))
      temporary = "#{path}.tmp.#{$$}.#{Thread.current.object_id}"
      File.binwrite(temporary, JSON.pretty_generate(object) + "\n")
      begin
        File.rename(temporary, path)
      rescue Errno::EEXIST, Errno::EACCES, Errno::EPERM
        # Windows cannot atomically rename over an existing file. Keep the
        # temporary write and delete the destination only after it succeeded.
        File.delete(path) if File.exist?(path)
        File.rename(temporary, path)
      end
    ensure
      File.delete(temporary) if temporary && File.exist?(temporary)
    end
  end
end
