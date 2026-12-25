#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "optparse"
require_relative "../lib/rails_formal/rspec_expectation_extractor"

# G0 evidence integrity gate: rejects zero-item evidence, stale/different SHA,
# missing runtime events for success claims, mismatched counts, and tampered
# static fields when the source spec is available.
class RSpecEvidenceVerifier
  EXPECTED_KIND = "rails_formal_rspec_expectation_ir"
  VALID_EXECUTION_STATUSES = %w[passed failed error pending skipped not_reached unknown].freeze

  def initialize(evidence_path:, repo_root:)
    @evidence_path = evidence_path
    @repo_root = repo_root
  end

  def verify
    errors = []
    doc = load_document(errors)
    return result(doc, errors) unless errors.empty?

    errors << "kind_mismatch" unless doc["kind"] == EXPECTED_KIND
    errors << "schema_version_not_1" unless doc["schema_version"] == 1
    errors << "framework_mismatch" unless doc["framework"] == "rspec"

    exps = doc["expectations"]
    unless exps.is_a?(Array) && !exps.empty?
      errors << "zero_expectations"
      exps = []
    end

    revision = doc["revision"].to_s
    errors << "revision_mismatch" unless revision_bound_to_history?(revision)

    probe = doc["runtime_probe"]
    unless probe.is_a?(Hash)
      errors << "missing_runtime_probe"
      probe = {}
    end
    trace_digest = probe["trace_digest"].to_s
    errors << "missing_runtime_trace_digest" unless trace_digest.match?(/\A[0-9a-f]{64}\z/)
    errors << "observer_incomplete" unless probe["observer_complete"] == true
    trace_payload = probe["trace_payload"]
    if trace_payload
      recomputed_trace_digest = Digest::SHA256.hexdigest(JSON.pretty_generate(trace_payload))
      errors << "runtime_trace_payload_digest_mismatch" unless recomputed_trace_digest == trace_digest
    elsif Array(exps).any? { |exp| exp["observed_method_signatures"] }
      errors << "runtime_trace_payload_missing_for_method_signatures"
    end

    verify_source_and_static_fields(doc, exps, errors)
    verify_runtime_evidence(doc, exps, trace_digest, revision, trace_payload, errors)
    verify_counts(doc, exps, errors)
    verify_examples(doc, errors)

    result(doc, errors)
  end

  private

  def load_document(errors)
    unless File.file?(@evidence_path)
      errors << "evidence_file_missing"
      return {}
    end
    JSON.parse(File.read(@evidence_path, encoding: "utf-8"))
  rescue JSON::ParserError, EncodingError
    errors << "invalid_json"
    {}
  end

  def revision_bound_to_history?(revision)
    return false unless revision.match?(/\A[0-9a-f]{40}\z/)

    _out, st = Open3.capture2("git", "merge-base", "--is-ancestor", revision, "HEAD", chdir: @repo_root, err: File::NULL)
    st.success?
  rescue StandardError
    false
  end

  def resolve_spec_path(doc)
    raw = doc["spec_path"].to_s
    return raw if !raw.empty? && File.file?(raw)

    marker = "test/fixtures/"
    if !raw.empty? && raw.include?(marker)
      candidate = File.join(@repo_root, raw[raw.index(marker)..])
      return candidate if File.file?(candidate)
    end
    raw
  end

  def verify_source_and_static_fields(doc, exps, errors)
    spec_path = resolve_spec_path(doc)
    unless !spec_path.empty? && File.file?(spec_path)
      errors << "source_spec_missing"
      return
    end

    actual_digest = Digest::SHA256.file(spec_path).hexdigest
    errors << "source_digest_mismatch" unless actual_digest == doc["source_digest"]

    static = RailsFormal::RSpecExpectationExtractor.extract_static(
      spec_path: spec_path,
      revision: doc["revision"].to_s,
      input_types_and_units: {}
    )
    errors << "static_parse_failed" unless static["parse_ok"]

    static_by_id = {}
    static.fetch("examples", []).each do |ex|
      Array(ex["expects"]).each do |exp|
        static_by_id[exp["expectation_id"]] = exp.merge("example_id" => ex["example_id"])
      end
    end

    exps.each do |exp|
      exp_id = exp["expectation_id"].to_s
      static_exp = static_by_id[exp_id]
      unless static_exp
        errors << "unexpected_expectation_id:#{exp_id}"
        next
      end
      errors << "tampered_expected_value:#{exp_id}" unless exp["expected_value"] == static_exp["expected_value"]
      matcher = exp["matcher"]
      static_matcher = static_exp["matcher"]
      matcher_matches = matcher.is_a?(Hash) && static_matcher.is_a?(Hash) &&
        static_matcher.all? { |key, value| matcher[key] == value } &&
        (matcher.keys - static_matcher.keys).all? { |key| key == "source_name" && matcher[key] == static_matcher["name"] }
      errors << "tampered_matcher:#{exp_id}" unless matcher_matches
      errors << "tampered_operation:#{exp_id}" unless exp["operation"] == static_exp["operation"]
      actual_location = exp["source_location"]
      expected_location = static_exp["source_location"]
      location_matches = actual_location.is_a?(Hash) && expected_location.is_a?(Hash) &&
        actual_location["file"] == expected_location["file"] && actual_location["line"] == expected_location["line"] &&
        %w[start_offset end_offset].all? do |field|
          !actual_location.key?(field) || actual_location[field] == expected_location[field]
        end
      errors << "tampered_source_location:#{exp_id}" unless location_matches
      errors << "tampered_source_digest:#{exp_id}" unless exp["source_digest"] == doc["source_digest"]
    end
    errors << "static_expectation_count_mismatch" unless static_by_id.length == exps.length
  end

  def verify_runtime_evidence(doc, exps, trace_digest, revision, trace_payload, errors)
    seen_execution_ids = {}
    claimed_trace_keys = {}
    exps.each do |exp|
      exp_id = exp["expectation_id"].to_s
      errors << "missing_expectation_id" if exp_id.empty?
      errors << "unknown_execution_status:#{exp_id}" unless VALID_EXECUTION_STATUSES.include?(exp["execution_status"])
      if exp["execution_status"] == "passed" && exp["hypothesis_only"] == true
        errors << "passed_marked_hypothesis:#{exp_id}"
      end
      if exp["extraction_status"] == "ambiguous_correspondence" && exp["execution_status"] == "passed"
        errors << "ambiguous_correspondence_claimed_success:#{exp_id}"
      end

      evidence = exp["runtime_evidence"]
      if evidence.nil?
        errors << "missing_runtime_evidence_field:#{exp_id}"
        evidence = []
      end
      unless evidence.is_a?(Array)
        errors << "runtime_evidence_not_array:#{exp_id}"
        evidence = []
      end

      passed_success_claim = exp["execution_status"] == "passed" &&
                             exp["extraction_status"] == "extracted" &&
                             exp["hypothesis_only"] != true
      errors << "success_without_runtime_evidence:#{exp_id}" if passed_success_claim && evidence.empty?

      evidence.each do |ev|
        unless ev.is_a?(Hash)
          errors << "runtime_evidence_not_object:#{exp_id}"
          next
        end
        exec_id = ev["execution_id"].to_s
        errors << "missing_execution_id:#{exp_id}" if exec_id.empty?
        if !exec_id.empty? && seen_execution_ids[exec_id]
          errors << "duplicate_execution_id:#{exec_id}"
        end
        seen_execution_ids[exec_id] = true if !exec_id.empty?

        errors << "evidence_expectation_id_mismatch:#{exp_id}" unless ev["expectation_id"] == exp["expectation_id"]
        errors << "evidence_source_digest_mismatch:#{exp_id}" unless ev["source_digest"] == doc["source_digest"]
        errors << "evidence_trace_digest_mismatch:#{exp_id}" unless ev["trace_digest"] == trace_digest
        errors << "evidence_revision_mismatch:#{exp_id}" unless ev["revision"] == revision
        node = ev["syntax_node"]
        unless node.is_a?(Hash) && node["id"] == exp["expectation_id"] && node["location"] == exp["source_location"]
          errors << "evidence_syntax_node_mismatch:#{exp_id}"
        end
        site = ev["call_site"]
        unless site.is_a?(Hash) && !site["file"].to_s.empty? && site["line"].is_a?(Integer) && site["line"].positive?
          errors << "evidence_call_site_invalid:#{exp_id}"
        end
        errors << "evidence_attempt_invalid:#{exp_id}" unless ev["attempt"].is_a?(Integer) && ev["attempt"].positive?
        errors << "evidence_iteration_invalid:#{exp_id}" unless ev["iteration"].is_a?(Integer) && ev["iteration"].positive?
        if ev.key?("runtime_call_ordinal")
          errors << "evidence_runtime_call_ordinal_invalid:#{exp_id}" unless ev["runtime_call_ordinal"].is_a?(Integer) && ev["runtime_call_ordinal"].positive?
          if trace_payload && ev["runtime_call_ordinal"].is_a?(Integer) &&
             !runtime_call_event_in_trace?(trace_payload, ev, site)
            errors << "evidence_runtime_call_not_bound_to_trace:#{exp_id}"
          end
          if trace_payload && ev["runtime_call_ordinal"].is_a?(Integer) &&
             ev["runtime_call_ordinal"].positive? && site.is_a?(Hash) &&
             !ev["runtime_example_id"].to_s.empty?
            claim_key = [
              ev["runtime_example_id"].to_s,
              normalized_trace_claim_file(site["file"]),
              site["line"],
              ev["runtime_call_ordinal"]
            ]
            if claimed_trace_keys[claim_key]
              errors << "duplicate_trace_claim:#{exp_id}"
            else
              claimed_trace_keys[claim_key] = true
            end
          end
        end
      end

      signatures = exp["observed_method_signatures"]
      unless signatures.nil?
        valid_signatures = signatures.is_a?(Array) && signatures.all? do |signature|
          signature.is_a?(Hash) && signature["name"].is_a?(String) && [true, false].include?(signature["responds"])
        end
        errors << "observed_method_signatures_invalid:#{exp_id}" unless valid_signatures
        if valid_signatures
          signatures.each do |signature|
            parameters = signature["parameters"]
            valid_parameters = if signature["responds"]
                                 parameters.nil? || (parameters.is_a?(Array) && parameters.all? do |parameter|
                                   parameter.is_a?(Array) && parameter.length == 2 &&
                                     %w[req opt rest keyreq key keyrest block nokey].include?(parameter[0]) &&
                                     (parameter[1].nil? || parameter[1].is_a?(String))
                                 end)
                               else
                                 parameters.nil?
                               end
            errors << "observed_method_parameters_invalid:#{exp_id}:#{signature['name']}" unless valid_parameters
          end
          first_evidence_snapshot = evidence.find { |ev| ev.is_a?(Hash) }&.[]("observed_method_signatures")
          errors << "evidence_method_signatures_mismatch:#{exp_id}" unless first_evidence_snapshot == signatures
          unless signature_snapshot_in_trace?(trace_payload, exp, signatures, evidence)
            errors << "method_signatures_not_bound_to_runtime_trace:#{exp_id}"
          end
        end
      end
    end
  end

  def normalized_trace_claim_file(file)
    raw = file.to_s
    return "external/#{File.basename(raw)}" if raw.start_with?("external/")

    expanded = File.expand_path(raw, @repo_root).tr("\\", "/")
    repo = File.expand_path(@repo_root).tr("\\", "/")
    prefix = "#{repo}/"
    return expanded.delete_prefix(prefix) if expanded.start_with?(prefix)

    "external/#{File.basename(expanded)}"
  end

  def runtime_call_event_in_trace?(trace_payload, evidence, evidence_site)
    return false unless trace_payload.is_a?(Hash) && trace_payload["observer_complete"] == true
    return false unless trace_payload["examples"].is_a?(Array) && evidence_site.is_a?(Hash)

    trace_payload.fetch("examples").any? do |example|
      next false unless example["id"] == evidence["runtime_example_id"]

      Array(example["expectation_calls"]).any? do |call|
        site = call["call_site"]
        same_source = if site.is_a?(Hash) && site["file"].to_s.start_with?("external/")
                        File.basename(evidence_site["file"].to_s) == site["file"].delete_prefix("external/")
                      else
                        site.is_a?(Hash) && site["file"] == evidence_site["file"]
                      end
        site.is_a?(Hash) && same_source && site["line"] == evidence_site["line"] &&
          call["iteration"] == evidence["runtime_call_ordinal"] && call["verb"] == evidence["verb"] &&
          call["matcher_class"] == evidence["matcher_class"] && call["outcome"] == evidence["outcome"] &&
          call["aggregated_failure"] == evidence["aggregated_failure"] && call["returned"] == evidence["returned"] &&
          call["exception"] == evidence["exception"]
      end
    end
  end

  def signature_snapshot_in_trace?(trace_payload, expectation, signatures, evidence)
    return false unless trace_payload.is_a?(Hash) && trace_payload["observer_complete"] == true
    return false unless trace_payload["examples"].is_a?(Array)

    line = expectation.dig("source_location", "line")
    return false unless line.is_a?(Integer)
    ordinal = evidence.find { |event| event.is_a?(Hash) }&.[]("runtime_call_ordinal")
    return false unless ordinal.is_a?(Integer) && ordinal.positive?

    trace_payload.fetch("examples").flat_map { |example| Array(example["expectation_calls"]) }.any? do |call|
      call.dig("call_site", "line") == line &&
        call["iteration"] == ordinal &&
        call["matcher_class"] == "RSpec::Matchers::BuiltIn::RespondTo" &&
        call["observed_method_signatures"] == signatures &&
        RailsFormal::RSpecExpectationExtractor.runtime_respond_to_signature_value(call["observed_respond_to_signature"]) == expectation["expected_value"]
    end
  end

  def verify_counts(doc, exps, errors)
    counts = doc["counts"]
    unless counts.is_a?(Hash)
      errors << "missing_counts"
      return
    end
    expected_success = exps.count do |e|
      e["execution_status"] == "passed" && e["extraction_status"] == "extracted" && e["hypothesis_only"] != true
    end
    expected_runtime_confirmed = exps.count { |e| Array(e["runtime_evidence"]).any? }
    expected = {
      "total_expectations" => exps.length,
      "static_candidates" => exps.length,
      "runtime_confirmed" => expected_runtime_confirmed,
      "success" => expected_success,
      "passed" => exps.count { |e| e["execution_status"] == "passed" },
      "failed" => exps.count { |e| e["execution_status"] == "failed" },
      "error" => exps.count { |e| e["execution_status"] == "error" },
      "pending" => exps.count { |e| e["execution_status"] == "pending" },
      "skipped" => exps.count { |e| e["execution_status"] == "skipped" },
      "not_reached" => exps.count { |e| e["execution_status"] == "not_reached" },
      "unknown" => exps.count { |e| e["execution_status"] == "unknown" }
    }
    expected.each do |key, value|
      errors << "count_mismatch:#{key}" unless counts[key] == value
    end
  end

  def verify_examples(doc, errors)
    examples = doc["examples"]
    examples ||= doc.dig("runtime_probe", "trace_payload", "examples")
    unless examples.is_a?(Array)
      errors << "missing_examples_array"
      return
    end
    errors << "zero_examples" if examples.empty?
    examples.each do |ex|
      id = ex.is_a?(Hash) ? (ex["example_id"] || ex["id"]) : nil
      status = ex.is_a?(Hash) ? (ex["status"] || ex["execution_status"]) : nil
      next if id.to_s != "" && status.is_a?(String)

      errors << "invalid_example_record"
    end
  end

  def result(doc, errors)
    unique_errors = errors.uniq
    {
      "schema_version" => 1,
      "kind" => "rails_formal_rspec_evidence_verification",
      "evidence_path" => File.expand_path(@evidence_path),
      "valid" => unique_errors.empty?,
      "errors" => unique_errors,
      "checked_expectations" => Array(doc["expectations"]).length
    }
  end
end

class MinitestEvidenceVerifier
  EXPECTED_KIND = "rails_formal_rspec_expectation_ir"
  VALID_EXECUTION_STATUSES = %w[passed failed error pending skipped not_reached unknown].freeze

  def initialize(evidence_path:, repo_root:, require_git_revision: true)
    @evidence_path = evidence_path
    @repo_root = repo_root
    @require_git_revision = require_git_revision
  end

  def verify
    errors = []
    doc = load_document(errors)
    return result(doc, errors) unless errors.empty?

    errors << "kind_mismatch" unless doc["kind"] == EXPECTED_KIND
    errors << "schema_version_not_1" unless doc["schema_version"] == 1
    errors << "framework_mismatch" unless doc["framework"] == "minitest"

    exps = doc["expectations"]
    unless exps.is_a?(Array) && !exps.empty?
      errors << "zero_expectations"
      exps = []
    end

    revision = doc["revision"].to_s
    errors << "revision_mismatch" unless revision_valid?(revision)

    extractor_digest = doc["extractor_sha256"].to_s
    errors << "invalid_extractor_sha256" unless extractor_digest.match?(/\A[0-9a-f]{64}\z/)

    probe = doc["runtime_probe"]
    unless probe.is_a?(Hash)
      errors << "missing_runtime_probe"
      probe = {}
    end
    trace_digest = probe["trace_digest"].to_s
    errors << "missing_runtime_trace_digest" unless trace_digest.match?(/\A[0-9a-f]{64}\z/)
    errors << "observer_incomplete" unless probe["observer_complete"] == true
    unless probe["source_digest_after_runtime"] == doc["source_digest"]
      errors << "source_digest_after_runtime_mismatch"
    end
    trace_payload = probe["trace_payload"]
    unless trace_payload.nil?
      recomputed_trace_digest = Digest::SHA256.hexdigest(JSON.pretty_generate(trace_payload))
      errors << "runtime_trace_payload_digest_mismatch" unless recomputed_trace_digest == trace_digest
      unless trace_payload.is_a?(Hash) && trace_payload["observer_complete"] == true
        errors << "trace_payload_observer_incomplete"
      end
      unless trace_payload.is_a?(Hash) && trace_payload["assertions"].is_a?(Array)
        errors << "trace_payload_missing_assertions"
      end
    end

    verify_source_and_static_fields(doc, exps, errors)
    verify_runtime_evidence(doc, exps, trace_digest, revision, trace_payload, errors)
    verify_counts(doc, exps, errors)

    result(doc, errors)
  end

  private

  def load_document(errors)
    unless File.file?(@evidence_path)
      errors << "evidence_file_missing"
      return {}
    end
    JSON.parse(File.read(@evidence_path, encoding: "utf-8"))
  rescue JSON::ParserError, EncodingError
    errors << "invalid_json"
    {}
  end

  def revision_valid?(revision)
    return false unless revision.match?(/\A[0-9a-f]{40}\z/)
    return true unless @require_git_revision

    _out, st = Open3.capture2("git", "merge-base", "--is-ancestor", revision, "HEAD", chdir: @repo_root, err: File::NULL)
    st.success?
  rescue StandardError
    false
  end

  def resolve_test_path(doc)
    raw = doc["spec_path"].to_s
    return raw if !raw.empty? && File.file?(raw)

    marker = "test/fixtures/"
    if !raw.empty? && raw.include?(marker)
      candidate = File.join(@repo_root, raw[raw.index(marker)..])
      return candidate if File.file?(candidate)
    end
    raw
  end

  def verify_source_and_static_fields(doc, exps, errors)
    test_path = resolve_test_path(doc)
    unless !test_path.empty? && File.file?(test_path)
      errors << "source_test_missing"
      return
    end

    actual_digest = Digest::SHA256.file(test_path).hexdigest
    errors << "source_digest_mismatch" unless actual_digest == doc["source_digest"]

    static_rows = begin
      RailsFormal::RSpecExpectationExtractor.extract_minitest_static(
        test_path: test_path,
        revision: doc["revision"].to_s,
        input_types_and_units: {}
      )
    rescue StandardError
      errors << "static_parse_failed"
      []
    end

    static_by_id = {}
    Array(static_rows).each do |row|
      static_by_id[row["expectation_id"]] = row if row.is_a?(Hash)
    end

    exps.each do |exp|
      exp_id = exp["expectation_id"].to_s
      static_exp = static_by_id[exp_id]
      unless static_exp
        errors << "unexpected_expectation_id:#{exp_id}"
        next
      end

      runtime_resolution_valid = exp["expected_value_source"] == "source_bound_runtime_assertion_argument" &&
        static_exp["extraction_status"] == "unsupported_expected_expression" &&
        %w[assert_equal refute_equal].include?(static_exp.dig("matcher", "name")) &&
        exp["runtime_expected_value_status"] == "observed" &&
        exp.key?("runtime_expected_value") &&
        exp["expected_value"] == exp["runtime_expected_value"] &&
        exp["matcher"].is_a?(Hash) && exp["matcher"]["supported"] == true
      unless runtime_resolution_valid
        errors << "tampered_expected_value:#{exp_id}" unless exp["expected_value"] == static_exp["expected_value"]
      end

      matcher = exp["matcher"]
      static_matcher = static_exp["matcher"]
      matcher_matches = if runtime_resolution_valid
        matcher.is_a?(Hash) && static_matcher.is_a?(Hash) &&
          matcher.merge("supported" => static_matcher["supported"]) == static_matcher
      else
        matcher.is_a?(Hash) && static_matcher.is_a?(Hash) &&
          static_matcher.all? { |key, value| matcher[key] == value } &&
          (matcher.keys - static_matcher.keys).all? { |key| key == "source_name" && matcher[key] == static_matcher["name"] }
      end
      errors << "tampered_matcher:#{exp_id}" unless matcher_matches

      errors << "tampered_operation:#{exp_id}" unless exp["operation"] == static_exp["operation"]
      actual_location = exp["source_location"]
      expected_location = static_exp["source_location"]
      location_matches = actual_location.is_a?(Hash) && expected_location.is_a?(Hash) &&
        actual_location["file"] == expected_location["file"] && actual_location["line"] == expected_location["line"] &&
        %w[start_offset end_offset].all? do |field|
          !actual_location.key?(field) || actual_location[field] == expected_location[field]
        end
      errors << "tampered_source_location:#{exp_id}" unless location_matches
      errors << "tampered_source_digest:#{exp_id}" unless exp["source_digest"] == doc["source_digest"]
    end
    errors << "static_expectation_count_mismatch" unless static_by_id.length == exps.length
  end

  def verify_runtime_evidence(doc, exps, trace_digest, revision, trace_payload, errors)
    seen_execution_ids = {}
    claimed_trace_indices = {}
    exps.each do |exp|
      exp_id = exp["expectation_id"].to_s
      errors << "missing_expectation_id" if exp_id.empty?
      errors << "unknown_execution_status:#{exp_id}" unless VALID_EXECUTION_STATUSES.include?(exp["execution_status"])
      if exp["execution_status"] == "passed" && exp["hypothesis_only"] == true
        errors << "passed_marked_hypothesis:#{exp_id}"
      end
      if exp["extraction_status"] == "ambiguous_correspondence" && exp["execution_status"] == "passed"
        errors << "ambiguous_correspondence_claimed_success:#{exp_id}"
      end
      if trace_payload.nil? && exp["execution_status"] == "passed" &&
         exp["extraction_status"] == "extracted" && exp["hypothesis_only"] != true
        errors << "missing_trace_payload_for_passed_expectation:#{exp_id}"
      end

      evidence = exp["runtime_evidence"]
      if evidence.nil?
        errors << "missing_runtime_evidence_field:#{exp_id}"
        evidence = []
      end
      unless evidence.is_a?(Array)
        errors << "runtime_evidence_not_array:#{exp_id}"
        evidence = []
      end
      if exp["execution_status"] == "passed" && evidence.empty?
        errors << "success_without_runtime_evidence:#{exp_id}"
      end
      if exp["expected_value_source"] == "source_bound_runtime_assertion_argument"
        first_event = evidence.find { |ev| ev.is_a?(Hash) }
        unless first_event && first_event["expected_argument_serializable"] == true &&
               first_event["expected_argument"] == exp["expected_value"]
          errors << "tampered_expected_value:#{exp_id}"
        end
      end

      evidence.each do |ev|
        unless ev.is_a?(Hash)
          errors << "runtime_evidence_not_object:#{exp_id}"
          next
        end
        exec_id = ev["execution_id"].to_s
        errors << "missing_execution_id:#{exp_id}" if exec_id.empty?
        if !exec_id.empty? && seen_execution_ids[exec_id]
          errors << "duplicate_execution_id:#{exec_id}"
        end
        seen_execution_ids[exec_id] = true if !exec_id.empty?

        errors << "evidence_expectation_id_mismatch:#{exp_id}" unless ev["expectation_id"] == exp["expectation_id"]
        errors << "evidence_source_digest_mismatch:#{exp_id}" unless ev["source_digest"] == doc["source_digest"]
        errors << "evidence_trace_digest_mismatch:#{exp_id}" unless ev["trace_digest"] == trace_digest
        errors << "evidence_revision_mismatch:#{exp_id}" unless ev["revision"] == revision
        node = ev["syntax_node"]
        unless node.is_a?(Hash) && node["id"] == exp["expectation_id"] && node["location"] == exp["source_location"]
          errors << "evidence_syntax_node_mismatch:#{exp_id}"
        end
        site = ev["call_site"]
        unless site.is_a?(Hash) && !site["file"].to_s.empty? && site["line"].is_a?(Integer) && site["line"].positive?
          errors << "evidence_call_site_invalid:#{exp_id}"
        end
        errors << "evidence_attempt_invalid:#{exp_id}" unless ev["attempt"].is_a?(Integer) && ev["attempt"].positive?
        errors << "evidence_iteration_invalid:#{exp_id}" unless ev["iteration"].is_a?(Integer) && ev["iteration"].positive?
      end

      if trace_payload.is_a?(Hash) && trace_payload["assertions"].is_a?(Array) &&
         evidence.is_a?(Array) && !evidence.empty? && evidence.all? { |ev| ev.is_a?(Hash) }
        assertions = trace_payload["assertions"]
        first_serializable = evidence.find { |ev| ev["target_serializable"] == true }
        if first_serializable
          if exp.key?("observed_value") && exp["observed_value"] != first_serializable["observed_value"]
            errors << "evidence_observed_value_mismatch:#{exp_id}"
          end
          if exp["runtime_expected_value_status"] == "observed" &&
             exp["runtime_expected_value"] != first_serializable["expected_argument"]
            errors << "evidence_runtime_expected_value_mismatch:#{exp_id}"
          end
        end

        evidence.each do |ev|
          ev_site = ev["call_site"]
          matched_index = assertions.each_index.find do |idx|
            next false if claimed_trace_indices[idx]

            assertion = assertions[idx]
            next false unless assertion.is_a?(Hash)

            trace_site = assertion["call_site"]
            next false unless trace_site.is_a?(Hash) && ev_site.is_a?(Hash) &&
              trace_site["line"] == ev_site["line"]

            ev_file = ev_site["file"].to_s
            trace_file = trace_site["file"].to_s
            file_matches = trace_file == RailsFormal::RSpecExpectationExtractor.runtime_trace_path(ev_file) ||
              trace_file == ev_file ||
              (trace_file.start_with?("external/") && File.basename(ev_file) == trace_file.delete_prefix("external/"))
            next false unless file_matches
            next false unless assertion["method"] == ev["matcher_class"]
            next false unless assertion["outcome"] == ev["outcome"]
            if ev["expected_argument_serializable"] == true || assertion["expected_arg_serializable"] == true
              next false unless assertion["expected_arg"] == ev["expected_argument"]
            end
            if ev["target_serializable"] == true
              next false unless assertion["actual_arg"] == ev["observed_value"]
            end
            true
          end
          if matched_index
            claimed_trace_indices[matched_index] = true
          else
            errors << "evidence_runtime_event_not_bound_to_trace:#{exp_id}"
          end
        end
      end
    end
  end

  def verify_counts(doc, exps, errors)
    counts = doc["counts"]
    unless counts.is_a?(Hash)
      errors << "missing_counts"
      return
    end
    expected_success = exps.count do |e|
      e["execution_status"] == "passed" && e["extraction_status"] == "extracted" && e["hypothesis_only"] != true
    end
    expected = {
      "total_expectations" => exps.length,
      "static_candidates" => exps.length,
      "runtime_confirmed" => exps.count { |e| Array(e["runtime_evidence"]).any? },
      "success" => expected_success,
      "extracted" => exps.count { |e| e["extraction_status"] == "extracted" },
      "unsupported_matcher" => exps.count { |e| e["extraction_status"] == "unsupported_matcher" },
      "ambiguous_correspondence" => exps.count { |e| e["extraction_status"] == "ambiguous_correspondence" },
      "passed" => exps.count { |e| e["execution_status"] == "passed" },
      "failed" => exps.count { |e| e["execution_status"] == "failed" },
      "error" => exps.count { |e| e["execution_status"] == "error" },
      "pending" => exps.count { |e| e["execution_status"] == "pending" },
      "skipped" => exps.count { |e| e["execution_status"] == "skipped" },
      "not_reached" => exps.count { |e| e["execution_status"] == "not_reached" },
      "unknown" => exps.count { |e| e["execution_status"] == "unknown" }
    }
    expected.each do |key, value|
      errors << "count_mismatch:#{key}" unless counts[key] == value
    end
  end

  def result(doc, errors)
    unique_errors = errors.uniq
    {
      "schema_version" => 1,
      "kind" => "rails_formal_minitest_evidence_verification",
      "evidence_path" => File.expand_path(@evidence_path),
      "valid" => unique_errors.empty?,
      "errors" => unique_errors,
      "checked_expectations" => Array(doc["expectations"]).length
    }
  end
end

if $PROGRAM_NAME == __FILE__
  opts = { repo_root: File.expand_path("..", __dir__), evidence: nil, framework: "rspec" }
  OptionParser.new do |o|
    o.banner = "Usage: ruby tools/verify_rspec_expectation_evidence.rb --evidence PATH [--repo-root PATH] [--framework rspec|minitest]"
    o.on("--evidence PATH", "Expectation IR evidence JSON") { |v| opts[:evidence] = v }
    o.on("--repo-root PATH", "Repository root") { |v| opts[:repo_root] = v }
    o.on("--framework NAME", "Framework: rspec or minitest") { |v| opts[:framework] = v }
  end.parse!
  raise ArgumentError, "--evidence is required" unless opts[:evidence]
  unless %w[rspec minitest].include?(opts[:framework])
    warn "invalid framework: #{opts[:framework]}"
    exit 1
  end

  verifier_class = opts[:framework] == "minitest" ? MinitestEvidenceVerifier : RSpecEvidenceVerifier
  report = verifier_class.new(
    evidence_path: opts[:evidence],
    repo_root: opts[:repo_root]
  ).verify
  puts JSON.pretty_generate(report)
  exit(report["valid"] ? 0 : 1)
end
