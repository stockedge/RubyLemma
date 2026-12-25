# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/ml50/extraction"

class ML50ExtractionTest < Minitest::Test
  E = ML50::Extraction
  ROOT = File.expand_path("..", __dir__)
  FIXTURE = File.join(ROOT, "test/fixtures/ml50/extraction/neutral_repo")
  TOOL = File.join(ROOT, "tools/ml50_extraction.rb")
  RUBY = RbConfig.ruby
  FRAMEWORKS = %w[rails django fastapi spring aspnet go node].freeze
  COMMIT = "0" * 40
  GENERATED_AT = "2026-12-13T00:00:00Z"

  def setup
    @temporary = []
  end

  def teardown
    @temporary.each { |dir| FileUtils.remove_entry(dir) if Dir.exist?(dir) }
  end

  def repo_copy
    dir = Dir.mktmpdir("ml50-extraction-")
    @temporary << dir
    FileUtils.cp_r(File.join(FIXTURE, "."), dir)
    dir
  end

  def extract(root, adapters: nil)
    E.extract(root: root, adapters: adapters, generated_at: GENERATED_AT, commit: COMMIT)
  end

  def deep_copy(value)
    JSON.parse(JSON.generate(value))
  end

  def modified_adapters
    dir = Dir.mktmpdir("ml50-adapters-")
    @temporary << dir
    Dir.glob(File.join(E.adapters_dir, "*.json")).each { |path| FileUtils.cp(path, dir) }
    yield dir
    E.load_adapters(dir: dir)
  end

  def test_neutral_repo_extracts_all_frameworks_with_independent_coverage
    manifest = extract(FIXTURE)
    assert_equal FRAMEWORKS.sort, manifest.fetch("apps").map { |app| app.fetch("framework") }.sort
    assert_equal 7, manifest.fetch("apps").length
    assert_equal 19, manifest.fetch("inventory").fetch("totals").fetch("sources")
    assert_equal 7, manifest.fetch("inventory").fetch("totals").fetch("dependencies")
    assert_equal 23, manifest.fetch("candidates").length
    assert_empty manifest.fetch("unmodeled")
    manifest.fetch("candidates").each do |candidate|
      assert_equal "ml50.extraction.candidate.v1", candidate.fetch("contract_version")
      assert_equal 1, candidate.fetch("evidence").length
      assert_match(/\A[0-9a-f]{64}\z/, candidate.dig("span", "line_sha256"))
      assert_match(/\A[0-9a-f]{64}\z/, candidate.dig("producer", "adapter_sha256"))
    end

    report = E.validate(manifest: manifest, root: FIXTURE)
    assert_equal "verified", report.fetch("status"), report.fetch("blockers").join("\n")
    assert_equal true, report.fetch("ok")
    assert_equal 23, report.dig("coverage", "expected_candidates")
    assert_equal 23, report.dig("coverage", "submitted_candidates")
    assert_equal 23, report.dig("coverage", "matched_candidates")
    assert_empty report.dig("coverage", "missing_candidates")
    assert_empty report.dig("coverage", "fabricated_candidates")
    assert_equal FRAMEWORKS.sort, report.dig("coverage", "by_framework").keys.sort
    report.dig("coverage", "by_framework").each_value do |coverage|
      assert_equal 1.0, coverage.fetch("coverage_ratio")
      assert_equal 0, coverage.fetch("rejected")
      assert_equal 0, coverage.fetch("unknown")
    end
    assert_equal "bound", report.dig("dependencies", "status")
    assert_equal "neutral", report.dig("data_policy", "status")
    assert_equal true, report.dig("inventory", "matches")
    assert_includes report.fetch("criterion_ids"), "106.ML50-21.representative_frameworks"
  end

  def test_fabricated_expression_or_span_is_rejected_independently
    manifest = extract(FIXTURE)
    fabricated = deep_copy(manifest)
    fabricated.fetch("candidates").first.fetch("expression")["text"] = "always true"
    report = E.validate(manifest: fabricated, root: FIXTURE)
    assert_equal "rejected", report.fetch("status")
    assert_match(/expression is not the expression at the cited source span/, report.fetch("blockers").join("\n"))
    assert_equal "rejected", report.fetch("candidates").find { |item| item["id"] == fabricated.fetch("candidates").first.fetch("id") }
                                .fetch("status")

    shifted = deep_copy(manifest)
    shifted.fetch("candidates").first.fetch("span")["start_line"] += 1
    report = E.validate(manifest: shifted, root: FIXTURE)
    assert_equal "rejected", report.fetch("status")
    assert_match(/span line|does not identify|rule does not match/, report.fetch("blockers").join("\n"))
  end

  def test_missing_source_span_or_evidence_fails_closed
    manifest = extract(FIXTURE)
    missing_span = deep_copy(manifest)
    missing_span.fetch("candidates").first.delete("span")
    report = E.validate(manifest: missing_span, root: FIXTURE)
    assert_equal "rejected", report.fetch("status")
    assert_match(/missing required property "span"/, report.fetch("blockers").join("\n"))

    missing_evidence = deep_copy(manifest)
    missing_evidence.fetch("candidates").first.delete("evidence")
    report = E.validate(manifest: missing_evidence, root: FIXTURE)
    assert_equal "rejected", report.fetch("status")
    assert_match(/missing required property "evidence"/, report.fetch("blockers").join("\n"))
  end

  def test_unsupported_framework_is_rejected
    manifest = extract(FIXTURE)
    invalid = deep_copy(manifest)
    invalid.fetch("apps").first["framework"] = "laravel"
    report = E.validate(manifest: invalid, root: FIXTURE)
    assert_equal "rejected", report.fetch("status")
    assert_match(/unsupported framework "laravel"/, report.fetch("blockers").join("\n"))
  end

  def test_omitted_candidate_is_detected_by_independent_coverage
    manifest = extract(FIXTURE)
    incomplete = deep_copy(manifest)
    incomplete.fetch("candidates").shift
    report = E.validate(manifest: incomplete, root: FIXTURE)
    assert_equal "rejected", report.fetch("status")
    assert_match(/manifest omitted|not derivable/, report.fetch("blockers").join("\n"))
    assert_equal 1, report.dig("coverage", "missing_candidates").length
  end

  def test_unmodeled_callback_is_rejected_unless_the_adapter_contracts_it
    dir = repo_copy
    model = File.join(dir, "rails_app/app/models/leave_request.rb")
    File.write(model, File.read(model) + "  before_save :normalize_days\n")
    manifest = extract(dir)
    assert_equal 1, manifest.fetch("unmodeled").length
    assert_equal "rejected", manifest.fetch("unmodeled").first.fetch("disposition")
    report = E.validate(manifest: manifest, root: dir)
    assert_equal "rejected", report.fetch("status")
    assert_match(/unmodeled callback is not contracted/, report.fetch("blockers").join("\n"))

    contracted = modified_adapters do |adapter_dir|
      path = File.join(adapter_dir, "rails.json")
      adapter = JSON.parse(File.read(path))
      adapter.fetch("contracts") << {
        "construct" => "callback",
        "contract_id" => "rails.callback.not_modeled.v1",
        "reason" => "The callback is outside the extracted rule frame; its state effect is not modeled.",
        "effects_modeled" => false
      }
      File.write(path, JSON.pretty_generate(adapter) + "\n")
    end
    manifest = extract(dir, adapters: contracted)
    report = E.validate(manifest: manifest, root: dir, adapters: contracted)
    assert_empty report.fetch("blockers")
    assert_equal "incomplete", report.fetch("status")
    assert_equal 1, report.dig("unmodeled", "contracted")
    assert_equal "rails.callback.not_modeled.v1", report.dig("unmodeled", "findings").first.fetch("contract_id")
  end

  def test_dependency_version_change_invalidates_evidence
    dir = repo_copy
    manifest = extract(dir)
    lockfile = File.join(dir, "rails_app/Gemfile.lock")
    File.write(lockfile, File.read(lockfile).sub("8.0.5.2", "8.0.5.3"))
    report = E.validate(manifest: manifest, root: dir)
    assert_equal "rejected", report.fetch("status")
    assert_equal false, report.dig("dependencies", "bound")
    assert_match(/dependency evidence invalidated/, report.fetch("blockers").join("\n"))
    assert_includes report.dig("dependencies", "invalidated").map { |entry| entry.fetch("path") }, "rails_app/Gemfile.lock"
  end

  def test_non_neutral_source_or_expression_is_rejected
    dir = repo_copy
    model = File.join(dir, "rails_app/app/models/leave_request.rb")
    File.write(model, File.read(model) + "# escalation: alice@acme.org\n")
    report = E.validate(manifest: extract(dir), root: dir)
    assert_equal "rejected", report.fetch("status")
    assert_equal "rejected", report.dig("data_policy", "status")
    assert_match(/non-neutral data/, report.fetch("blockers").join("\n"))

    findings = ML50::DataPolicy.findings("token AKIA" + ("A" * 16))
    assert_equal ["aws_access_key"], findings.map(&:kind)
    assert ML50::DataPolicy.clean?("contact: neutral@example.com")
  end

  def test_low_confidence_rule_stays_unknown_and_is_not_counted_as_verified
    adapters = modified_adapters do |adapter_dir|
      path = File.join(adapter_dir, "rails.json")
      adapter = JSON.parse(File.read(path))
      rule = adapter.fetch("rules").find { |item| item.fetch("id") == "rails.policy.within_balance" }
      rule["confidence"] = 0.5
      rule["unknowns"] = ["The policy receiver may be resolved dynamically."]
      File.write(path, JSON.pretty_generate(adapter) + "\n")
    end
    manifest = extract(FIXTURE, adapters: adapters)
    report = E.validate(manifest: manifest, root: FIXTURE, adapters: adapters)
    assert_equal "incomplete", report.fetch("status")
    assert_empty report.fetch("blockers")
    unknown = report.fetch("candidates").find { |candidate| candidate["status"] == "unknown" }
    refute_nil unknown
    assert_equal "rails.policy.within_balance", unknown.fetch("rule_id")
    assert_operator report.dig("coverage", "by_framework", "rails", "verified"), :<,
                    report.dig("coverage", "by_framework", "rails", "expected")
  end

  def test_cli_extract_and_validate_round_trip_and_reject_tampering
    manifest_path = File.join(Dir.mktmpdir("ml50-cli-"), "manifest.json")
    report_path = File.join(File.dirname(manifest_path), "report.json")
    @temporary << File.dirname(manifest_path)
    stdout, stderr, status = Open3.capture3(
      RUBY, TOOL, "extract", "--root", FIXTURE, "--output", manifest_path,
      "--generated-at", GENERATED_AT, "--commit", COMMIT
    )
    assert status.success?, "#{stdout}\n#{stderr}"
    assert File.file?(manifest_path)
    stdout, stderr, status = Open3.capture3(
      RUBY, TOOL, "validate", "--root", FIXTURE, "--manifest", manifest_path, "--output", report_path
    )
    assert status.success?, "#{stdout}\n#{stderr}"
    report = JSON.parse(File.read(report_path))
    assert_equal "verified", report.fetch("status")

    tampered = JSON.parse(File.read(manifest_path))
    tampered.fetch("candidates").first.fetch("span")["line_sha256"] = "f" * 64
    File.write(manifest_path, JSON.pretty_generate(tampered) + "\n")
    _stdout, _stderr, status = Open3.capture3(
      RUBY, TOOL, "validate", "--root", FIXTURE, "--manifest", manifest_path
    )
    assert_equal 3, status.exitstatus
  end
end
