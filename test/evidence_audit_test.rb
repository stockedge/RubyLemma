# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/evidence"
require_relative "../lib/rails_formal/evidence_audit"
require_relative "../lib/rails_formal/semantic_preservation"

class EvidenceAuditTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)

  def test_rspec_be_falsy_is_classified_as_supported_truthiness
    Dir.mktmpdir do |directory|
      path = File.join(directory, "falsy_spec.rb")
      File.write(path, "RSpec.describe { it { expect(nil).to be_falsy } }\n")

      report = RailsFormal::EvidenceAudit.matcher_audit(path)
      finding = report.fetch("findings").find { |row| row["name"] == "be_falsy" }

      assert_equal "supported", RailsFormal::EvidenceAudit::MATCHERS.fetch("be_falsy")
      assert_equal "post_state", RailsFormal::EvidenceAudit::MATCHER_PHASES.fetch("be_falsy")
      assert_equal "supported", finding.fetch("status")
      assert_equal "supported", finding.fetch("classification")
    end
  end

  def test_integer_collection_include_alias_uses_the_proved_membership_subset
    Dir.mktmpdir do |directory|
      path = File.join(directory, "include_alias_spec.rb")
      File.write(path, <<~RUBY)
        expect([1, 2, 4]).to a_collection_including(2)
        expect([1, 2, 4]).to a_collection_including(2, 4)
        expect([1, 2, 4]).to a_collection_including("2")
        expect({ count: 2 }).to a_hash_including(count: 2)
        expect("value").to a_string_including("val")
      RUBY

      report = RailsFormal::EvidenceAudit.matcher_audit(path)
      include_findings = report.fetch("findings").select { |row| row["category"] == "value_or_block_matcher" }

      assert_equal %w[supported supported unsupported unsupported unsupported], include_findings.map { |row| row.fetch("status") }
      assert_equal "a_collection_including", include_findings.first.fetch("name")
      assert_equal "supported", RailsFormal::EvidenceAudit::MATCHERS.fetch("a_collection_including")
    end
  end

  def test_independent_inventory_recognizes_collection_include_alias
    Dir.mktmpdir do |root|
      path = File.join(root, "spec", "include_alias_spec.rb")
      FileUtils.mkdir_p(File.dirname(path))
      File.write(path, "RSpec.describe { it { expect([1, 2]).to a_collection_including(2) } }\n")

      inventory = RailsFormal::EvidenceIndependentVerifier.assertion_inventory(path, root: root)

      assert_equal "complete_static_subset", inventory.fetch("status")
      assertion = inventory.fetch("assertions").fetch(0)
      assert_equal "supported", assertion.fetch("classification")
      assert_equal "a_collection_including", assertion.fetch("matcher")
    end
  end

  def test_minitest_failure_and_exception_alternatives_keep_their_operands
    observed_status = 409
    failure = assert_raises(Minitest::Assertion) { assert_equal 201, observed_status }
    assert_match(/201.*409/m, failure.message)
    assert_raises(ArgumentError, KeyError, "context") { raise KeyError }
    Dir.mktmpdir("assertions", __dir__) do |dir|
      path = File.join(dir, "sample_test.rb")
      File.write(path, <<~RUBY)
        def test_sample
          assert_equal 201, observed_status
          assert_raises(ArgumentError, KeyError, "context") { raise KeyError }
          assert_operator count, :>, 0, "context"
          assert_raises(dynamic_class) { run }
          assert_raises(KeyError)
        end
      RUBY
      records = RailsFormal::EvidenceExtractor.new(root: ROOT).extract([path]).fetch("evidence")
      assertions = records.map { |r| r.fetch("data") }.select { |data| data.key?("matcher") }
      assert_equal 5, assertions.length
      eq, exceptions, operator, dynamic, missing = assertions
      assert_equal "201", eq.dig("expected", "source")
      assert_equal "observed_status", eq.dig("actual", "source")
      assert eq.fetch("preserved_on_failure")
      assert_equal "ArgumentError, KeyError", exceptions.dig("expected", "source")
      assert_equal "supported", exceptions.fetch("semantic_status")
      assert_equal ":>, 0", operator.dig("expected", "source")
      assert_equal "unsupported", dynamic.fetch("semantic_status")
      assert_equal "unsupported", missing.fetch("semantic_status")
    end
  end

  def test_matcher_audit_does_not_discard_unmodelled_constraints
    Dir.mktmpdir do |directory|
      path = File.join(directory, "constraints_spec.rb")
      [
        "expect(x).to eq(1).or(eq(2))",
        "expect(x).to eq(1, 2)",
        "expect(x).to eq()",
        "expect(x).to eq(other())",
        'expect(x).to eq("value #{x}")',
        "expect(x).to eq(1) { verify }",
        "expect(x).to eq(1), custom_message",
        "expect(x, y).to eq(1)",
        "expect(x).to @matcher",
        "expect(x).to be_truthy(false)",
        "expect(x).to include()",
        "expect { run }.to change { x }.by(offset)",
        "expect { run }.to change { x }.from(0).to(target)",
        "expect(x).to_not eq(1).or(eq(2))",
        "expect(x).to raise_error(Error)",
        "expect { run }.not_to raise_error(Error)",
        "expect { run }.to_not change { x }.by(1)",
        "expect { run }.not_to change { x }.from(1).to(2)",
        "expect { run }.to change { x }.to(2)",
        "expect { run }.to change(obj, :count)",
        "expect(x).to be_truthy.and(eq(true))",
        "expect { run }.to raise_error(Error, /message/)",
        "expect { run }.to raise_error(Error) { |e| verify(e) }",
        "expect { run }.to raise_error(Error).with_message('message')",
        "expect { run }.to change { x }.by(1).to(2)",
        "expect { run }.to change { x }.from(0).from(1).to(2)",
        "expect { run }.to change { x }.by(1, 2)"
      ].each do |source|
        File.write(path, source)
        report = RailsFormal::EvidenceAudit.matcher_audit(path)
        assert_equal "has_unsupported_constructs", report.fetch("status"), source
        assert_equal "unsupported", report.fetch("expectations").first.fetch("classification"), source
      end
    end
  end

  def test_expected_values_use_ruby_literal_semantics_without_executing_expressions
    Dir.mktmpdir do |dir|
      path = File.join(dir, "literals_spec.rb")
      File.write(path, <<~'RUBY')
        expect(status).to eq(0x10)
        expect(status).to eq(1_000)
        expect(status).to eq("a\nb")
        expect(status).to eq(:ok)
        expect(status).to eq("ok")
        expect(status).to eq(nil)
        expect(status).to eq(raise("must not execute"))
        expect { run }.to change { x }.by(-0x10)
        expect(status).to @matcher
      RUBY
      result = RailsFormal::EvidenceAudit.matcher_audit(path)
      records = result.fetch("expectations")
      assert_equal 9, records.length
      assert_equal 7, result.dig("denominators", "supported_expectations")
      assert_equal [16, 1000, "a\nb", "ok", "ok", nil], records.take(6).map { |r| r.dig("expected", "value") }
      assert_equal %w[symbol string nil], records[3..5].map { |r| r.dig("expected", "literal_type") }
      assert records[5].fetch("expected").key?("value")
      refute records[6].fetch("expected").key?("value")
      assert_equal "unsupported", records[6].fetch("status")
      assert_equal(-16, records[7].dig("expected", "by"))
      assert_equal "expect(status).to @matcher", records.last.fetch("source")
      assert_equal "unsupported", records.last.fetch("classification")
    end
  end

  def test_matcher_audit_classifies_supported_and_unsupported_constructs
    report = RailsFormal::EvidenceAudit.matcher_audit(File.join(ROOT, "test/fixtures/evidence/spec/matchers_spec.rb"))
    assert_equal "has_unsupported_constructs", report.fetch("status")
    names = report.fetch("findings").map { |finding| finding.fetch("name") }
    assert_includes names, "eq"
    assert_includes names, "change"
    assert_includes names, "raise_error"
    assert_includes names, "let"
    assert_includes names, "allow"
    assert_includes names, "match"
    assert_operator report.fetch("counts").fetch("unsupported"), :>, 0
  end

  def test_custom_matchers_are_unsupported
    Dir.mktmpdir do |directory|
      path = File.join(directory, "custom_spec.rb")
      File.write(path, "it 'x' do\n  expect(value).to be_even\n  expect(value).to satisfy { |v| v > 0 }\nend\n")
      report = RailsFormal::EvidenceAudit.matcher_audit(path)
      assert_equal "has_unsupported_constructs", report.fetch("status")
      names = report.fetch("findings").map { |finding| finding.fetch("name") }
      assert_includes names, "be_even"
      assert_includes names, "satisfy"
    end
  end

  def test_evidence_audit_validates_provenance_and_denominators
    document = RailsFormal::EvidenceExtractor.new(root: ROOT).extract(
      %w[rails_example/spec/leave_approval_spec.rb test/fixtures/evidence/db/unsupported.sql]
    )
    report = RailsFormal::EvidenceAudit.audit_evidence(document, root: ROOT)
    assert_equal "valid", report.fetch("status"), report.fetch("issues").join("\n")
    assert_equal 2, report.dig("denominators", "sources")
    assert_operator report.dig("denominators", "evidence"), :>, 0
    assert_operator report.dig("denominators", "uninterpreted_constructs"), :>, 0
  end

  def test_evidence_audit_rejects_stale_and_missing_provenance
    document = RailsFormal::EvidenceExtractor.new(root: ROOT).extract(%w[rails_example/spec/leave_approval_spec.rb])
    document["evidence"].first["source"]["sha256"] = "0" * 64
    document["coverage"].first["uninterpreted_construct_count"] += 1
    report = RailsFormal::EvidenceAudit.audit_evidence(document, root: ROOT)
    assert_equal "invalid", report.fetch("status")
    assert_includes report.fetch("issues").join(" "), "stale"
    assert_includes report.fetch("issues").join(" "), "drift"
  end

  def test_observation_isolation_detects_interference_and_incomplete_trace
    document = JSON.parse(File.read(File.join(ROOT, "test/fixtures/evidence/observation_isolated.json")))
    assert_equal "isolated", RailsFormal::EvidenceAudit.observation_isolation(document).fetch("status")

    document["post_state_baseline"]["used"] = 0
    assert_equal "observer_interference", RailsFormal::EvidenceAudit.observation_isolation(document).fetch("status")

    document = JSON.parse(File.read(File.join(ROOT, "test/fixtures/evidence/observation_isolated.json")))
    document["observed_events"] = ["request_read"]
    assert_equal "observed_trace_incomplete", RailsFormal::EvidenceAudit.observation_isolation(document).fetch("status")
  end

  def test_unscanned_sources_are_explicit_and_falsified_commit_is_rejected
    document = RailsFormal::EvidenceExtractor.new(root: ROOT).extract(
      ["test/fixtures/contracts/native_auth_kani.txt"]
    )
    report = RailsFormal::EvidenceAudit.audit_evidence(document, root: ROOT)
    assert_equal "valid", report.fetch("status")
    assert_equal 1, report.dig("denominators", "coverage_not_scanned")

    document = RailsFormal::EvidenceExtractor.new(root: ROOT).extract(
      ["rails_example/spec/leave_approval_spec.rb"]
    )
    document["repository"]["commit"] = "0" * 40
    report = RailsFormal::EvidenceAudit.audit_evidence(document, root: ROOT)
    assert_equal "invalid", report.fetch("status")
    assert_includes report.fetch("issues").join(" "), "commit"
  end

  def test_observation_isolation_requires_reproducibility
    document = JSON.parse(File.read(File.join(ROOT, "test/fixtures/evidence/observation_isolated.json")))
    document["reproducible"] = false
    assert_equal "unknown", RailsFormal::EvidenceAudit.observation_isolation(document).fetch("status")
  end

  def test_observation_requires_independent_baselines_order_and_multiplicity
    audit = RailsFormal::EvidenceAudit.method(:observation_isolation)
    doc = JSON.parse(File.read(File.join(ROOT, "test/fixtures/evidence/observation_isolated.json")))
    %w[pre_state_baseline post_state_baseline unobserved_events expected].each do |key|
      assert_equal "incomplete_observation", audit.call(doc.except(key)).fetch("status"), key
    end
    events = doc.fetch("observed_events")
    extra = events + [events.first]
    duplicate = audit.call(doc.merge("observed_events" => extra, "unobserved_events" => extra))
    assert_equal "unexpected_events", duplicate.fetch("status")
    assert_equal [events.first], duplicate.fetch("extra_events")
    missing = audit.call(doc.merge("expected" => extra))
    assert_equal "observed_trace_incomplete", missing.fetch("status")
    assert_equal [events.first], missing.fetch("missing_events")
    assert_equal "event_order_mismatch", audit.call(doc.merge("expected" => events.reverse)).fetch("status")
    [nil, false, "", " ", { "phase" => "in_flight", "name" => nil }].each do |bad|
      records = [bad]
      malformed = doc.merge("observed_events" => records, "unobserved_events" => records, "expected" => records)
      assert_equal "incomplete_event", audit.call(malformed).fetch("status")
    end
    pair = doc.merge("schema_version" => 2, "results" => [201], "results_baseline" => [409])
    assert_equal "observer_interference", audit.call(pair).fetch("status")
    assert_equal "incomplete_observation", audit.call(pair.except("results_baseline")).fetch("status")
    assert_equal "unknown", audit.call(doc.merge("observation_status" => "timeout")).fetch("status")
  end

  def test_observation_isolation_rejects_unobserved_side_effects
    document = JSON.parse(File.read(File.join(ROOT, "test/fixtures/evidence/observation_isolated.json")))
    document["unobserved_events"] = ["request_read"]
    assert_equal "unobserved_side_effects",
                 RailsFormal::EvidenceAudit.observation_isolation(document).fetch("status")
  end

  def test_matcher_audit_extracts_expected_and_actual_independently
    report = RailsFormal::EvidenceAudit.matcher_audit(
      File.join(ROOT, "test/fixtures/evidence/spec/matcher_semantics_spec.rb")
    )
    by_matcher = report.fetch("expectations").group_by { |item| item.fetch("matcher") }

    eq = by_matcher.fetch("eq").first
    assert_equal "status", eq.dig("actual", "source")
    assert_equal 200, eq.dig("expected", "value")
    assert_equal "post_state", eq.fetch("phase")
    assert_equal true, eq.fetch("preserved_on_failure")

    change_from_to = by_matcher.fetch("change").find { |item| item.dig("expected", "from") }
    assert_equal "{ approve 10, 1 }", change_from_to.dig("actual", "source")
    assert_equal 0, change_from_to.dig("expected", "from")
    assert_equal 2, change_from_to.dig("expected", "to")
    assert_equal "pre_state_and_post_state", change_from_to.fetch("phase")

    change_by = by_matcher.fetch("change").find { |item| item.dig("expected", "by") }
    assert_equal 0, change_by.dig("expected", "by")
    assert_equal "pre_state_and_post_state", change_by.fetch("phase")

    raise_error = by_matcher.fetch("raise_error").first
    assert_equal "ActiveRecord::RecordInvalid", raise_error.dig("expected", "value")
    assert_equal "in_flight", raise_error.fetch("phase")
    assert_equal true, raise_error.dig("evaluation", "raises")

    independence = RailsFormal::EvidenceAudit.expectation_independence_audit(report)
    assert_equal "preserved", independence.fetch("status")
    assert_equal report.fetch("expectations").length, independence.dig("denominators", "expectations")

    names = report.fetch("findings").map { |finding| finding.fetch("name") }
    %w[let before shared_examples it_behaves_like allow receive RSpec::Matchers.define].each do |name|
      assert_includes names, name
    end
    assert_operator report.dig("denominators", "unsupported_expectations"), :>, 0
  end

  def test_expectation_independence_rejects_overwritten_expected_values
    document = {
      "expectations" => [
        { "matcher" => "eq", "expected_result" => false, "observed_result" => true,
          "test_passed" => false, "observation_mismatch" => true }
      ]
    }
    report = RailsFormal::EvidenceAudit.expectation_independence_audit(document)
    assert_equal "preserved", report.fetch("status")

    document["expectations"].first["expected_result"] = true
    report = RailsFormal::EvidenceAudit.expectation_independence_audit(document)
    assert_equal "invalid", report.fetch("status")
    assert_includes report.fetch("issues").join(" "), "overwrote"
  end

  def test_evidence_audit_rejects_altered_evidence_span_drift_and_extractor_version
    document = RailsFormal::EvidenceExtractor.new(root: ROOT).extract(
      %w[rails_example/spec/leave_approval_spec.rb]
    )
    document["evidence"].first["statement"] = "altered after extraction"
    report = RailsFormal::EvidenceAudit.audit_evidence(document, root: ROOT)
    assert_equal "invalid", report.fetch("status")
    assert_includes report.fetch("issues").join(" "), "altered evidence"

    document = RailsFormal::EvidenceExtractor.new(root: ROOT).extract(
      %w[rails_example/spec/leave_approval_spec.rb]
    )
    document["evidence"].first["source"]["line"] = 100_000
    report = RailsFormal::EvidenceAudit.audit_evidence(document, root: ROOT)
    assert_equal "invalid", report.fetch("status")
    assert_includes report.fetch("issues").join(" "), "outside the file"

    document = RailsFormal::EvidenceExtractor.new(root: ROOT).extract(
      %w[rails_example/spec/leave_approval_spec.rb]
    )
    document["evidence"].first["extractor"]["version"] = "9.9.9"
    report = RailsFormal::EvidenceAudit.audit_evidence(document, root: ROOT)
    assert_equal "invalid", report.fetch("status")
    assert_includes report.fetch("issues").join(" "), "extractor version"
  end

  def test_evidence_audit_rejects_stale_source_files_and_missing_required_classes
    Dir.mktmpdir do |directory|
      FileUtils.mkdir_p(File.join(directory, "docs"))
      path = File.join(directory, "docs/spec.md")
      File.write(path, "REQ:EVD-1 stable evidence\n")
      document = RailsFormal::EvidenceExtractor.new(root: directory).extract(%w[docs/spec.md])
      assert_equal "valid",
                   RailsFormal::EvidenceAudit.audit_evidence(document, root: directory).fetch("status")

      File.write(path, "REQ:EVD-1 changed evidence\n")
      stale = RailsFormal::EvidenceAudit.audit_evidence(document, root: directory)
      assert_equal "invalid", stale.fetch("status")
      assert_includes stale.fetch("issues").join(" "), "stale or altered source"

      required = RailsFormal::EvidenceAudit.audit_evidence(
        document, root: directory, required_source_classes: %w[rspec]
      )
      assert_equal "invalid", required.fetch("status")
      assert_includes required.fetch("issues").join(" "), "required source class rspec"
    end
  end

  def test_evidence_audit_cross_references_all_source_classes_and_reports_denominators
    paths = %w[
      rails_example/spec/leave_approval_spec.rb
      test/fixtures/evidence/test/minitest_example_test.rb
      test/fixtures/evidence/db/structure.sql
      test/fixtures/evidence/sig/example.rbs
      test/fixtures/evidence/app/models/unknown.rb
      test/fixtures/evidence/docs/requirements.md
    ]
    document = RailsFormal::EvidenceExtractor.new(root: ROOT).extract(paths)
    report = RailsFormal::EvidenceAudit.audit_evidence(
      document, root: ROOT,
      required_source_classes: %w[rspec minitest database rbs implementation documentation]
    )
    assert_equal "valid", report.fetch("status"), report.fetch("issues").join("\n")
    source_classes = report.fetch("source_classes")
    %w[rspec minitest database rbs implementation documentation].each do |source_class|
      assert_operator source_classes.fetch(source_class).fetch("sources"), :>, 0
    end

    denominators = report.fetch("denominators")
    assert_operator denominators.fetch("target_code_sources"), :>=, 3
    assert_operator denominators.fetch("target_code_lines"), :>, 0
    assert_operator denominators.fetch("rspec_assertions"), :>, 0
    assert_operator denominators.fetch("minitest_assertions"), :>, 0
    assert_equal denominators.fetch("assertions"),
                 denominators.fetch("rspec_assertions") + denominators.fetch("minitest_assertions")
    assert_operator denominators.fetch("assertions_with_expected"), :>, 0
    assert_operator denominators.fetch("assertions_with_actual"), :>, 0
    assert_operator denominators.fetch("assertions_preserved_on_failure"), :>, 0

    minitest = document.fetch("evidence").select { |item| item.fetch("kind").start_with?("minitest_") }
    assert minitest.any? { |item| item.dig("data", "matcher") == "assert_equal" &&
                                   item.dig("data", "expected", "source") == "200" &&
                                   item.dig("data", "actual", "source") == "response.status" }
    assert minitest.any? { |item| item.dig("data", "matcher") == "assert_raises" &&
                                   item.dig("data", "expected", "source") == "ActiveRecord::RecordInvalid" }
    assert minitest.any? { |item| item.dig("data", "semantic_status") == "unsupported" }
  end

  def test_unsupported_rspec_preserves_source_expectations_without_claiming_lowering
    document = RailsFormal::EvidenceExtractor.new(root: ROOT).extract(
      %w[test/fixtures/evidence/spec/matchers_spec.rb]
    )
    row = document.fetch("coverage").first
    assert_equal "unsupported", row.fetch("status")
    assert_equal "unsupported", row.fetch("disposition")
    assert_operator row.fetch("assertion_count"), :>, 0

    expectations = document.fetch("evidence").select { |item| item.fetch("class") == "test_expectation" }
    assert expectations.any? { |item| item.dig("data", "matcher") == "eq" &&
                                      item.dig("data", "expected", "source") == "200" &&
                                      item.dig("data", "actual", "source") == "status" }
    assert expectations.all? { |item| item.dig("data", "semantic_status") == "unsupported" }
    assert expectations.all? { |item| item.dig("data", "preserved_on_failure") == true }

    report = RailsFormal::EvidenceAudit.audit_evidence(
      document, root: ROOT, required_source_classes: %w[rspec]
    )
    assert_equal "valid", report.fetch("status"), report.fetch("issues").join("\n")
    assert_operator report.dig("denominators", "assertions_with_expected"), :>, 0
    assert_operator report.dig("denominators", "assertions_marked_unsupported"), :>, 0
  end

  def test_observation_isolation_separates_phases_and_rejects_incomplete_events
    document = JSON.parse(File.read(File.join(ROOT, "test/fixtures/evidence/observation_phases.json")))
    report = RailsFormal::EvidenceAudit.observation_isolation(document)
    assert_equal "isolated", report.fetch("status")
    assert_equal 1, report.dig("phases", "in_flight_events").length
    assert_equal 1, report.dig("phases", "expectations").length

    document = JSON.parse(File.read(File.join(ROOT, "test/fixtures/evidence/observation_phases.json")))
    document["observed_events"] << { "phase" => "in_flight" }
    assert_equal "incomplete_event",
                 RailsFormal::EvidenceAudit.observation_isolation(document).fetch("status")

    document = JSON.parse(File.read(File.join(ROOT, "test/fixtures/evidence/observation_phases.json")))
    document["observation_status"] = "failed"
    assert_equal "failed_observation",
                 RailsFormal::EvidenceAudit.observation_isolation(document).fetch("status")

    document = JSON.parse(File.read(File.join(ROOT, "test/fixtures/evidence/observation_phases.json")))
    document["observed_events"] << { "phase" => "expectation", "event" => "eq",
                                     "expected" => 1 }
    assert_equal "expectation_event_mixture",
                 RailsFormal::EvidenceAudit.observation_isolation(document).fetch("status")

    document = JSON.parse(File.read(File.join(ROOT, "test/fixtures/evidence/observation_phases.json")))
    document["observation_available"] = false
    assert_equal "observation_unavailable",
                 RailsFormal::EvidenceAudit.observation_isolation(document).fetch("status")
  end

  def test_missing_measurements_are_not_evidence_of_a_clean_reset
    source = File.join(ROOT, "test/fixtures/evidence/evaluation_isolation.json")
    [
      ->(e) { e["cache"].delete("entries_before") },
      ->(e) { e["memoization"]["entries_after"] = "unknown" },
      ->(e) { e["database"].delete("rows_after") },
      ->(e) { e["database"].delete_if { |key, _| key.start_with?("snapshot_") } },
      ->(e) { e.delete("observed_events") }
    ].each do |remove|
      document = JSON.parse(File.read(source))
      remove.call(document.fetch("evaluations").first)
      assert_equal "missing_isolation_record", RailsFormal::EvidenceAudit.evaluation_isolation(document).fetch("status")
    end
    document = JSON.parse(File.read(source))
    document["evaluations"] = document.fetch("evaluations").take(1)
    assert_equal "missing_isolation_record", RailsFormal::EvidenceAudit.evaluation_isolation(document).fetch("status")
  end

  def test_evaluation_isolation_detects_cache_memoization_and_database_leaks
    source = File.join(ROOT, "test/fixtures/evidence/evaluation_isolation.json")
    document = JSON.parse(File.read(source))
    assert_equal "isolated", RailsFormal::EvidenceAudit.evaluation_isolation(document).fetch("status")

    cache = JSON.parse(File.read(source))
    cache["evaluations"][1]["cache"]["entries_after"] = 1
    assert_equal "cache_leak", RailsFormal::EvidenceAudit.evaluation_isolation(cache).fetch("status")

    memo = JSON.parse(File.read(source))
    memo["evaluations"][0]["memoization"]["cleared"] = false
    assert_equal "memoization_leak", RailsFormal::EvidenceAudit.evaluation_isolation(memo).fetch("status")

    db = JSON.parse(File.read(source))
    db["evaluations"][0]["database"]["rows_after"] = 1
    assert_equal "database_leak", RailsFormal::EvidenceAudit.evaluation_isolation(db).fetch("status")

    events = JSON.parse(File.read(source))
    events["evaluations"][1]["observed_events"] = ["request_read"]
    assert_equal "non_reproducible", RailsFormal::EvidenceAudit.evaluation_isolation(events).fetch("status")

    missing = { "evaluations" => [{}] }
    assert_equal "missing_isolation_record",
                 RailsFormal::EvidenceAudit.evaluation_isolation(missing).fetch("status")
  end

  def test_evaluation_isolation_harness_clears_cache_memoization_and_database_between_runs
    cache = {}
    memo = {}
    database = { "rows" => 0, "snapshot" => "empty" }
    harness = RailsFormal::SemanticPreservation::EvaluationIsolationHarness.new(
      cache_size: -> { cache.size },
      clear_cache: -> { cache.clear },
      memoization_size: -> { memo.size },
      clear_memoization: -> { memo.clear },
      database_snapshot: -> { database.fetch("snapshot") },
      database_rows: -> { database.fetch("rows") },
      reset_database: lambda {
        database["rows"] = 0
        database["snapshot"] = "empty"
      }
    )

    harness.evaluate(id: "eval-1", observed_events: ["request_read"]) do
      cache[:entry] = 1
      memo[:value] = 2
      database["rows"] = 1
      database["snapshot"] = "dirty"
      :first
    end
    events = ["request_read"]
    harness.evaluate(id: "eval-2", observed_events: events) { :first }
    events.clear

    document = harness.to_document(expected_events: ["request_read"])
    report = RailsFormal::EvidenceAudit.evaluation_isolation(document)
    assert_equal "isolated", report.fetch("status")
    assert_equal [0, 0], document.fetch("evaluations").map { |item| item.dig("cache", "entries_after") }
    assert_equal [0, 0], document.fetch("evaluations").map { |item| item.dig("memoization", "entries_after") }
    assert_equal ["empty", "empty"],
                 document.fetch("evaluations").map { |item| item.dig("database", "snapshot_after") }
    assert_equal "dirty", document.fetch("evaluations").first.dig("observed_during", "database")
    assert_equal 2, document.fetch("evaluations").length

    drift = JSON.parse(JSON.generate(document))
    drift.fetch("evaluations").last.fetch("database").merge!("snapshot_before" => "other", "snapshot_after" => "other")
    assert_equal "database_leak", RailsFormal::EvidenceAudit.evaluation_isolation(drift).fetch("status")
    harness.evaluate(id: "eval-3", observed_events: ["request_read"]) { :second }
    changed = harness.to_document(expected_events: ["request_read"])
    refute changed.fetch("reproducible")
    changed["reproducible"] = true
    assert_equal "non_reproducible", RailsFormal::EvidenceAudit.evaluation_isolation(changed).fetch("status")
    assert_equal 2, document.fetch("evaluations").length

    assert_raises(RuntimeError) do
      harness.evaluate do
        cache[:entry] = memo[:value] = database["rows"] = 1
        raise "observer failed"
      end
    end
    assert_empty cache
    assert_empty memo
    assert_equal 0, database["rows"]
    refute harness.to_document.fetch("reproducible")
  end

  def test_anonymization_rejects_unmapped_relations_and_absent_assertions
    source = File.join(ROOT, "test/fixtures/evidence/anonymization.json")
    [
      ->(d) { d["equalities"] << ["missing", "missing"] },
      ->(d) { d["equalities"] << ["employee:1"] },
      ->(d) { d["subsets"] << { "subset" => ["missing"], "superset" => ["missing"] } },
      ->(d) { d["expectations"] = [] },
      ->(d) { d["expectations"] << { "actual" => "employee:1" } },
      ->(d) { d["mapping"]["employee:1"] = "employee:1" }
    ].each do |mutate|
      document = JSON.parse(File.read(source))
      mutate.call(document)
      report = RailsFormal::EvidenceAudit.anonymization_audit(document)
      assert_equal "not_preserved", report.fetch("status")
      assert_equal "not_guaranteed", report.fetch("assertion_independence")
    end
  end

  def test_anonymization_audit_preserves_equality_and_set_relations
    source = File.join(ROOT, "test/fixtures/evidence/anonymization.json")
    document = JSON.parse(File.read(source))
    report = RailsFormal::EvidenceAudit.anonymization_audit(document)
    assert_equal "preserved", report.fetch("status")
    assert_equal "ids_absent_from_expected_and_actual", report.fetch("assertion_independence")
    assert report.fetch("sets").all? { |set| set.fetch("preserved") }

    collision = JSON.parse(File.read(source))
    collision["mapping"]["employee:2"] = collision["mapping"].fetch("employee:1")
    report = RailsFormal::EvidenceAudit.anonymization_audit(collision)
    assert_equal "not_preserved", report.fetch("status")
    assert_includes report.fetch("issues").join(" "), "not injective"

    leaked = JSON.parse(File.read(source))
    leaked["expectations"] << { "expected" => "anon_employee_a", "actual" => "anon_employee_a" }
    report = RailsFormal::EvidenceAudit.anonymization_audit(leaked)
    assert_equal "not_preserved", report.fetch("status")
    assert_equal "not_guaranteed", report.fetch("assertion_independence")
    assert_includes report.fetch("issues").join(" "), "appear in expected/actual"

    protected_collision = JSON.parse(File.read(source))
    protected_collision["mapping"]["request:1"] = "ok"
    report = RailsFormal::EvidenceAudit.anonymization_audit(protected_collision)
    assert_equal "not_preserved", report.fetch("status")
    assert_includes report.fetch("issues").join(" "), "protected literals"
  end
end
