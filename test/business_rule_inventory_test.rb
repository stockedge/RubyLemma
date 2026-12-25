# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/business_rule_inventory"
require_relative "../lib/rails_formal/validation"

class BusinessRuleInventoryTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  FIXTURE = File.join(ROOT, "test", "fixtures", "business_rule_inventory", "neutral_rails_app")
  CATALOG = File.join(ROOT, "rails_formal", "rules", "catalog.json")
  TOOL = File.join(ROOT, "tools", "business_rule_inventory.rb")
  I = RailsFormal::BusinessRuleInventory

  def setup
    @temp_dirs = []
  end

  def teardown
    @temp_dirs.reverse_each { |dir| FileUtils.rm_rf(dir) if File.exist?(dir) }
  end

  def fixture_document
    @@fixture_document ||= I.scan(root: FIXTURE, rules_path: CATALOG, repository: "neutral_rails_app", timeout: 60)
  end

  def deep_copy(value)
    JSON.parse(JSON.generate(value))
  end

  def run_cli(*args)
    Open3.capture3(RbConfig.ruby, TOOL, *args, chdir: ROOT)
  end

  def with_temp_fixture
    dir = Dir.mktmpdir("rf03-business-rules")
    @temp_dirs << dir
    FileUtils.cp_r(File.join(FIXTURE, "."), dir)
    yield dir
  end

  def source_sha256(path)
    source = File.read(path, encoding: "utf-8").gsub("\r\n", "\n")
    Digest::SHA256.hexdigest(source)
  end

  def test_cli_help_forbidden_options_and_invalid_inputs
    stdout, stderr, status = run_cli("--help")
    assert_equal 0, status.exitstatus
    assert_includes stdout, "Usage:"
    assert_includes stdout, "never promotes descriptions/test expectations to normative specifications"
    assert_empty stderr

    _out, err, status = run_cli("scan", "--root", FIXTURE, "--llm")
    assert_equal 3, status.exitstatus
    assert_includes err, "forbidden"

    _out, err, status = run_cli("scan", "--root", FIXTURE, "--not-a-real-option")
    assert_equal 2, status.exitstatus
    assert_includes err, "invalid option"

    _out, err, status = run_cli("validate", "--input", File.join(ROOT, "does-not-exist.json"))
    assert_equal 1, status.exitstatus
    assert_includes err, "business_rule_inventory"
  end

  def test_fixture_inventory_extracts_three_scattered_rules_with_spans_dependencies_and_reused_contracts
    document = fixture_document
    assert_same document, RailsFormal::Validation.business_rule_inventory!(document)

    assert_equal 1, document.fetch("schema_version")
    assert_equal "rails_formal_business_rule_inventory", document.fetch("kind")
    assert_equal "static_read_only", document.fetch("mode")
    assert_equal "complete_with_unconfirmed", document.fetch("status")
    assert_equal false, document.dig("tool", "llm_used")
    assert_equal false, document.dig("tool", "target_ruby_executed")
    assert_equal "neutral_rails_app", document.dig("repository", "name")

    rules = document.fetch("rules")
    assert_equal %w[approval authorization calculation], rules.map { |rule| rule.fetch("kind") }.sort
    assert_empty document.dig("catalog", "missing_required_kinds")
    rules.each do |rule|
      assert_equal "not_established", rule.fetch("normative_status")
      assert_operator rule.fetch("site_count"), :>=, 5, rule.fetch("id")
      assert_equal true, rule.fetch("scattered"), rule.fetch("id")
      refute_empty rule.fetch("source_spans")
      refute_empty rule.fetch("dependencies")
      refute_empty rule.fetch("files")
      assert_equal true, rule.dig("domain_projection", "reused_module").include?("DomainSemanticLayer")
      assert_equal "valid", rule.dig("domain_projection", "vocabulary_status", "status")
    end

    categories = document.dig("scan", "categories")
    I::CATEGORIES.each { |category| assert categories.key?(category), "missing category #{category}" }
    assert_equal({ "route" => 7, "controller" => 23, "model" => 11, "policy" => 18, "service" => 8,
                   "callback" => 4, "sql" => 8, "test" => 8 },
                 document.dig("scan", "denominators", "sites", "by_category"))
    assert_equal 0, document.dig("scan", "denominators", "files", "unparsed")
    assert_equal true, document.dig("scan", "denominators", "files", "balanced")
    assert_equal true, document.dig("scan", "denominators", "sites", "balanced")

    sites = document.fetch("sites")
    refute_empty sites
    sites.each do |site|
      source = site.fetch("source")
      refute_nil site.fetch("source")
      assert_equal false, I.absolute_or_parent_path?(source.fetch("path")), source.fetch("path")
      assert_operator source.fetch("line"), :>=, 1
      assert_operator source.fetch("column"), :>=, 0
      assert_operator source.fetch("end_line"), :>=, source.fetch("line")
      refute_empty source.fetch("sha256")
      refute_empty source.fetch("snippet")
      full_path = File.join(FIXTURE, source.fetch("path"))
      assert File.file?(full_path), "missing source path #{source.fetch('path')}"
      assert_equal source_sha256(full_path), source.fetch("sha256"), source.fetch("path")
      assert I::SITE_STATUSES.include?(site.fetch("status"))
      assert_includes I::CATEGORIES, site.fetch("category")
    end

    auth_site = sites.find do |site|
      site["rule_id"] == "RF-RULE-AUTH-001" && site["construct"] == "method_call" &&
        site["symbol"] == "authorize_leave?" && site["category"] == "controller"
    end
    refute_nil auth_site
    assert_includes auth_site["source"]["path"], "app/controllers/leave_requests_controller.rb"
    assert auth_site.fetch("dependencies").any? { |dep| dep["status"] == "resolved_static" && dep["target"].include?("authorize_leave?") }

    approval = rules.find { |rule| rule["id"] == "RF-RULE-APPROVAL-001" }
    assert approval.dig("state", "writes").any? { |row| row["field"] == "approved_by_id" }, approval.fetch("state").inspect
    assert approval.fetch("effects").any? { |effect| %w[db_write state_write audit_write transaction].include?(effect["kind"]) }, approval.fetch("effects").inspect
    assert approval.dig("state", "reads").any? { |row| %w[request_key approved_by_id requested_days].include?(row["field"]) }, approval.fetch("state").inspect

    governance = document.fetch("governance")
    assert_equal "not_established", governance.dig("normative_specification", "status")
    assert_equal false, governance.dig("normative_specification", "llm_used")
    assert_equal false, governance.dig("normative_specification", "llm_summary_is_normative")
    assert_equal "needs_review", governance.dig("spec_registry", "status")
    assert_equal rules.length, governance.dig("spec_registry", "problems").length
    assert governance.dig("spec_registry", "problems").all? { |problem| problem.include?("descriptive entry has no normative requirement") }
    assert_equal "RailsFormal::DomainSynthesis::DomainSemanticLayer", governance.dig("domain_synthesis", "reused_module")
    excluded = rules.flat_map { |rule| rule.dig("domain_projection", "excluded") }
    assert excluded.any? { |row| row["status"] == "excluded_identifier_constant" || row["status"] == "excluded_post_decision" }, excluded.inspect

    assert_equal "RailsFormal::EvidenceExtractor", document.dig("evidence_extraction", "reused_module")
    assert_operator document.dig("evidence_extraction", "evidence_count"), :>, 0
    assert_equal 3, document.dig("evidence_extraction", "assertion_count")
    assert_equal "not_applicable", document.dig("effect_target_extraction", "status")

    assert_equal false, JSON.generate(document).include?(File.expand_path(FIXTURE))
  end

  def test_fixture_reports_duplicates_contradictions_unconfirmed_misidentifications_and_dynamic_calls
    document = fixture_document
    analysis = document.fetch("analysis")

    duplicate = analysis.fetch("duplicates").find do |row|
      row["rule_id"] == "RF-RULE-CALC-001" && row["normalized_expression"] == "amount <= 250"
    end
    refute_nil duplicate
    assert_equal "candidate_requires_review", duplicate.fetch("status")
    assert_equal 3, duplicate.fetch("sites").length
    assert_equal "no_observed_difference", duplicate.dig("semantic_check", "status")
    assert_equal "finite_enumeration", duplicate.dig("semantic_check", "method")
    refute duplicate.dig("semantic_check", "complete").nil?

    arithmetic_duplicate = analysis.fetch("duplicates").find do |row|
      row["normalized_expression"] == "used + requested_days <= total"
    end
    refute_nil arithmetic_duplicate
    assert_equal "incomparable", arithmetic_duplicate.dig("semantic_check", "status")
    assert analysis.fetch("unconfirmed").any? { |row| row["kind"] == "duplicate_semantic_check_incomplete" }

    contradiction = analysis.fetch("contradictions").find do |row|
      row["rule_id"] == "RF-RULE-CALC-001" &&
        row["expressions"].map { |entry| entry["expression"] }.sort == ["amount <= 200", "amount <= 250"]
    end
    refute_nil contradiction
    assert_equal "candidate_requires_review", contradiction.fetch("status")
    assert_equal "differences_found", contradiction.dig("semantic_check", "status")
    assert_equal({ "amount" => 201 }, contradiction.fetch("witnesses").first.fetch("environment"))
    assert contradiction.dig("semantic_check", "limitations").any? { |item| item.include?("finite domains") }

    dynamic = analysis.fetch("dynamic_calls")
    public_send_call = dynamic.find { |entry| entry["call"] == "public_send" }
    refute_nil public_send_call
    assert_equal "dynamic_unresolved", public_send_call.fetch("status")
    assert_includes public_send_call.dig("source", "path"), "app/controllers/leave_requests_controller.rb"
    assert_equal 35, public_send_call.dig("source", "line")
    assert_equal true, public_send_call.fetch("misidentification_risk")

    misidentifications = analysis.fetch("misidentifications")
    comment = misidentifications.find { |entry| entry["kind"] == "keyword_in_comment" && entry["rule_id"] == "RF-RULE-AUTH-001" }
    refute_nil comment
    assert_equal "excluded_non_executable", comment.fetch("status")
    assert_includes comment.dig("source", "path"), "app/models/leave_request.rb"
    string_hit = misidentifications.find { |entry| entry["kind"] == "keyword_in_string_literal" && entry["rule_id"] == "RF-RULE-APPROVAL-001" }
    refute_nil string_hit
    assert_equal true, string_hit.fetch("misidentification_risk")

    low_confidence = document.fetch("sites").find do |site|
      site["rule_id"] == "RF-RULE-AUTH-001" && site["symbol"] == "legacy_authorized?" && site["construct"] == "method_call"
    end
    refute_nil low_confidence
    assert_equal "unconfirmed", low_confidence.fetch("status")
    assert_equal "low", low_confidence.dig("identification", "confidence")
    assert_equal true, low_confidence.dig("identification", "misidentification_risk")
    assert low_confidence.dig("identification", "warnings").any? { |warning| warning.include?("trivial literal") }

    auth_rule = document.fetch("rules").find { |rule| rule["id"] == "RF-RULE-AUTH-001" }
    assert_equal 1, auth_rule.fetch("unresolved_dynamic_calls").length
    kinds = auth_rule.fetch("unconfirmed").map { |row| row["kind"] }
    assert_includes kinds, "normative_specification_not_established"
    assert_includes kinds, "dynamic_call_unresolved"
    assert_includes kinds, "low_confidence_or_misidentification_risk"
    assert_equal true, analysis.fetch("unconfirmed").any? { |row| row["kind"] == "dynamic_call_unresolved" }
  end

  def test_fixture_links_test_observations_without_promoting_them_to_normative_specs
    document = fixture_document
    test_sites = document.fetch("sites").select { |site| site["category"] == "test" }
    refute_empty test_sites
    test_sites.each do |site|
      assert_equal "observation", site.fetch("test_role")
      assert_equal "observation_not_normative", site.fetch("semantic_status")
      refute_empty site.fetch("evidence_ids"), site.inspect
      assert site.dig("identification", "warnings").any? { |warning| warning.include?("not a normative specification") || warning.include?("not a semantic mapping") }
    end
    expectations = test_sites.select { |site| site["construct"] == "test_expectation" }
    assert_equal 4, expectations.length
    assert expectations.any? { |site| site["rule_id"] == "RF-RULE-AUTH-001" }
    assert expectations.any? { |site| site["rule_id"] == "RF-RULE-CALC-001" }
    assert expectations.any? { |site| site["rule_id"] == "RF-RULE-APPROVAL-001" }

    linked = document.dig("evidence_extraction", "linked_evidence_ids_by_rule")
    document.fetch("rules").each do |rule|
      refute_empty linked.fetch(rule.fetch("id")), rule.fetch("id")
    end
    assert_equal "needs_review", document.dig("governance", "spec_registry", "status")
    assert_equal 0, document.dig("governance", "spec_registry", "normative_version").length
  end

  def test_scan_is_deterministic_and_cli_output_roundtrips_through_validation
    first = fixture_document
    second = I.scan(root: FIXTURE, rules_path: CATALOG, repository: "neutral_rails_app", timeout: 60)
    assert_equal first.fetch("input_manifest_sha256"), second.fetch("input_manifest_sha256")
    strip_timing = lambda do |document|
      copy = deep_copy(document)
      copy.fetch("tool").delete("duration_seconds")
      copy
    end
    assert_equal strip_timing.call(first), strip_timing.call(second)

    Dir.mktmpdir("rf03-cli") do |dir|
      output = File.join(dir, "inventory.json")
      stdout, stderr, status = run_cli(
        "scan", "--root", FIXTURE, "--rules", CATALOG, "--repository", "neutral_rails_app",
        "--output", output, "--timeout", "60"
      )
      assert_equal 0, status.exitstatus, stderr
      assert_empty stderr
      summary = JSON.parse(stdout)
      assert_equal "complete_with_unconfirmed", summary.fetch("status")
      assert_equal "inventory.json", summary.fetch("output")
      assert_match(/\A[0-9a-f]{64}\z/, summary.fetch("output_sha256"))
      assert_equal Digest::SHA256.file(output).hexdigest, summary.fetch("output_sha256")
      written = JSON.parse(File.read(output))
      assert_equal "neutral_rails_app", written.dig("repository", "name")
      refute_includes File.read(output), File.expand_path(FIXTURE)

      stdout, stderr, status = run_cli("validate", "--input", output)
      assert_equal 0, status.exitstatus, stderr
      validated = JSON.parse(stdout)
      assert_equal "valid", validated.fetch("status")
      assert_equal "complete_with_unconfirmed", validated.fetch("inventory_status")

      text_out, _err, text_status = run_cli(
        "scan", "--root", FIXTURE, "--rules", CATALOG, "--repository", "neutral_rails_app", "--format", "text"
      )
      assert_equal 0, text_status.exitstatus
      assert_includes text_out, "rule RF-RULE-AUTH-001 (authorization):"
      assert_includes text_out, "rule RF-RULE-CALC-001 (calculation):"
      assert_includes text_out, "rule RF-RULE-APPROVAL-001 (approval):"
    end
  end

  def test_rails_example_scan_reuses_effect_target_and_reports_three_scattered_rules
    rails_root = File.join(ROOT, "rails_example")
    document = I.scan(root: rails_root, rules_path: CATALOG, repository: "rails_example", timeout: 60)
    assert_same document, RailsFormal::Validation.business_rule_inventory!(document)
    assert_equal %w[approval authorization calculation], document.fetch("rules").map { |rule| rule.fetch("kind") }.sort
    document.fetch("rules").each do |rule|
      assert_equal true, rule.fetch("scattered"), rule.fetch("id")
      assert_operator rule.fetch("site_count"), :>, 0
      assert_equal "not_established", rule.fetch("normative_status")
      refute_empty rule.fetch("source_spans")
    end
    categories = document.dig("scan", "denominators", "sites", "by_category")
    %w[route controller model policy sql test].each { |category| assert_operator categories.fetch(category), :>, 0, category }

    effect = document.fetch("effect_target_extraction")
    assert_equal "extracted", effect.fetch("status")
    assert_includes effect.fetch("reused_module"), "EffectTargetExtractor"
    assert_equal "RailsLeaveRequestsController", effect.fetch("class")
    assert_includes effect.dig("operations", "create", "guards").map { |guard| guard["name"] }, "authorized"
    assert_includes effect.dig("operations", "approve", "guards").map { |guard| guard["name"] }, "already_approved"
    assert_equal true, effect.fetch("callbacks").is_a?(Array)

    assert_equal "needs_review", document.dig("governance", "spec_registry", "status")
    assert_operator document.dig("evidence_extraction", "evidence_count"), :>, 100
    assert_operator document.dig("evidence_extraction", "assertion_count"), :>, 0
    assert_equal false, JSON.generate(document).include?(File.expand_path(rails_root))
  end

  def test_unparsed_file_is_reported_as_incomplete_and_never_silently_passes
    Dir.mktmpdir("rf03-unparsed") do |dir|
      FileUtils.mkdir_p(File.join(dir, "app/models"))
      File.write(File.join(dir, "app/models/broken.rb"), "class Broken\n  def oops(\nend\n")
      document = I.scan(root: dir, rules_path: CATALOG, repository: "broken_fixture", timeout: 60)
      RailsFormal::Validation.business_rule_inventory!(document)
      assert_equal "incomplete", document.fetch("status")
      assert_equal 1, document.dig("scan", "denominators", "files", "unparsed")
      assert_equal true, document.dig("scan", "denominators", "files", "balanced")
      broken = document.dig("scan", "categories", "model", "files").find { |file| file["path"] == "app/models/broken.rb" }
      assert_equal "unparsed", broken.fetch("status")
      assert_includes broken.fetch("reason"), "prism_parse_error"
      entry = document.fetch("analysis").fetch("unconfirmed").find { |row| row["kind"] == "file_not_analyzed" }
      refute_nil entry
      assert_equal "app/models/broken.rb", entry.dig("source", "path")
    end
  end

  def test_missing_test_sources_remain_explicitly_unconfirmed
    with_temp_fixture do |dir|
      FileUtils.rm_rf(File.join(dir, "test"))
      document = I.scan(root: dir, rules_path: CATALOG, repository: "no_tests_fixture", timeout: 60)
      RailsFormal::Validation.business_rule_inventory!(document)
      assert_equal 0, document.dig("scan", "denominators", "sites", "by_category", "test")
      document.fetch("rules").each do |rule|
        assert_includes rule.fetch("unconfirmed").map { |row| row["kind"] }, "no_linked_test_evidence", rule.fetch("id")
      end
      assert document.fetch("status") != "complete"
    end
  end

  def test_static_scan_does_not_execute_target_ruby
    with_temp_fixture do |dir|
      marker = File.join(dir, "executed.marker")
      File.write(File.join(dir, "app/models/execution_trap.rb"), <<~RUBY)
        File.write(#{marker.inspect}, "executed")
        raise "target Ruby must not be loaded"
      RUBY
      document = I.scan(root: dir, rules_path: CATALOG, repository: "trap_fixture", timeout: 60)
      RailsFormal::Validation.business_rule_inventory!(document)
      refute File.exist?(marker), "target Ruby source was executed"
      assert_equal false, document.dig("tool", "target_ruby_executed")
    end
  end

  def test_validation_and_cli_reject_tampered_inventory_and_invalid_catalog
    document = deep_copy(fixture_document)

    unknown_rule = deep_copy(document)
    unknown_rule.fetch("sites").first["rule_id"] = "RF-RULE-MISSING-999"
    assert_raises(ArgumentError) { RailsFormal::Validation.business_rule_inventory!(unknown_rule) }

    unbalanced = deep_copy(document)
    unbalanced.dig("scan", "denominators", "files")["total"] += 1
    assert_raises(ArgumentError) { RailsFormal::Validation.business_rule_inventory!(unbalanced) }

    escaped_path = deep_copy(document)
    escaped_path.fetch("sites").first.fetch("source")["path"] = "../outside.rb"
    assert_raises(ArgumentError) { RailsFormal::Validation.business_rule_inventory!(escaped_path) }

    llm_claimed = deep_copy(document)
    llm_claimed.dig("governance", "normative_specification")["llm_used"] = true
    assert_raises(ArgumentError) { RailsFormal::Validation.business_rule_inventory!(llm_claimed) }

    catalog = JSON.parse(File.read(CATALOG, encoding: "utf-8"))
    RailsFormal::Validation.business_rule_catalog!(catalog)
    duplicate = deep_copy(catalog)
    duplicate.fetch("rules") << duplicate.fetch("rules").first
    assert_raises(I::InvalidCatalog) { I.validate_catalog!(duplicate) }
    assert_raises(ArgumentError) { RailsFormal::Validation.business_rule_catalog!(duplicate) }

    Dir.mktmpdir("rf03-validate") do |dir|
      valid_path = File.join(dir, "valid.json")
      File.write(valid_path, JSON.generate(document))
      _out, _err, status = run_cli("validate", "--input", valid_path)
      assert_equal 0, status.exitstatus

      invalid_path = File.join(dir, "invalid.json")
      File.write(invalid_path, JSON.generate(unbalanced))
      stdout, stderr, status = run_cli("validate", "--input", invalid_path)
      assert_equal 1, status.exitstatus
      assert_includes stderr, "business_rule_inventory"
      assert_equal "invalid", JSON.parse(stdout).fetch("status")
    end
  end
end
