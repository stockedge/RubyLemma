# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require_relative "../lib/rails_formal/spec_views"

class Rf39W2Test < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  V = RailsFormal::SpecViews
  FIXTURE_DIR = "test/fixtures/spec_views/rf39_w2"

  def fixture(name)
    JSON.parse(File.read(File.join(ROOT, FIXTURE_DIR, name), encoding: "utf-8"))
  end

  def spec_map(authorization_ir: nil, route_inventory: nil, reference_ir: nil, model: nil,
               refinement: nil, plan: nil, quint: nil, registry: nil)
    V::SpecificationMap.new(
      model: model || fixture("model.json"),
      refinement: refinement || fixture("refinement.json"),
      plan: plan || fixture("plan.json"),
      root: ROOT,
      authorization_ir: authorization_ir,
      route_inventory: route_inventory,
      reference_ir: reference_ir,
      quint: quint,
      registry: registry
    )
  end

  # Independent neutral policy oracle for 2 tenants x admin/member x
  # owner/non-owner x active/suspended/legacy. Written directly from the
  # policy intent, not from RailsFormal::SpecViews.
  def independent_outcomes(tenant, role, owner, status)
    return { "view" => "unknown", "edit" => "unknown", "approve" => "unknown" } if status == "legacy"

    same_tenant = tenant == "tenant-a"
    active = status == "active"
    view = same_tenant && active ? "allowed" : "denied"
    edit = same_tenant && active && (role == "admin" || owner) ? "allowed" : "denied"
    approve = same_tenant && active && role == "admin" && !owner ? "conditional" : "denied"
    { "view" => view, "edit" => edit, "approve" => approve }
  end

  def test_permission_matrix_separates_allowed_denied_conditional_unknown_on_neutral_2tenant_matrix
    ir = fixture("authorization_ir.json")
    expected = fixture("expected_outcomes.json")
    actors = ir.fetch("domain").fetch("actors")

    assert_equal %w[tenant-a tenant-b], actors.map { |a| a["tenant_id"] }.uniq.sort
    assert_equal %w[admin member], actors.map { |a| a["role_kind"] }.uniq.sort
    assert_equal 2, actors.map { |a| a["employee_id"] == 100 }.uniq.length
    assert_equal %w[active legacy suspended], actors.map { |a| a["status"] }.uniq.sort
    assert_equal 24, actors.length

    expected.fetch("rows").each do |row|
      tenant, role, ownership, status = row.fetch("actor").split("/")
      recomputed = independent_outcomes(tenant, role, ownership == "owner", status)
      assert_equal recomputed, row.fetch("outcomes"),
                   "fixture expectation must agree with the independent oracle for #{row['actor']}"
    end

    ir_with_evaluator = ir.merge(
      "evaluator" => lambda do |actor, action, _owner|
        independent_outcomes(actor["tenant_id"], actor["role_kind"],
                             actor["employee_id"] == 100, actor["status"]).fetch(action)
      end
    )
    view = spec_map(authorization_ir: ir_with_evaluator)
    data = view.to_h
    matrix = data.fetch("permission_matrix")

    assert_equal "consistent_on_sampled_domain", matrix.fetch("consistency_status")
    assert_empty matrix.fetch("mismatches")
    assert_equal "finite_sampled_domain_only", matrix.fetch("domain_scope")
    assert_equal false, matrix.fetch("general_guarantee")
    assert_equal 24, matrix.fetch("rows").length

    actual = matrix.fetch("rows").to_h { |row| [row.fetch("actor"), row.fetch("outcomes")] }
    expected_rows = expected.fetch("rows").to_h { |row| [row.fetch("actor"), row.fetch("outcomes")] }
    assert_equal expected_rows, actual

    counts = Hash.new(0)
    expected_rows.each_value { |outcomes| outcomes.each_value { |outcome| counts[outcome] += 1 } }
    assert_equal counts, matrix.fetch("outcome_counts")
    V::SpecificationMap::AUTH_OUTCOMES.each do |outcome|
      assert_operator matrix.fetch("outcome_counts").fetch(outcome), :>, 0, "expected #{outcome} cells"
    end
    assert_equal V::SpecificationMap::AUTH_OUTCOMES.sort,
                 matrix.fetch("outcome_counts").select { |_, count| count.positive? }.keys.sort

    row = matrix.fetch("rows").find { |candidate| candidate["actor"] == "tenant-a/admin/non-owner/active" }
    refute_nil row
    assert_equal "conditional", row.dig("outcomes", "approve")
    assert_equal "allowed", row.dig("outcomes", "view")
    assert_equal "allowed", row.dig("outcomes", "edit")
    assert_includes row.dig("conditions", "approve"), "actor.tenant_id == owner.tenant_id"
    assert_includes row.dig("conditions", "approve"), "actor.status == active"

    markdown = view.to_markdown
    assert_includes markdown, "allowed"
    assert_includes markdown, "denied"
    assert_includes markdown, "conditional"
    assert_includes markdown, "unknown"

    mismatched = ir.merge(
      "evaluator" => lambda do |actor, action, _owner|
        outcomes = independent_outcomes(actor["tenant_id"], actor["role_kind"],
                                        actor["employee_id"] == 100, actor["status"])
        outcomes = outcomes.merge("approve" => "denied") if actor["label"] == "tenant-a/admin/non-owner/active"
        outcomes.fetch(action)
      end
    )
    mismatch_data = spec_map(authorization_ir: mismatched).to_h
    assert_equal "mismatch_detected", mismatch_data.dig("permission_matrix", "consistency_status")
    assert(mismatch_data.dig("permission_matrix", "mismatches").any? do |entry|
      entry["actor"] == "tenant-a/admin/non-owner/active" && entry["action"] == "approve"
    end)
    assert(mismatch_data.dig("validation", "findings").any? { |finding| finding["kind"] == "permission_mismatch" })
  end

  def test_unmodeled_route_is_negative_and_never_claimed_as_covered
    view = spec_map(route_inventory: fixture("routes.json"))
    data = view.to_h
    coverage = data.fetch("route_coverage")

    assert_equal "unmodeled_routes_present", coverage.fetch("status")
    assert_equal ["POST /widgets", "GET /widgets/:id", "DELETE /widgets/:id/archive"],
                 coverage.fetch("observed_routes").map { |route| route.fetch("endpoint") }
    assert_equal [true, true, false], coverage.fetch("observed_routes").map { |route| route.fetch("modeled") }
    assert_equal ["DELETE /widgets/:id/archive"],
                 coverage.fetch("unmodeled_routes").map { |route| route.fetch("endpoint") }
    assert_equal false, coverage.fetch("general_guarantee")

    route_findings = data.dig("validation", "findings").select { |finding| finding["kind"] == "unmodeled_route" }
    assert_equal 1, route_findings.length
    assert_equal "DELETE /widgets/:id/archive", route_findings.first.fetch("endpoint")
    assert_includes data.dig("verification", "unverified_requirements"), route_findings.first.fetch("id")
    assert_equal "needs_review", data.dig("validation", "status")

    markdown = view.to_markdown
    assert_includes markdown, "unmodeled_route"
    assert_includes markdown, "DELETE /widgets/:id/archive"

    covered_routes = fixture("routes.json")
    covered_routes["routes"] = covered_routes.fetch("routes").reject { |route| route["path"].include?("archive") }
    covered = spec_map(route_inventory: covered_routes).to_h
    assert_equal "covered_by_declared_operations_on_supplied_inventory", covered.dig("route_coverage", "status")
    assert_empty covered.dig("validation", "findings").select { |finding| finding["kind"] == "unmodeled_route" }
  end

  def test_wrong_source_link_digest_and_missing_link_are_negative
    model = fixture("model.json")
    model["source_sha256"] = "0" * 64
    plan = fixture("plan.json")
    plan.fetch("properties").first["method_evidence"] = {
      "model_check" => {
        "path" => "#{FIXTURE_DIR}/model.json",
        "command" => "ruby neutral_model_check.rb",
        "result" => "passed",
        "sha256" => "f" * 64
      }
    }
    data = spec_map(model: model, plan: plan).to_h
    rule = data.fetch("rule_links").find { |row| row["id"] == "widget_visible" }
    refute_nil rule
    assert_equal false, rule.fetch("verified")

    model_source_link = rule.fetch("source_links").find { |link| link["role"] == "model_source" }
    refute_nil model_source_link
    assert_equal true, model_source_link.fetch("exists")
    assert_equal false, model_source_link.fetch("digest_matches_declared")
    assert_equal "digest_mismatch", model_source_link.fetch("integrity_status")

    method_link = rule.fetch("source_links").find { |link| link["role"] == "method_evidence" }
    refute_nil method_link
    assert_equal "digest_mismatch", method_link.fetch("integrity_status")
    assert_equal "passed", method_link.fetch("declared_result")
    assert_equal false, rule.fetch("verified")

    mismatch_findings = data.dig("validation", "findings").select do |finding|
      finding["kind"] == "invalid_source_link" && finding.dig("link", "reason") == "digest_mismatch"
    end
    assert_operator mismatch_findings.length, :>=, 2
    assert_equal "needs_review", data.dig("validation", "status")
    assert_includes data.dig("verification", "unverified_requirements"), mismatch_findings.first.fetch("id")

    missing_plan = fixture("plan.json")
    missing_plan.fetch("properties").first["method_evidence"] = {
      "model_check" => {
        "path" => "#{FIXTURE_DIR}/does_not_exist.rb",
        "command" => "ruby missing.rb",
        "result" => "passed"
      }
    }
    missing = spec_map(plan: missing_plan).to_h
    missing_link = missing.dig("rule_links", 0, "source_links").find { |link| link["role"] == "method_evidence" }
    refute_nil missing_link
    assert_equal false, missing_link.fetch("exists")
    assert_equal "missing_file", missing_link.fetch("integrity_status")
    missing_finding = missing.dig("validation", "findings").find do |finding|
      finding["kind"] == "invalid_source_link" && finding.dig("link", "reason") == "missing_file"
    end
    refute_nil missing_finding
    assert_equal false, missing.dig("rule_links", 0, "verified")
    assert_includes spec_map(plan: missing_plan).to_markdown, "invalid_source_link"
  end

  def test_unapproved_normative_requirement_is_negative_and_not_claimed_approved
    doc = fixture("registry_unapproved.json")
    registry = V::SpecificationRegistry.new(
      descriptive: doc.fetch("descriptive"),
      normative: doc.fetch("normative"),
      domains: doc.fetch("domains"),
      smt: false
    )
    report = registry.report
    refute_equal "approved", report.fetch("status")
    assert_includes report.fetch("approval_required"), "within_balance"
    check = report.fetch("approval_checks").find { |item| item["id"] == "within_balance" }
    refute_nil check
    assert_equal false, check.fetch("valid")

    view = spec_map(registry: registry)
    data = view.to_h
    governance = data.fetch("governance")
    refute_equal "approved", governance.fetch("status")
    assert_equal false, governance.fetch("approved")
    assert_includes governance.fetch("unapproved_normative"), "within_balance"
    assert_includes governance.fetch("approval_required"), "within_balance"
    assert_equal report.fetch("status"), governance.fetch("status")
    assert_equal report.fetch("status"), data.dig("assurance", "registry_status")

    finding = data.dig("validation", "findings").find do |item|
      item["kind"] == "unapproved_normative" && item["requirement_id"] == "within_balance"
    end
    refute_nil finding
    assert_includes data.dig("verification", "unverified_requirements"), finding.fetch("id")
    assert_equal "needs_review", data.dig("validation", "status")
    assert_includes view.to_markdown, "normative:unapproved:within_balance"
    assert_equal false, data.dig("rule_links").find { |rule| rule["id"] == "widget_visible" }.fetch("verified")
  end

  def test_missing_transition_is_negative_against_quint_projection_and_reference_ir
    model = fixture("missing_transition_model.json")
    quint_path = "#{FIXTURE_DIR}/missing_transition.qnt"
    quint = V::QuintModel.parse(File.read(File.join(ROOT, quint_path), encoding: "utf-8"), path: quint_path)
    assert_equal "parsed", quint.fetch("parse_status"), quint.fetch("errors").inspect
    reference_ir = {
      "concrete_states" => [{ "stage" => 0 }, { "stage" => 1 }],
      "abstract_edges" => [
        { "from" => "pending", "to" => "pending", "operation" => "advance" },
        { "from" => "pending", "to" => "done", "operation" => "advance" }
      ]
    }
    view = spec_map(model: model, quint: quint, reference_ir: reference_ir)
    data = view.to_h

    curated = data.fetch("curated_transitions").first
    assert_equal "unverified_name_only_mismatch", curated.fetch("verification_status")
    assert_equal 0, curated.fetch("matched_projected_count")
    assert_equal "pending", curated.fetch("from")
    assert_equal "done", curated.fetch("to")

    gaps = data.dig("validation", "missing_transitions")
    assert(gaps.fetch("missing_in_projection").any? do |edge|
      edge["from"] == "pending" && edge["to"] == "done" && edge["operation"] == "advance"
    end)
    assert(gaps.fetch("reference_missing_edges").any? do |edge|
      edge["from"] == "pending" && edge["to"] == "done" && edge["operation"] == "advance"
    end)

    missing_findings = data.dig("validation", "findings").select { |finding| finding["kind"] == "missing_transition" }
    refute_empty missing_findings
    assert(missing_findings.any? { |finding| finding["direction"] == "curated_expected_but_absent_from_quint_projection" })
    assert(missing_findings.any? { |finding| finding["direction"] == "reference_ir_edge_absent_from_actual" })
    assert_equal "needs_review", data.dig("validation", "status")
    assert_includes data.dig("verification", "unverified_requirements"), "transition:advance:pending->done"
    assert_includes view.to_markdown, "missing_transition"

    diff = view.diff_with_reference_ir(reference_ir)
    assert_equal false, diff.fetch("matched")
    assert_includes diff.fetch("missing_abstract_edges"), ["pending", "done", "advance"]

    model_without_transition = model.merge("transitions" => [])
    reverse = spec_map(model: model_without_transition, quint: quint).to_h
    reverse_gaps = reverse.dig("validation", "missing_transitions")
    assert(reverse_gaps.fetch("missing_in_curated_model").any? do |edge|
      edge["from"] == "pending" && edge["to"] == "pending" && edge["operation"] == "advance"
    end)
    assert(reverse.dig("validation", "findings").any? do |finding|
      finding["kind"] == "missing_transition" &&
        finding["direction"] == "projected_quint_edge_absent_from_curated_model"
    end)
  end
end
