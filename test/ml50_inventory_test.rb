# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/ml50_ci"

class ML50InventoryTest < Minitest::Test
  Inventory = RailsFormal::ML50Inventory
  CI = RailsFormal::ML50CI

  def policy
    plan = JSON.parse(Inventory.read("ml50/ci_plan.json"))
    plan.fetch("sbom_policy").merge(plan.fetch("license_policy"))
  end

  def test_spdx_reproduces_both_gem_locks_and_quint
    document = Inventory.spdx
    assert_equal JSON.parse(Inventory.read("ml50/locked.spdx.json")), document
    assert_equal "SPDX-2.3", document.fetch("spdxVersion")
    packages = document.fetch("packages")
    assert_equal 192, packages.size
    assert_equal packages.map { |item| item["SPDXID"] }.uniq, document.fetch("documentDescribes")
    assert_equal({ "gem" => 107, "npm" => 79, "toolchain" => 6 }, Inventory.components.map { |item| item["scope"] }.tally)
    assert_equal 9, Inventory.gem_components.count { |item| item["platform"] != "ruby" }
    assert_equal 2, Inventory.gem_components.count { |item| item["name"] == "bundler" }
  end

  def test_locked_license_report_rejects_omitted_or_substituted_packages
    document = Inventory.spdx
    strict = policy.merge("allow" => ["MIT"], "deny" => ["BSD-2-Clause"])
    report = CI.scan_sbom(sbom: document, policy: strict)
    assert_equal 192, report["component_count"]
    assert_equal "failed", report["status"]
    assert_includes report["blockers"].map { |row| row["kind"] }, "license_denied"
    assert_includes report["blockers"].map { |row| row["kind"] }, "license_unapproved"
    document["packages"].pop
    assert_equal "sbom_drift", CI.scan_sbom(sbom: document, policy: policy)["blockers"].first["kind"]
  end

  def test_gem_registry_metadata_requires_exact_identity_and_lock_checksum
    records = JSON.parse(File.binread(Inventory::METADATA))
    url = Inventory.gems.find { |g| g["locked_sha256"] }.fetch("registry")
    %w[sha platform version name].each do |field|
      changed = records.merge(url => records.fetch(url).merge(field => "0" * 64))
      assert_raises(RuntimeError) { Inventory.gem_components(changed) }
    end
    records.delete(url)
    assert_raises(RuntimeError) { Inventory.gem_components(records) }
    assert_raises(RuntimeError) { Inventory.gem_specs("PATH\n  remote: other", "fixture") }
  end

  def test_npm_integrity_and_registry_are_mandatory
    lock = JSON.parse(Inventory.read(Inventory::NPM))
    item = lock.fetch("packages").fetch("node_modules/@informalsystems/quint")
    item["integrity"] = "sha512-AA=="
    assert_raises(RuntimeError) { Inventory.npm_components(lock) }
    item["resolved"] = "https://example.invalid/quint.tgz"
    assert_match(/package source/, assert_raises(RuntimeError) { Inventory.npm_components(lock) }.message)
  end

  def test_spdx_or_disjunction_honors_dual_licensed_gems_and_keeps_blueoak_blocked
    report = CI.scan_sbom(sbom: Inventory.spdx, policy: policy)
    assert_equal 192, report.fetch("component_count")
    assert_equal "failed", report.fetch("status")
    expected = [
      { "kind" => "license_unapproved", "reason" => "component tar uses unapproved license BlueOak-1.0.0" },
      { "kind" => "license_unapproved", "reason" => "component chownr uses unapproved license BlueOak-1.0.0" },
      { "kind" => "license_unapproved", "reason" => "component minipass uses unapproved license BlueOak-1.0.0" },
      { "kind" => "license_unapproved", "reason" => "component yallist uses unapproved license BlueOak-1.0.0" }
    ]
    assert_equal expected, report.fetch("blockers")
  end

  def test_spdx_expression_evaluator_handles_or_and_parentheses_and_invalid_syntax
    sbom = lambda do |license|
      {
        "kind" => CI::SBOM_KIND,
        "schema_version" => CI::SCHEMA_VERSION,
        "format" => "spdx-json",
        "components" => [{ "name" => "pkg", "version" => "1.0.0", "license" => license }]
      }
    end

    assert_equal "passed", CI.scan_sbom(sbom: sbom.call("Ruby OR GPL-2.0-only"), policy: policy).fetch("status")
    assert_equal "passed", CI.scan_sbom(sbom: sbom.call("MIT OR Artistic-1.0-Perl OR GPL-2.0-or-later"), policy: policy).fetch("status")
    assert_equal "passed", CI.scan_sbom(sbom: sbom.call("(MIT OR GPL-2.0-only) AND BSD-3-Clause"), policy: policy).fetch("status")

    conj_denied = CI.scan_sbom(sbom: sbom.call("(MIT OR Apache-2.0) AND GPL-2.0-only"), policy: policy)
    assert_equal "failed", conj_denied.fetch("status")
    assert_equal ["license_denied"], conj_denied.fetch("blockers").map { |b| b.fetch("kind") }

    both_disallowed = CI.scan_sbom(sbom: sbom.call("GPL-2.0-only OR BlueOak-1.0.0"), policy: policy)
    assert_equal "failed", both_disallowed.fetch("status")
    assert_equal %w[license_denied license_unapproved], both_disallowed.fetch("blockers").map { |b| b.fetch("kind") }

    malformed = CI.scan_sbom(sbom: sbom.call("MIT AND"), policy: policy)
    assert_equal "failed", malformed.fetch("status")
    assert_equal ["license_unapproved"], malformed.fetch("blockers").map { |b| b.fetch("kind") }

    unapproved_with = CI.scan_sbom(sbom: sbom.call("Apache-2.0 WITH LLVM-exception"), policy: policy)
    assert_equal "failed", unapproved_with.fetch("status")
    assert_equal ["license_unapproved"], unapproved_with.fetch("blockers").map { |b| b.fetch("kind") }
  end
end
