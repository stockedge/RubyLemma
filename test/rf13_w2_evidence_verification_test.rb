# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/evidence"
require_relative "../lib/rails_formal/evidence_audit"
require_relative "../lib/rails_formal/evidence_independent_verifier"
require_relative "../lib/rails_formal/validation"

class Rf13W2EvidenceVerificationTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  V = RailsFormal::EvidenceIndependentVerifier

  def write_file(root, relative, content)
    path = File.join(root, relative)
    FileUtils.mkdir_p(File.dirname(path))
    File.write(path, content)
  end

  def positive_files
    {
      "Gemfile.lock" => <<~LOCK,
        GEM
          specs:
            rails (8.0.5.2)

        PLATFORMS
          x86_64-linux

        DEPENDENCIES
          rails (~> 8.0.5)
      LOCK
      "config/routes.rb" => <<~RUBY,
        Rails.application.routes.draw do
          get "/widgets", to: "widgets#index"
        end
      RUBY
      "app/models/widget.rb" => <<~RUBY,
        class Widget < ApplicationRecord
          validates :name, presence: true
        end
      RUBY
      "app/jobs/sync_job.rb" => <<~RUBY,
        class SyncJob < ApplicationJob
          queue_as :default
        end
      RUBY
      "spec/widget_spec.rb" => <<~RUBY,
        RSpec.describe "Widget" do
          it "works" do
            expect(1).to eq(1)
          end
        end
      RUBY
      "test/widget_test.rb" => <<~RUBY
        class WidgetTest < Minitest::Test
          def test_ok
            assert_equal 1, 1
          end
        end
      RUBY
    }
  end

  def negative_files
    {
      "app/helpers/broken_helper.rb" => "module BrokenHelper\n  def broken(\nend\n",
      "app/models/mystery_model.rb" => <<~RUBY,
        class MysteryModel < ApplicationRecord
          unknown_macro :thing
        end
      RUBY
      "app/helpers/dynamic_helper.rb" => <<~RUBY,
        module DynamicHelper
          define_method(:label) { "x" }
        end
      RUBY
      "spec/failed_spec.rb" => <<~RUBY
        RSpec.describe "failed projection" do
          it "uses an unsupported matcher" do
            expect(1).to match(1)
          end
        end
      RUBY
    }
  end

  def tamper_coverage_supported!(document, source_path)
    doc = JSON.parse(JSON.generate(document))
    row = doc.fetch("coverage").find { |item| item.fetch("source") == source_path }
    row["status"] = "supported"
    row["disposition"] = "extracted"
    row["unsupported_constructs"] = []
    row["unsupported_construct_count"] = 0
    row["uninterpreted_construct_count"] = 0
    row["uninterpreted_only_count"] = 0
    row["diagnostic_count"] = 0
    row["construct_inventory"] = {}
    row["disposition_counts"] = { "extracted" => row.fetch("evidence_count", 0),
                                  "uninterpreted" => 0, "unsupported" => 0, "not_scanned" => 0 }
    doc
  end

  def test_independent_filesystem_walk_reconciles_positive_bundle_and_evaluator_summary
    Dir.mktmpdir("rf13-w2-positive-") do |root|
      positive_files.each { |relative, content| write_file(root, relative, content) }
      expected_paths = positive_files.keys.sort

      inventory = V.source_inventory(root: root)
      assert_equal "filesystem", inventory.fetch("origin")
      assert_equal expected_paths, inventory.fetch("files").map { |item| item.fetch("path") }.sort
      assert_empty inventory.fetch("unauthorized_exclusions")
      inventory.fetch("files").each do |entry|
        path = File.join(root, entry.fetch("path"))
        assert_equal Digest::SHA256.file(path).hexdigest, entry.fetch("sha256")
      end

      document = RailsFormal::EvidenceExtractor.new(root: root).extract(expected_paths)
      assert_same document, RailsFormal::Validation.evidence!(document)
      report = RailsFormal::EvidenceAudit.audit_evidence(
        document, root: root, independent_inventory: inventory
      )
      assert_equal "valid", report.fetch("status"), report.fetch("issues").join("\n")
      assert_equal expected_paths.length, report.dig("denominators", "independent_file_denominator")
      assert_equal expected_paths.length, report.dig("denominators", "submitted_file_count")
      assert_equal 0, report.dig("denominators", "missing_files")
      assert_equal 0, report.dig("denominators", "fragment_mismatches")
      assert_equal 0, report.dig("denominators", "misattributed_assertions")
      assert_equal 2, report.dig("denominators", "independent_assertion_denominator")
      assert_equal 2, report.dig("denominators", "extracted_assertions")

      summary_path = File.join(root, "summary.json")
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, File.join(ROOT, "tools/evaluate_rails_repository.rb"),
        "--root", root, "--summary", summary_path, "--repository", "rf13-w2-neutral"
      )
      assert status.success?, "#{stdout}\n#{stderr}"
      summary = JSON.parse(File.read(summary_path))
      assert_equal "filesystem", summary.dig("scope", "independent_walk_origin")
      assert_equal expected_paths.length, summary.dig("scope", "selected_source_count")
      assert_equal "valid", summary.dig("verification", "status")
      assert_equal "filesystem", summary.dig("verification", "origin")
      assert_equal expected_paths.length,
                   summary.dig("verification", "denominators", "independent_file_denominator")
      assert_equal 0, summary.dig("verification", "denominators", "missing_files")
      assert_equal 0, summary.dig("verification", "denominators", "unauthorized_exclusions")
      assert_equal 0, summary.dig("verification", "denominators", "fragment_mismatches")
      assert_equal summary.dig("scope", "source_paths_sha256"),
                   summary.dig("verification", "walked_source_paths_sha256")
    end
  end

  def test_independent_filesystem_walk_rejects_omitted_file_altered_source_and_unauthorized_scope_exclusion
    Dir.mktmpdir("rf13-w2-walk-negative-") do |root|
      files = {
        "app/models/widget.rb" => "class Widget < ApplicationRecord\n  validates :name, presence: true\nend\n",
        "spec/widget_spec.rb" => "RSpec.describe \"Widget\" do\n  it \"works\" do\n    expect(1).to eq(1)\n  end\nend\n"
      }
      files.each { |relative, content| write_file(root, relative, content) }
      inventory = V.source_inventory(root: root)
      assert_equal files.keys.sort, inventory.fetch("files").map { |item| item.fetch("path") }.sort

      partial = RailsFormal::EvidenceExtractor.new(root: root).extract(["app/models/widget.rb"])
      omitted = RailsFormal::EvidenceAudit.audit_evidence(
        partial, root: root, independent_inventory: inventory
      )
      assert_equal "invalid", omitted.fetch("status")
      assert_equal 1, omitted.dig("denominators", "missing_files")
      assert_equal ["spec/widget_spec.rb"], omitted.fetch("independent_verification").fetch("missing_files")
      assert_includes omitted.fetch("issues").join("\n"), "missing from submitted bundle"

      complete = RailsFormal::EvidenceExtractor.new(root: root).extract(files.keys)
      valid = RailsFormal::EvidenceAudit.audit_evidence(
        complete, root: root, independent_inventory: inventory
      )
      assert_equal "valid", valid.fetch("status"), valid.fetch("issues").join("\n")

      write_file(root, "app/models/widget.rb", "class Widget < ApplicationRecord\n  validates :name, presence: false\nend\n")
      changed_inventory = V.source_inventory(root: root)
      stale = RailsFormal::EvidenceAudit.audit_evidence(
        complete, root: root, independent_inventory: changed_inventory
      )
      assert_equal "invalid", stale.fetch("status")
      stale_issues = stale.fetch("issues").join("\n")
      assert_includes stale_issues, "stale or altered source"
      assert_includes stale_issues, "does not match independent inventory"

      duplicate = JSON.parse(JSON.generate(complete))
      duplicate["sources"] << duplicate["sources"].first.merge("path" => "./spec/widget_spec.rb")
      duplicate_report = RailsFormal::EvidenceAudit.audit_evidence(
        duplicate, root: root, independent_inventory: inventory
      )
      assert_equal "invalid", duplicate_report.fetch("status")
      assert_includes duplicate_report.fetch("issues").join("\n"), "duplicate normalized source path"

      unauthorized_scope = {
        "include" => ["**/*.rb"],
        "exclude" => ["spec/widget_spec.rb"]
      }
      excluded_inventory = V.source_inventory(root: root, scope: unauthorized_scope)
      assert_equal 1, excluded_inventory.fetch("unauthorized_exclusions").length
      excluded = RailsFormal::EvidenceAudit.audit_evidence(
        partial, root: root, independent_inventory: excluded_inventory
      )
      assert_equal "invalid", excluded.fetch("status")
      assert_includes excluded.fetch("issues").join("\n"), "unauthorized scope exclusion"
    end
  end

  def test_unparsed_unresolved_dynamic_and_failed_rspec_are_never_supported
    Dir.mktmpdir("rf13-w2-negative-") do |root|
      negative_files.each { |relative, content| write_file(root, relative, content) }
      paths = negative_files.keys.sort
      inventory = V.source_inventory(root: root)
      document = RailsFormal::EvidenceExtractor.new(root: root).extract(paths)
      assert_same document, RailsFormal::Validation.evidence!(document)
      coverage = document.fetch("coverage").to_h { |row| [row.fetch("source"), row] }

      broken = coverage.fetch("app/helpers/broken_helper.rb")
      assert_equal "failed_closed", broken.fetch("status")
      assert_equal "unsupported", broken.fetch("disposition")
      assert_match(/Prism syntax errors/, broken.fetch("reason"))
      refute_equal "supported", broken.fetch("status")

      unresolved = coverage.fetch("app/models/mystery_model.rb")
      assert_equal "partial", unresolved.fetch("status")
      assert_equal "unsupported", unresolved.fetch("disposition")
      assert unresolved.fetch("unsupported_constructs").any? { |item|
        item.fetch("construct") == "call:unknown_macro" && item.fetch("disposition") == "unsupported"
      }
      refute_equal "supported", unresolved.fetch("status")

      dynamic = coverage.fetch("app/helpers/dynamic_helper.rb")
      assert_equal "partial", dynamic.fetch("status")
      assert_equal "unsupported", dynamic.fetch("disposition")
      assert dynamic.fetch("unsupported_constructs").any? { |item|
        item.fetch("construct") == "dynamic_ruby:define_method" && item.fetch("disposition") == "unsupported"
      }
      refute_equal "supported", dynamic.fetch("status")

      failed_spec = coverage.fetch("spec/failed_spec.rb")
      assert_equal "unsupported", failed_spec.fetch("status")
      assert_equal "unsupported", failed_spec.fetch("disposition")
      assert_equal 1, failed_spec.fetch("assertion_count")
      failed_expectations = document.fetch("evidence").select do |item|
        item.dig("source", "path") == "spec/failed_spec.rb" && item.fetch("class") == "test_expectation"
      end
      assert_equal 1, failed_expectations.length
      expectation = failed_expectations.first
      assert_equal "unsupported", expectation.dig("data", "semantic_status")
      assert_equal true, expectation.dig("data", "preserved_on_failure")
      assert_equal "matcher_arguments", expectation.dig("data", "expected", "kind")
      assert_equal ["1"], expectation.dig("data", "expected", "arguments")
      assert_equal "1", expectation.dig("data", "actual", "source")
      refute_equal "supported", failed_spec.fetch("status")

      assert document.fetch("coverage").none? { |row| row.fetch("status") == "supported" }
      report = RailsFormal::EvidenceAudit.audit_evidence(
        document, root: root, independent_inventory: inventory
      )
      assert_equal "valid", report.fetch("status"), report.fetch("issues").join("\n")
      assert_equal "partial", report.fetch("completeness_status")
      assert_equal paths.length, report.dig("denominators", "independent_file_denominator")
      assert_equal 1, report.dig("denominators", "independent_assertion_denominator")
      assert_equal 1, report.dig("denominators", "extracted_assertions")
      assert_equal 1, report.dig("denominators", "unsupported_assertions")
      assert_equal 0, report.dig("denominators", "missing_assertions")
      assert_equal 0, report.dig("denominators", "fragment_mismatches")
      assert_equal false, report.dig("denominators", "runtime_observation_present")

      summary_path = File.join(root, "negative-summary.json")
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, File.join(ROOT, "tools/evaluate_rails_repository.rb"),
        "--root", root, "--summary", summary_path, "--repository", "rf13-w2-negative"
      )
      assert status.success?, "#{stdout}\n#{stderr}"
      summary = JSON.parse(File.read(summary_path))
      assert_equal "valid", summary.dig("verification", "status")
      assert_equal "partial", summary.dig("verification", "completeness_status")
      assert_equal 0, summary.dig("results", "extractor_supported_sources")
      assert_equal 0, summary.dig("results", "coverage_by_status").fetch("supported", 0)
      assert_equal paths.length, summary.dig("verification", "denominators", "independent_file_denominator")
    end
  end

  def test_concealing_negative_sources_as_supported_is_rejected_by_independent_checks
    Dir.mktmpdir("rf13-w2-concealment-") do |root|
      negative_files.each { |relative, content| write_file(root, relative, content) }
      paths = negative_files.keys.sort
      inventory = V.source_inventory(root: root)
      document = RailsFormal::EvidenceExtractor.new(root: root).extract(paths)

      {
        "app/helpers/broken_helper.rb" => "Prism syntax errors",
        "app/models/mystery_model.rb" => "unresolved call",
        "app/helpers/dynamic_helper.rb" => "dynamic Ruby construct",
        "spec/failed_spec.rb" => "unsupported assertion"
      }.each do |path, expected_issue|
        tampered = tamper_coverage_supported!(document, path)
        report = RailsFormal::EvidenceAudit.audit_evidence(
          tampered, root: root, independent_inventory: inventory
        )
        assert_equal "invalid", report.fetch("status"), path
        issues = report.fetch("issues").join("\n")
        assert_includes issues, expected_issue, "#{path}: #{issues}"
      end
    end
  end
end
