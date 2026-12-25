# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "../lib/rails_formal/evidence"
require_relative "../lib/rails_formal/evidence_audit"
require_relative "../lib/rails_formal/evidence_independent_verifier"

class EvidenceAuditR1R5Test < Minitest::Test
  V = RailsFormal::EvidenceIndependentVerifier

  def with_temp_git_repo
    Dir.mktmpdir("evd13") do |dir|
      git(dir, "init")
      git(dir, "config", "core.autocrlf", "false")
      git(dir, "config", "user.email", "ci@example.test")
      git(dir, "config", "user.name", "CI Test")
      yield dir
    end
  end

  def git(dir, *args)
    out, err, status = Open3.capture3("git", "-C", dir, *args)
    raise "git #{args.join(' ')} failed: #{err}" unless status.success?

    out.strip
  end

  def recompute_evidence_id(item)
    without_id = item.reject { |k, _| k == "id" }
    item["id"] = Digest::SHA256.hexdigest(JSON.generate(without_id))[0, 24]
  end

  # 13.R4 Counterexample A:
  # 2 assertions in one RSpec file; delete the 2nd failing assertion and doctor
  # every self-declared counter in coverage & extraction_summary to 1.
  def test_counterexample_a_rejects_omitted_assertion_even_with_doctored_counts
    with_temp_git_repo do |dir|
      FileUtils.mkdir_p(File.join(dir, "spec"))
      File.write(File.join(dir, "spec/two_checks_spec.rb"), <<~RUBY)
        RSpec.describe "Two checks" do
          it "keeps both expectations" do
            expect(1).to eq(1)
            expect(2).to eq(3)
          end
        end
      RUBY
      git(dir, "add", ".")
      git(dir, "commit", "-m", "add spec")

      doc = RailsFormal::EvidenceExtractor.new(root: dir).extract(["spec/two_checks_spec.rb"])
      assert_equal 2, doc.fetch("evidence").length
      valid_report = RailsFormal::EvidenceAudit.audit_evidence(doc, root: dir)
      assert_equal "valid", valid_report.fetch("status"), valid_report.fetch("issues").join("\n")
      assert_equal 2, valid_report.dig("denominators", "independent_assertion_denominator")
      assert_equal 2, valid_report.dig("denominators", "extracted_assertions")

      # Tamper: drop expect(2).to eq(3) and make all internal counts self-consistent at 1
      tampered = JSON.parse(JSON.generate(doc))
      tampered["evidence"] = [tampered["evidence"].first]
      row = tampered["coverage"].first
      row["evidence_count"] = 1
      row["assertion_count"] = 1
      row["disposition_counts"]["extracted"] = 1
      tampered["extraction_summary"]["assertions"] = 1
      tampered["extraction_summary"]["evidence_classes"]["test_expectation"] = 1
      tampered["extraction_summary"]["source_classes"]["rspec"]["evidence"] = 1
      tampered["extraction_summary"]["source_classes"]["rspec"]["assertions"] = 1

      report = RailsFormal::EvidenceAudit.audit_evidence(tampered, root: dir)
      assert_equal "invalid", report.fetch("status")
      assert_equal 2, report.dig("denominators", "independent_assertion_denominator")
      assert_equal 1, report.dig("denominators", "extracted_assertions")
      assert_equal 1, report.dig("denominators", "missing_assertions")
      assert_includes report.fetch("issues").join("\n"), "independent AST assertion missing"
    end
  end

  # 13.R4 Counterexample B:
  # Scope contains 2 files; omit the second file from sources/coverage/evidence
  # and doctor summary counts to match 1.
  def test_counterexample_b_rejects_omitted_file_against_independent_git_tree_denominator
    with_temp_git_repo do |dir|
      FileUtils.mkdir_p(File.join(dir, "spec"))
      File.write(File.join(dir, "spec/first_spec.rb"), "expect(1).to eq(1)\n")
      File.write(File.join(dir, "spec/second_spec.rb"), "expect(2).to eq(3)\n")
      git(dir, "add", ".")
      git(dir, "commit", "-m", "add two specs")
      commit = git(dir, "rev-parse", "HEAD")

      scope = { "use_git_tree" => true, "include" => ["spec/*_spec.rb"] }
      doc_partial = RailsFormal::EvidenceExtractor.new(root: dir).extract(["spec/first_spec.rb"])

      report = RailsFormal::EvidenceAudit.audit_evidence(
        doc_partial, root: dir, required_source_classes: ["rspec"], scope: scope
      )
      assert_equal "invalid", report.fetch("status")
      assert_equal 2, report.dig("denominators", "independent_file_denominator")
      assert_equal 1, report.dig("denominators", "submitted_file_count")
      assert_equal 1, report.dig("denominators", "missing_files")
      assert_includes report.fetch("issues").join("\n"), "spec/second_spec.rb"

      inventory = V.source_inventory(root: dir, commit: commit, scope: scope)
      assert_equal "git_tree", inventory.fetch("origin")
      completeness = V.verify_coverage_completeness(inventory, doc_partial, root: dir)
      assert_equal false, completeness.fetch("complete")
      assert_equal ["spec/second_spec.rb"], completeness.fetch("untracked_files")
    end
  end

  # 13.R4 Counterexample C:
  # Replace statement at a valid line/column, copy source sha256/commit, and
  # recompute self-hash evidence ID.
  def test_counterexample_c_rejects_fabricated_statement_even_with_recomputed_id
    with_temp_git_repo do |dir|
      FileUtils.mkdir_p(File.join(dir, "test"))
      File.write(File.join(dir, "test/sample_test.rb"), <<~RUBY)
        class SampleTest
          def test_truth
            assert_equal 200, status
          end
        end
      RUBY
      git(dir, "add", ".")
      git(dir, "commit", "-m", "add minitest")

      doc = RailsFormal::EvidenceExtractor.new(root: dir).extract(["test/sample_test.rb"])
      tampered = JSON.parse(JSON.generate(doc))
      ev = tampered["evidence"].find { |item| item["class"] == "test_expectation" }
      ev["statement"] = "assert_equal 500, fabricated_status"
      recompute_evidence_id(ev)

      report = RailsFormal::EvidenceAudit.audit_evidence(tampered, root: dir)
      assert_equal "invalid", report.fetch("status")
      assert_operator report.dig("denominators", "fragment_mismatches"), :>=, 1
      assert_includes report.fetch("issues").join("\n"), "does not match source AST fragment"
    end
  end

  # 13.R4 Counterexample D:
  # Set repository.commit and all evidence[*].source.commit to the same fake commit.
  def test_counterexample_d_rejects_fabricated_git_commit_and_stale_blob
    with_temp_git_repo do |dir|
      FileUtils.mkdir_p(File.join(dir, "test"))
      File.write(File.join(dir, "test/sample_test.rb"), "assert_equal 1, 1\n")
      git(dir, "add", ".")
      git(dir, "commit", "-m", "initial")

      doc = RailsFormal::EvidenceExtractor.new(root: dir).extract(["test/sample_test.rb"])
      fake_commit = "deadbeef" * 5
      tampered = JSON.parse(JSON.generate(doc))
      tampered["repository"]["commit"] = fake_commit
      tampered["evidence"].each do |item|
        item["source"]["commit"] = fake_commit
        recompute_evidence_id(item)
      end

      report = RailsFormal::EvidenceAudit.audit_evidence(tampered, root: dir, verify_git: true)
      assert_equal "invalid", report.fetch("status")
      assert_includes report.fetch("issues").join("\n"), "does not exist in git history"

      # Now test git blob mismatch (dirty working tree vs committed blob)
      File.write(File.join(dir, "test/sample_test.rb"), "assert_equal 1, 2\n")
      dirty_doc = RailsFormal::EvidenceExtractor.new(root: dir).extract(["test/sample_test.rb"])
      blob_report = RailsFormal::EvidenceAudit.audit_evidence(dirty_doc, root: dir, verify_git: true, verify_git_blobs: true)
      assert_equal "invalid", blob_report.fetch("status")
      assert_includes blob_report.fetch("issues").join("\n"), "does not match git blob"
    end
  end

  # 13.R1 & 13.R2: Dynamic assertions, unsupported matchers, path normalization,
  # unauthorized exclusions, and runtime observation separation.
  def test_dynamic_assertions_unsupported_matchers_and_scope_governance
    with_temp_git_repo do |dir|
      FileUtils.mkdir_p(File.join(dir, "spec"))
      File.write(File.join(dir, "spec/dynamic_spec.rb"), <<~RUBY)
        RSpec.describe "Dynamic" do
          it "uses dynamic matcher and send" do
            expect(val).to @custom_matcher
            send(:expect, other).to eq(1)
          end
        end
      RUBY
      File.write(File.join(dir, "spec/excluded_spec.rb"), "expect(1).to eq(1)\n")
      git(dir, "add", ".")
      git(dir, "commit", "-m", "dynamic and excluded")
      commit = git(dir, "rev-parse", "HEAD")

      doc = RailsFormal::EvidenceExtractor.new(root: dir).extract(["spec/dynamic_spec.rb"])
      report = RailsFormal::EvidenceAudit.audit_evidence(doc, root: dir)
      assert_equal "valid", report.fetch("status"), report.fetch("issues").join("\n")
      assert_equal "partial", report.fetch("completeness_status")
      assert_operator report.dig("denominators", "dynamic_unknown_assertions"), :>=, 2
      assert_equal false, report.dig("denominators", "runtime_observation_present")

      # Concealing dynamic constructs as supported/extracted must fail
      concealed = JSON.parse(JSON.generate(doc))
      concealed["coverage"].first["status"] = "supported"
      concealed["coverage"].first["disposition"] = "extracted"
      concealed["coverage"].first["unsupported_constructs"] = []
      concealed["coverage"].first["uninterpreted_construct_count"] = 0
      concealed["coverage"].first["unsupported_construct_count"] = 0
      concealed["coverage"].first["diagnostic_count"] = 0
      concealed["coverage"].first["construct_inventory"] = {}
      concealed["extraction_summary"]["dispositions"]["unsupported"] = 0
      concealed["extraction_summary"]["dispositions"]["extracted"] = 1
      concealed["extraction_summary"]["source_classes"]["rspec"]["unsupported"] = 0
      concealed["extraction_summary"]["source_classes"]["rspec"]["extracted"] = 1

      concealed_report = RailsFormal::EvidenceAudit.audit_evidence(concealed, root: dir)
      assert_equal "invalid", concealed_report.fetch("status")
      assert_includes concealed_report.fetch("issues").join("\n"), "dynamic/unanalysable"

      # Unauthorized exclusion in scope must fail; authorized exclusion passes
      unauth_scope = { "use_git_tree" => true, "include" => ["spec/*_spec.rb"], "exclude" => ["spec/excluded_spec.rb"] }
      unauth_report = RailsFormal::EvidenceAudit.audit_evidence(doc, root: dir, scope: unauth_scope)
      assert_equal "invalid", unauth_report.fetch("status")
      assert_includes unauth_report.fetch("issues").join("\n"), "unauthorized scope exclusion"

      auth_scope = unauth_scope.merge(
        "authorized_exclusions" => [{ "path" => "spec/excluded_spec.rb", "reason" => "legacy fixture", "approved_by" => "security-reviewer" }]
      )
      auth_report = RailsFormal::EvidenceAudit.audit_evidence(doc, root: dir, scope: auth_scope)
      assert_equal "valid", auth_report.fetch("status"), auth_report.fetch("issues").join("\n")
      assert_equal 1, auth_report.dig("denominators", "independent_file_denominator")

      # Duplicate normalized path detection
      dup_doc = JSON.parse(JSON.generate(doc))
      dup_doc["sources"] << dup_doc["sources"].first.merge("path" => "./spec/dynamic_spec.rb")
      dup_report = RailsFormal::EvidenceAudit.audit_evidence(dup_doc, root: dir)
      assert_equal "invalid", dup_report.fetch("status")
      assert_includes dup_report.fetch("issues").join("\n"), "duplicate normalized source path"

      # Independent inventory has stable IDs bound to commit, path, span, AST kind
      inv = V.assertion_inventory("spec/dynamic_spec.rb", root: dir, commit: commit)
      assert_equal 1, inv.fetch("assertions").length
      assert_match(/\A[0-9a-f]{24}\z/, inv.fetch("assertions").first.fetch("inventory_id"))
    end
  end
end
