# frozen_string_literal: true

require "json"
require "minitest/autorun"
require_relative "../lib/rails_formal/assurance"
require_relative "../tools/assurance_gate_matrix"

# G1 evidence-binding gate for the strengthened issues #21/#30/#31/#34/#35/
# #49/#54/#60/#62/#63. The test projects the checked ledger into a
# per-condition matrix and rejects a matrix that swaps evidence, changes a
# digest or proposition, drops a condition, or promotes the independent-review
# gate without review. It does not treat the total test count, a path, a
# self-declared status, or a bare hash as evidence.
class GGateMatrixTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  TARGETS = AssuranceGateMatrix::TARGET_ISSUES

  def catalog
    @catalog ||= JSON.parse(File.read(File.join(ROOT, "rails_formal/assurance/issues.json"), encoding: "utf-8"))
  end

  def resolution
    @resolution ||= JSON.parse(File.read(File.join(ROOT, "rails_formal/assurance/resolution.json"), encoding: "utf-8"))
  end

  def contracts
    @contracts ||= JSON.parse(File.read(File.join(ROOT, "rails_formal/assurance/criterion_contracts.json"), encoding: "utf-8"))
  end

  def matrix
    @matrix ||= AssuranceGateMatrix.build(root: ROOT)
  end

  def copy(value)
    JSON.parse(JSON.generate(value))
  end

  def test_matrix_binds_every_criterion_and_keeps_g4_not_run
    AssuranceGateMatrix.verify!(matrix, root: ROOT)
    assert_equal TARGETS.length, matrix.fetch("issues").length
    assert_equal TARGETS.sort, matrix.fetch("issues").keys.map(&:to_i).sort

    matrix.fetch("issues").each do |number, issue|
      catalog_issue = catalog.fetch("issues").find { |item| item.fetch("number") == number.to_i }
      assert_equal catalog_issue.fetch("criterion_ids"), issue.fetch("criteria").keys
      entry = resolution.fetch("issues").fetch(number)
      issue.fetch("criteria").each_with_index do |(_id, row), index|
        assert_equal entry.fetch("criteria").fetch(index), row.fetch("status")
        if row.fetch("status") == "not_run"
          assert_empty row.fetch("evidence"), "#{number}: not_run criterion carries evidence"
          refute_empty row.fetch("gap").to_s, "#{number}: not_run criterion has no gap explanation"
        else
          refute_empty row.fetch("evidence"), "#{number}: completed criterion has no evidence"
          assert_nil row.fetch("gap")
        end
      end
      assert_equal "not_run", issue.fetch("criteria").fetch("#{number}.G4").fetch("status") if
        AssuranceGateMatrix::REJECTED_G4.include?(number.to_i)
      g4 = issue.fetch("criteria").fetch("#{number}.G4")
      case g4.fetch("status")
      when "not_run"
        assert_includes AssuranceGateMatrix::REJECTED_G4, number.to_i,
                        "##{number}: only a rejected issue may keep G4 not_run"
        assert_match(/independent review/i, g4.fetch("gap"))
      when "tested"
        refute_includes AssuranceGateMatrix::REJECTED_G4, number.to_i,
                        "##{number}: rejected G4 must remain not_run"
        assert_nil g4["gap"]
        kinds = g4.fetch("evidence").map { |evidence| evidence.fetch("kind") }
        assert_includes kinds, "document", "##{number}: G4 needs the review document"
        assert_includes kinds, "test", "##{number}: G4 needs the test witness"
      else
        flunk "##{number}: unexpected G4 status #{g4['status'].inspect}"
      end
    end
  end

  def test_each_completed_execution_binds_a_passed_zero_skip_run_and_observed_tool
    matrix.fetch("issues").each do |number, issue|
      issue.fetch("criteria").each do |id, row|
        next unless %w[tested translation_validated].include?(row.fetch("status"))

        row.fetch("evidence").each do |evidence|
          next if evidence.fetch("kind") == "document"

          execution = evidence.fetch("execution")
          result = execution.fetch("structured_result")
          assert_equal "passed", result.fetch("status"), "#{id}: structured result"
          assert_equal 0, result.fetch("skips").to_i, "#{id}: required skips cannot complete a criterion"
          assert_equal 0, execution.fetch("exit_code").to_i, "#{id}: exit code"
          assert_match(/\A[0-9a-f]{64}\z/, execution.fetch("sha256"), "#{id}: artifact digest")
          assert_match(/\A[0-9a-f]{64}\z/, execution.fetch("dependencies_sha256"), "#{id}: dependency digest")
          refute_empty execution.fetch("tool_versions").fetch("ruby", ""), "#{id}: ruby version"
        end
        observed_tools = row.fetch("evidence").filter_map do |evidence|
          execution = evidence["execution"]
          execution.fetch("tool_versions").keys if execution
        end.flatten.uniq
        required_tools = id.end_with?(".G4", ".G5") ? %w[ruby] :
                         AssuranceGateMatrix::REQUIRED_TOOLS.fetch(number.to_i)
        required_tools.each do |tool|
          assert_includes observed_tools, tool, "#{id}: #{tool} version"
        end
      end
    end
  end

  def test_issue_34_g4_uses_the_final_review_artifact
    g4 = matrix.fetch("issues").fetch("34").fetch("criteria").fetch("34.G4")
    assert_equal "tested", g4.fetch("status")
    document = g4.fetch("evidence").find { |evidence| evidence.fetch("kind") == "document" }
    witness = g4.fetch("evidence").find { |evidence| evidence.fetch("kind") == "test" }
    assert_equal "rails_formal/assurance/g4_review_34.json", document.fetch("path")
    assert_equal "test/g4_review_34_test.rb", witness.fetch("path")
    assert_equal "rails_formal/assurance/runs/local/g4_review_34.json", witness.dig("execution", "path")
  end

  def test_partial_or_duplicated_evidence_is_rejected_before_artifact_checks
    original = matrix.dig("issues", "21", "criteria", "21.G3", "evidence")
    assert_operator original.size, :>=, 2
    [original.drop(1), original + [original.first], [original.last] + original.drop(1)].each do |items|
      broken = copy(matrix)
      broken.dig("issues", "21", "criteria", "21.G3")["evidence"] = items
      error = assert_raises(RuntimeError) { AssuranceGateMatrix.verify!(broken, root: ROOT) }
      assert_match(/21\.G3 evidence ids mismatch/, error.message)
    end
  end

  def test_swapping_evidence_between_criteria_is_rejected
    broken = copy(matrix)
    criteria = broken.fetch("issues").values.flat_map { |issue| issue.fetch("criteria").to_a }
    candidates = criteria.select { |_id, row| row.fetch("evidence").length == 1 }
    pair = candidates.combination(2).find do |left, right|
      left[1].fetch("evidence").first.fetch("id") != right[1].fetch("evidence").first.fetch("id") &&
        left[1].fetch("evidence").first.fetch("sha256") != right[1].fetch("evidence").first.fetch("sha256")
    end
    refute_nil pair, "need two criteria with different single evidence entries for the swap mutation"
    first_id, first = pair[0]
    second_id, second = pair[1]
    first["evidence"], second["evidence"] = second["evidence"], first["evidence"]
    error = assert_raises(RuntimeError) { AssuranceGateMatrix.verify!(broken, root: ROOT) }
    assert_match(/#{Regexp.escape(first_id)}|#{Regexp.escape(second_id)}/, error.message)
  end

  def test_changing_an_artifact_digest_is_rejected
    broken = copy(matrix)
    evidence = broken.fetch("issues").values.flat_map { |issue| issue.fetch("criteria").values }
                     .flat_map { |row| row.fetch("evidence") }
                     .find { |item| item.key?("execution") }
    refute_nil evidence
    evidence.fetch("execution")["sha256"] = "0" * 64
    error = assert_raises(RuntimeError) { AssuranceGateMatrix.verify!(broken, root: ROOT) }
    assert_match(/digest|artifact/, error.message)
  end

  def test_removing_a_criterion_is_rejected
    broken = copy(matrix)
    broken.fetch("issues").fetch("21").fetch("criteria").delete("21.C1")
    error = assert_raises(RuntimeError) { AssuranceGateMatrix.verify!(broken, root: ROOT) }
    assert_match(/criterion ids mismatch/, error.message)
  end

  def test_changing_the_expected_proposition_is_rejected
    broken = copy(matrix)
    broken.fetch("issues").fetch("30").fetch("criteria").fetch("30.C1")["expected_proposition"] = "different"
    error = assert_raises(RuntimeError) { AssuranceGateMatrix.verify!(broken, root: ROOT) }
    assert_match(/expected proposition/, error.message)
  end

  def test_claiming_g4_without_review_is_rejected
    broken = copy(matrix)
    g4 = broken.fetch("issues").fetch("30").fetch("criteria").fetch("30.G4")
    g4["status"] = "tested"
    g4["evidence"] = [{
      "id" => "forged", "kind" => "test", "path" => "test/assurance_test.rb",
      "command" => "ruby -w test/assurance_test.rb", "result" => "passed (exit 0)",
      "sha256" => "0" * 64, "commit" => "0" * 40, "supported_criteria" => ["30.G4"]
    }]
    error = assert_raises(RuntimeError) { AssuranceGateMatrix.verify!(broken, root: ROOT) }
    assert_match(/expected execution|G4|evidence|status/, error.message)
  end

  def test_removing_the_g4_review_document_is_rejected
    broken = copy(matrix)
    g4 = broken.fetch("issues").fetch("21").fetch("criteria").fetch("21.G4")
    g4["evidence"] = g4.fetch("evidence").reject { |evidence| evidence.fetch("kind") == "document" }
    error = assert_raises(RuntimeError) { AssuranceGateMatrix.verify!(broken, root: ROOT) }
    assert_match(/document and test evidence/, error.message)
  end

  def test_stale_source_digest_is_rejected
    broken = copy(matrix)
    broken.fetch("source")["resolution_sha256"] = "0" * 64
    error = assert_raises(RuntimeError) { AssuranceGateMatrix.verify!(broken, root: ROOT) }
    assert_match(/stale/, error.message)
  end

  def test_dropping_a_resolution_evidence_item_is_rejected
    broken = copy(matrix)
    row = broken.fetch("issues").fetch("49").fetch("criteria").fetch("49.C1")
    refute_empty row.fetch("evidence")
    row.fetch("evidence").clear
    error = assert_raises(RuntimeError) { AssuranceGateMatrix.verify!(broken, root: ROOT) }
    assert_match(/no evidence binding/, error.message)
  end
end
