# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "tmpdir"

class Rf33ClosureTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  SOURCE = File.join(ROOT, "Rails/VerificationPortfolio.lean")
  CONTRACT = <<~LEAN
    open Rails.VerificationPortfolio
    example (plans : List PropertyPlan) (records : List TypedEvidence)
        (passed : strictClosurePassed plans records = true) :
        plans ≠ [] ∧ (plans.map (·.id)).Nodup ∧
          ∀ p ∈ plans, ∀ m ∈ p.requiredMethods, ∃ e ∈ records,
            e.methodKind = m ∧ e.propertyId = p.id ∧ e.specHash = p.specHash ∧
            e.subjectHash = p.subjectHash ∧ e.artifactHash = e.actualArtifactHash ∧
            e.result = .passed ∧ metricsValidFor m e.metrics = true :=
      strict_closure_evidence_soundness plans records passed
    #print axioms Rails.VerificationPortfolio.strict_closure_evidence_soundness
  LEAN

  def check(source)
    Dir.mktmpdir do |dir|
      path = File.join(dir, "Closure.lean")
      File.binwrite(path, source)
      Open3.capture2e("lake", "env", "lean", path, chdir: ROOT)
    end
  end

  def test_exact_closure_conclusion_and_axioms
    out, status = check(File.read(SOURCE, encoding: "UTF-8") + "\n" + CONTRACT)
    assert status.success?, out
    refute_includes out, "sorry"
    line = out.split("'Rails.VerificationPortfolio.strict_closure_evidence_soundness'", 2).last
    assert_includes out, "'Rails.VerificationPortfolio.strict_closure_evidence_soundness'"
    return if line.include?("does not depend on any axioms")

    axioms = line[/depends on axioms: \[([^\]]*)\]/, 1]
    refute_nil axioms, out
    assert_empty axioms.split(",").map(&:strip) - %w[propext Classical.choice Quot.sound]
  end

  def test_closure_metrics_are_proved_even_if_the_validator_is_edited
    source = File.read(SOURCE, encoding: "UTF-8")
    name = "Rails.VerificationPortfolio.strict_closure_metric_witness"
    out, status = check(source + "\n#print axioms #{name}\n")
    assert status.success?, out
    refute_includes out, "sorry"
    line = out.lines.find { |row| row.include?("'#{name}'") }
    refute_nil line, out
    unless line.include?("does not depend on any axioms")
      axioms = line[/depends on axioms: \[([^\]]*)\]/, 1]
      refute_nil axioms, out
      assert_empty axioms.split(",").map(&:strip) - %w[propext Classical.choice Quot.sound]
    end

    guards = {
      "normalTest" => ["runs > 0", "assertions > 0", "failures == 0", "errors == 0", "skips == 0", "nonTrivialCmd"],
      "pbt" => ["trials > 0", "accepted > 0", "failures == 0", "hasSeed"],
      "modelCheck" => ["statesExplored > 0", "completed", "modelHashBound"],
      "theoremProof" => ["axiomsClean", "kernelVerified", "statementBound"],
      "contractTest" => ["casesExecuted > 0", "failures == 0"],
      "differential" => ["casesExecuted > 0", "disagreements == 0"]
    }
    guards.each do |constructor, checks|
      expression = checks.join(" && ")
      assert_equal 1, source.scan(expression).size
      checks.each_index do |index|
        weakened = checks.dup
        weakened[index] = "true"
        out, status = check(source.sub(expression, weakened.join(" && ")))
        refute status.success?, "#{constructor}: #{checks[index]}"
        assert_includes out, "unsolved goals", out
        assert_match(/case \w+\.#{constructor}\b/, out)
      end
    end
  end

  def test_missing_bindings_actually_admit_wrong_evidence
    definitions = File.read(SOURCE, encoding: "UTF-8").split("/-- No silent promotion:").first
    base = <<~LEAN
      def p : PropertyPlan := ⟨"retry", "spec", "subject", [.normal_test], []⟩
      def good : TypedEvidence :=
        ⟨"retry", "spec", "subject", "a", "a", .normal_test, .passed, .normalTest 1 1 0 0 0 true⟩
      example : strictClosurePassed [p] [good] = true := by decide
    LEAN
    {
      "ev.methodKind == req" => "methodKind := .theorem",
      "ev.propertyId == prop.id" => 'propertyId := "other"',
      "ev.specHash == prop.specHash" => 'specHash := "other"',
      "ev.subjectHash == prop.subjectHash" => 'subjectHash := "other"',
      "ev.artifactHash == ev.actualArtifactHash" => 'actualArtifactHash := "other"',
      "ev.result == .passed" => "result := .not_run",
      "metricsValidFor req ev.metrics" => "metrics := .normalTest 0 0 0 0 0 true"
    }.each do |guard, change|
      clause = guard.start_with?("metricsValidFor") ? guard : "(#{guard})"
      assert_equal 1, definitions.scan(clause).size
      witness = base + "def bad : TypedEvidence := { good with #{change} }\n"
      decision = "example : strictClosurePassed [p] [bad] = "
      out, status = check(definitions + witness + decision + "false := by decide\nend Rails.VerificationPortfolio\n")
      assert status.success?, out
      mutant = definitions.sub(clause, "true")
      out, status = check(mutant + witness + decision + "true := by decide\nend Rails.VerificationPortfolio\n")
      assert status.success?, out
    end
  end
end
