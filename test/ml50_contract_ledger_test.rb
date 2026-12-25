# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require_relative "../tools/ml50_contract_ledger"

class ML50ContractLedgerTest < Minitest::Test
  E = RailsFormal::ML50Evidence
  L = RailsFormal::ML50ContractLedger

  def test_ci_pins_are_checked_independently_of_mismatch_declarations
    plan = JSON.parse(File.read("ml50/ci_plan.json"))
    tools = plan.fetch("toolchains").select { |pin| %w[lean4 ruby].include?(pin.fetch("id")) }.map(&:dup)
    row = { "id" => "ML50.RUBY.M2S.C1", "language" => "ruby", "toolchains" => tools }
    ledger = { "criteria" => [row], "ci_version_mismatches" => [] }
    assert_empty E.release_toolchain_blockers(ledger, plan)
    ruby = tools.find { |tool| tool["id"] == "ruby" }
    ruby["pin_sha256"] = "0" * 64
    assert_match(/pin mismatch for ruby/, E.release_toolchain_blockers(ledger, plan).join)
    tools.delete(ruby)
    assert_match(/missing CI toolchain ruby/, E.release_toolchain_blockers(ledger, plan).join)
  end

  def test_complete_native_and_kernel_replay_proves_s2m_and_tests_m2s
    dir, ledger, report = L.build
    assert_equal ledger, E.ledger_file("#{dir}/ledger.json")
    assert_equal report, JSON.parse(File.read("#{dir}/report.json"))
    assert_empty report.fetch("ci_pin_blockers") if ENV["ML50_REQUIRE_CI_PINS"] == "1"
    assert report.fetch("ok"), report["blockers"].inspect
    assert_empty report.fetch("blockers")
    assert_equal 8, report.fetch("criterion_count")
    assert_equal({ "proved" => 4, "tested" => 4, "assumed" => 0, "unknown" => 0 },
                 report.fetch("status_counts"), report["blockers"].inspect)
    report.fetch("criteria").each do |row|
      lean_tcb = row.fetch("tcb").find { |entry| entry["id"] == "lean4" }
      if row.fetch("direction") == "source_to_model"
        assert_equal "proved", row.fetch("status")
        assert_equal "L4_kernel_proved", row.fetch("level")
        assert_empty row.fetch("blockers")
        assert_equal true, lean_tcb.fetch("kernel_checked")
        assert_equal %w[proof test], row.fetch("evidence").map { |item| item.fetch("kind") }.sort
        proof = row.fetch("evidence").find { |item| item.fetch("kind") == "proof" }
        assert_equal true, proof.fetch("kernel_verified")
        assert_equal "proved", proof.fetch("result")
        raw_criterion = ledger.fetch("criteria").find { |entry| entry["id"] == row["id"] }
        raw_proof = raw_criterion.fetch("evidence").find { |item| item.fetch("kind") == "proof" }
        assert_equal true, raw_proof.fetch("kernel_replayed")
        assert_equal "passed", raw_proof.fetch("result")
        assert_equal "ML50.IntegerImport", raw_proof.fetch("lean_module")
        assert_match(E::HASH_PATTERN, raw_proof.fetch("lean_type_sha256"))
        assert_equal ["propext"], raw_proof.fetch("axioms")
        refute_empty raw_proof.fetch("artifacts")
        test_item = row.fetch("evidence").find { |item| item.fetch("kind") == "test" }
        assert_equal true, test_item.fetch("replayed")
      else
        assert_equal "tested", row.fetch("status")
        assert_equal "L2_model_checked", row.fetch("level")
        assert_equal false, lean_tcb.fetch("kernel_checked")
        assert_equal %w[native_differential test], row.fetch("evidence").map { |item| item.fetch("kind") }.sort
        row.fetch("evidence").each { |item| assert item.fetch("replayed") }
      end
    end
  end

  def test_complete_native_replay_keeps_missing_proofs_visible
    incomplete = JSON.parse(File.read(L::CONTRACTS))
    incomplete.fetch("criteria").each_value do |contract|
      Array(contract["expected_theorems"]).each do |theorem|
        theorem.delete("lean_module")
        theorem.delete("lean_type_sha256")
      end
    end
    dir, ledger, report = L.build(contracts: incomplete)
    assert_equal ledger, E.ledger_file("#{dir}/ledger.json")
    assert_equal report, JSON.parse(File.read("#{dir}/report.json"))
    assert_empty report.fetch("ci_pin_blockers") if ENV["ML50_REQUIRE_CI_PINS"] == "1"
    assert_equal 8, report.fetch("criterion_count")
    assert_equal({ "proved" => 0, "tested" => 4, "assumed" => 0, "unknown" => 4 },
                 report.fetch("status_counts"), report["blockers"].inspect)
    refute report.fetch("ok")
    assert_equal 4, report.fetch("blockers").size
    report.fetch("criteria").each do |row|
      lean_tcb = row.fetch("tcb").find { |entry| entry["id"] == "lean4" }
      assert_equal false, lean_tcb.fetch("kernel_checked")
      if row.fetch("direction") == "source_to_model"
        assert_equal "unknown", row.fetch("status")
        assert_match(/missing required proof evidence/, row.fetch("blockers").join)
        assert_equal ["test"], row.fetch("evidence").map { |item| item.fetch("kind") }
      else
        assert_equal "tested", row.fetch("status")
        assert_equal %w[native_differential test], row.fetch("evidence").map { |item| item.fetch("kind") }.sort
      end
      row.fetch("evidence").each { |item| assert item.fetch("replayed") }
    end
  end

  def test_proof_verification_fails_closed_on_mismatched_theorem_or_axioms
    contracts = JSON.parse(File.read(L::CONTRACTS))
    contract = JSON.parse(JSON.generate(contracts.fetch("criteria").fetch("ML50.RUBY.S2M.C1")))
    base = contract.slice("language", "direction", "property").merge("commit" => "a" * 40)
    lean_version = JSON.parse(File.read("ml50/ci_plan.json"))
                       .fetch("toolchains").find { |tool| tool["id"] == "lean4" }.fetch("version")
    Dir.mktmpdir("ml50-proof-neg") do |dir|
      bad_type = JSON.parse(JSON.generate(contract))
      bad_type.fetch("expected_theorems").first["lean_type_sha256"] = "0" * 64
      error = assert_raises(RailsFormal::ML50Kernel::Failure) do
        L.proof_evidence("ML50.RUBY.S2M.C1", bad_type, dir, base, lean_version)
      end
      assert_match(/unexpected Lean type/, error.message)

      bad_axioms = JSON.parse(JSON.generate(contract))
      bad_axioms.fetch("expected_theorems").first["axioms"] = %w[propext sorryAx]
      error = assert_raises(RailsFormal::ML50Kernel::Failure) do
        L.proof_evidence("ML50.RUBY.S2M.C1", bad_axioms, dir, base, lean_version)
      end
      assert_match(/axiom closure mismatch/, error.message)
    end
  end
end
