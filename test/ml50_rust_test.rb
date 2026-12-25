# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50/profile_evidence"

class ML50RustTest < Minitest::Test
  def report
    JSON.parse(File.read(File.expand_path("../audit/ml50-rust-119.json", __dir__)))
  end

  def test_boundary_witnesses
    d = report
    ML50::ProfileEvidence.validate_domain!(d, 119)
    cases = d.fetch("inputs").zip(d.fetch("expected")).to_h
    assert_equal "Err(1) 7 7", cases.fetch([nil, 65535])
    assert_equal "Err(2) 7 7", cases.fetch([0, 65535])
    assert_equal "Ok(65535) 65535 65535", cases.fetch([1, 65528])
    assert_equal "Err(4) panic 0", cases.fetch([1, 65529])
    assert_equal "Err(3) panic 7", cases.fetch([256, 256])
    assert_equal "Err(3) panic 8", cases.fetch([65535, 65535])
  end

  def test_reject_consistent_but_incorrect_panic_result
    d = report
    i = d["inputs"].index([1, 65529])
    [d["expected"], *d["observations"].values].each { |lane| lane[i] = "Err(4) 0 0" }
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(d, 119) }
  end

  def test_reject_incomplete_compile_checks
    d = report
    d["log"].reject! { |e| e["diagnostic"] == "error[E0382]" }
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(d, 119) }
  end

  def test_reject_wrong_mutants_mode_changes_and_forged_run_outputs
    [
      ->(r) { r["mutants"].first["actual"] = "bad" },
      ->(r) { r["mutants"].last["input"] = [nil, 65535] },
      ->(r) { r["mutants"].reverse! },
      ->(r) { r["inputs"].reverse! },
      ->(r) { r["ir"]["constants"].clear },
      ->(r) { r["rejected"]["E0308"] = "0" * 64 },
      ->(r) { r["log"][2]["exit"] = 0 },
      ->(r) { r["log"][7]["argv"].delete("-Funsafe-code") },
      ->(r) { r["log"][9]["argv"] = r["log"][7]["argv"] },
      ->(r) { r["log"][8]["stdout"] = r["log"][10]["stdout"] },
      ->(r) { r["log"][78]["stdout"] = "0" * 64 }
    ].each do |mutate|
      candidate = report
      mutate.call(candidate)
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(candidate, 119) }
    end
  end
end
