# frozen_string_literal: true

require "json"
require "minitest/autorun"

class CloudflarePgAndLlvmEvidenceTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)

  def test_real_postgresql_14_verification_evidence_is_valid_and_complete
    path = File.join(ROOT, "rails_formal/evidence/cloudflare_postgresql_verification.json")
    assert File.file?(path), "missing PostgreSQL evidence: #{path}"
    ev = JSON.parse(File.read(path, encoding: "utf-8"))

    assert_equal "rails_formal_real_postgresql_verification", ev["kind"]
    assert_includes ev["postgresql_version"], "PostgreSQL 14"
    assert_equal true, ev["all_assertions_passed"]
    assert_equal true, ev.dig("transaction_matrix", "committed_present")
    assert_equal true, ev.dig("transaction_matrix", "rolled_back_absent")
    assert_equal true, ev.dig("transaction_matrix", "savepoint_outer_kept")
    assert_equal true, ev.dig("transaction_matrix", "savepoint_inner_rolled_back")
    assert_equal true, ev.dig("concurrent_toctou_replay", "buggy_unlocked", "budget_violated")
    assert_equal 21_000, ev.dig("concurrent_toctou_replay", "buggy_unlocked", "used_cents")
    assert_equal false, ev.dig("concurrent_toctou_replay", "fixed_for_update", "budget_violated")
    assert_equal 10_500, ev.dig("concurrent_toctou_replay", "fixed_for_update", "used_cents")
    assert_equal 1, ev.dig("sql_three_valued_logic", "paid_count")
    assert_equal 1, ev.dig("sql_three_valued_logic", "not_paid_count")
    assert_equal 3, ev.dig("sql_three_valued_logic", "count_star")
    assert_equal 2, ev.dig("sql_three_valued_logic", "count_non_null_amount")
    assert_equal 2, ev.dig("sql_three_valued_logic", "inner_join_count")
    assert_equal 3, ev.dig("sql_three_valued_logic", "left_join_count")
  end

  def test_real_clang_llvm_native_c_extension_evidence_is_valid_and_complete
    path = File.join(ROOT, "rails_formal/evidence/cloudflare_llvm_native_ext_verification.json")
    assert File.file?(path), "missing LLVM native ext evidence: #{path}"
    ev = JSON.parse(File.read(path, encoding: "utf-8"))

    assert_equal "rails_formal_llvm_native_ext_verification", ev["kind"]
    assert_includes ev["clang_version"], "clang version 14"
    assert_equal true, ev["all_assertions_passed"]
    assert_equal true, ev.dig("artifacts", "loaded_binary_identity_matched")
    assert ev.dig("artifacts", "llvm_ir_bytes").to_i > 1000
    assert_includes ev.dig("llvm_ir_analysis", "ruby_c_api_calls"), "rb_raise"
    assert_equal true, ev.dig("llvm_ir_analysis", "has_64bit_sdiv")
    assert_equal 10_500, ev.dig("runtime_probes", "normal_10000_500bps")
    assert_equal "ArgumentError:negative_billing_input", ev.dig("runtime_probes", "negative_input_exception")
    assert_equal "RangeError:billing_overflow_bound", ev.dig("runtime_probes", "overflow_bound_exception")
  end
end
