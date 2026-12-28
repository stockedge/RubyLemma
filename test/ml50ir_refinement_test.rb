# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50ir/common"
require_relative "../lib/ml50ir/refinement"

class Ml50irRefinementTest < Minitest::Test
  ROOT = ML50IR::ROOT
  DIR = File.join(ROOT, "test", "fixtures", "ml50ir", "refinement")

  def setup
    @validator = ML50IR::RefinementValidator.new
  end

  def test_valid_ruby_and_c_artifacts_are_accepted_and_executed
    {
      "ruby_add_one.json" => "42",
      "ruby_clamp.json" => "10",
      "c_add_one.json" => "42"
    }.each do |file, expected|
      result = @validator.validate_file(File.join(DIR, file))
      assert_equal "accepted", result.fetch("status"), "#{file}: #{result.inspect}"
      assert_equal expected, result.fetch("runtime_stdout"), file
      refute_empty result.fetch("emit_sha256")
      refute_empty result.fetch("commands")
    end
  end

  def test_invalid_artifacts_are_rejected_with_explicit_reasons
    {
      "reject_c_option.json" => /nonrepresentable:c:option int/,
      "reject_missing_guard.json" => /missing_runtime_guard/,
      "reject_prop_erasure.json" => /prop_erasure_requires_guard/,
      "reject_stale_hash.json" => /source_hash_mismatch/,
      "reject_missing_theorem.json" => /missing_required_theorem/,
      "reject_unknown_theorem.json" => /theorem_not_found/,
      "reject_runtime_mismatch.json" => /runtime_observation_mismatch/,
      "reject_unsupported_target.json" => /unsupported_target/,
      "reject_argument_mismatch.json" => /arg_types_length_mismatch/
    }.each do |file, pattern|
      result = @validator.validate_file(File.join(DIR, file))
      assert_equal "rejected", result.fetch("status"), "#{file}: #{result.inspect}"
      assert(result.fetch("reasons").any? { |reason| reason.match?(pattern) },
             "#{file}: expected #{pattern.inspect}, got #{result.fetch('reasons').inspect}")
    end
  end

  def test_nonrepresentable_types_are_not_silently_encoded
    c_option = @validator.validate_file(File.join(DIR, "reject_c_option.json"))
    assert_includes c_option.fetch("reasons"), "nonrepresentable:c:option int"

    source = File.join(ROOT, "ML50IR", "Refinement.lean")
    assert_includes File.read(source, encoding: "UTF-8"), "theorem ruby_rejects_function"
  end

  def test_prop_erasure_without_runtime_guard_is_rejected
    result = @validator.validate_file(File.join(DIR, "reject_prop_erasure.json"))
    assert_equal "rejected", result.fetch("status")
    assert_includes result.fetch("reasons"), "prop_erasure_requires_guard"
  end

  def test_source_hash_binding_is_enforced
    result = @validator.validate_file(File.join(DIR, "reject_stale_hash.json"))
    assert_equal "rejected", result.fetch("status")
    assert(result.fetch("reasons").any? { |reason| reason.start_with?("source_hash_mismatch:") })
  end

  def test_forward_and_reverse_soundness_theorems_are_bound
    result = ML50IR.run(["lake", "env", "lean", "test/ml50ir_lean_check.lean"], timeout: 240, chdir: ROOT)
    assert result.success?, result.stderr
    assert_includes result.stdout, "ML50IR.Refinement.readback_compile"
    assert_includes result.stdout, "ML50IR.Refinement.compile_sound"
    assert_includes result.stdout, "ML50IR.Refinement.guarded_ok_implies_guards"
    refute_includes result.stdout, "sorryAx"
  end
end
