# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_policy"

class ML50PolicyTest < Minitest::Test
  def setup
    @check = ML50::PolicyCheck.new
  end

  def test_rejects_partial_reordered_and_noninteger_observations
    lines = ML50::PolicyCheck::INPUTS.map { |role, amount| JSON.generate([role, amount, 0, 0, 0, 0]) }
    assert_equal 5015, @check.decode(lines).size
    assert_raises(RuntimeError) { @check.decode([]) }
    assert_raises(RuntimeError) { @check.decode(lines.drop(1)) }
    assert_raises(RuntimeError) { @check.decode(lines.reverse) }
    lines[0] = "[-1,-1,0,0,0,0.0]"
    assert_raises(RuntimeError) { @check.decode(lines) }
  end

  def test_rejects_surviving_mutant_and_unrelated_mismatch
    good = [[1,500,1,53,1,553]]
    bad = [[1,500,1,53,0,0]]
    assert_empty @check.compare(good, good, mutant: false)
    assert_equal [[good.first, bad.first]], @check.compare(good, bad, mutant: true)
    assert_raises(RuntimeError) { @check.compare(good, good, mutant: true) }
    assert_raises(RuntimeError) { @check.compare(good, bad, mutant: false) }
    assert_raises(RuntimeError) { @check.compare(good, [[1,500,1,54,1,554]], mutant: true) }
  end

  def test_proof_audit_rejects_an_unapproved_axiom
    def @check.command(*, **)
      "'ML50.Policy.correct' depends on axioms: [sorryAx]\n"
    end
    error = assert_raises(RuntimeError) { @check.oracle }
    assert_match(/unverified proof/, error.message)
  end

  def test_version_contract_rejects_drift_and_adapter_substitution
    result = {
      "sdk_version" => "1.0.0", "schema_version" => "ml50.sdk-result/1",
      "adapter" => { "profile" => "ruby-subset/1", "origin" => "detection" },
      "response" => { "language" => "ruby", "protocol_version" => 1,
        "schema_version" => "ml50.ir/1", "adapter" => { "version" => "1.0.0", "id" => "ml50-ruby" },
        "program" => { "lowered" => { "schema_version" => "ml50.lir/1" } } }
    }
    ML50::FeeRoundtrip.verify_versions!(result, "ruby")
    { %w[sdk_version] => "2.0.0", %w[adapter origin] => "override",
      %w[response protocol_version] => 1.0, %w[response adapter version] => "2.0.0",
      %w[response program lowered schema_version] => "ml50.lir/2",
      %w[response adapter id] => "ml50-go", %w[adapter profile] => "ruby-subset/2" }.each do |path, value|
      altered = JSON.parse(JSON.generate(result))
      path[0...-1].reduce(altered) { |obj, key| obj.fetch(key) }[path.last] = value
      assert_raises(RuntimeError) { ML50::FeeRoundtrip.verify_versions!(altered, "ruby") }
    end
  end

  def test_missing_or_repeated_input_bindings_are_rejected
    sdk = ML50::FeeRoundtrip.new(Dir.pwd)
    assert_raises(RuntimeError) { sdk.harness("ruby", "bucket = 50\n") }
    duplicate = "bucket = 50\nbucket = 50\ndiscount = 2\n"
    assert_raises(RuntimeError) { sdk.harness("ruby", duplicate) }
  end

  def test_nested_go_functions_require_complete_syntax
    target = ML50::DecisionRoundtrip.new(ML50::PolicyCheck::ROOT, "go")
    nested = target.emitted.fetch(1)
    assert_equal 2, nested.scan("func() int64").size
    [
      nested.sub("}; return", "} return"),
      nested.sub(" { return", "\n{ return"),
      nested.sub("int64", "bool"),
      nested.delete_suffix("()"),
      "func() int64 { if { return 1 }; return 0 }()",
      "func() int64 { if role == 1 return 1; return 0 }()",
      "if role == 1 { 1 } else { 0 }"
    ].each do |invalid|
      assert_raises(ML50::AdapterSDK::UnsupportedSyntax, invalid) { target.parse(invalid) }
    end
  end

  def test_decision_projection_detects_different_approval_threshold
    target = ML50::DecisionRoundtrip.new(ML50::PolicyCheck::ROOT, "typescript")
    assert_includes target.emitted.fetch(2), "==="
    sample = [[1, 500, 1, 53, 1, 553]]
    target.verify_model!(sample)
    target.packets[2] = target.boundary_mutant
    assert_match(/IR mismatch/, assert_raises(RuntimeError) { target.verify_model!(sample) }.message)
    assert_raises(RuntimeError) { target.lean_term("kind" => "var", "name" => "other") }
    assert_raises(RuntimeError) { target.lean_term("kind" => "lit", "value" => "1") }
  end
end
