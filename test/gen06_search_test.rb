require "minitest/autorun"
require_relative "../lib/rails_formal/gen06"
require_relative "gen03_fee"

class Gen06SearchTest < Minitest::Test
  def test_recorded_fee_has_a_genuine_separating_witness
    group, candidate = Gen03Fee.inputs
    e = RailsFormal::Gen01.extract(source: File.binread(File.join(__dir__, "fixtures/gen03/fee_spec.rb")),
                                   path: "fee_spec.rb")
    proof = RailsFormal::Gen06.prove(group, candidate, evidence: e)
    assert_equal "proved", proof["status"], proof["reason"]
    witness = proof.fetch("witness")
    refute_includes [100, 200, 500], witness.fetch("input")
    assert_equal witness.fetch("input").div(10), witness.fetch("candidate_output")
    refute_equal witness.fetch("candidate_output"), witness.fetch("alternative_output")
    assert_equal [], proof["axioms_by_theorem"].fetch("candidate_exists")
    assert proof["axioms_by_theorem"].key?("strict_separation")
  end

  def test_bool_input_false_witness_and_negative_expectation
    source = "RSpec.describe X do; it { expect(X.f(true)).not_to eq(false) }; end"
    e = RailsFormal::Gen01.extract(source: source, path: "bool.rb")
    g = RailsFormal::Gen02.group(e)["groups"].first
    h = g.slice("target", "input_type", "output_type").merge(
      "pre" => { "op" => "const", "value" => true }, "body" => { "op" => "var", "name" => "x" },
      "id" => "identity", "evidence_ids" => [e["expectations"].first["id"]])
    proof = RailsFormal::Gen06.prove(g, h, evidence: e)
    assert_equal "proved", proof["status"], proof["reason"]
    assert_equal false, proof.dig("witness", "input")
  end

  def check(pre)
    source = "RSpec.describe X do; it { expect(X.f(0)).to eq(0) }; end"
    e = RailsFormal::Gen01.extract(source: source, path: "zero.rb")
    g = RailsFormal::Gen02.group(e)["groups"].first
    h = g.slice("target", "input_type", "output_type").merge(
      "pre" => pre, "body" => { "op" => "var", "name" => "x" },
      "id" => "identity", "evidence_ids" => [e["expectations"].first["id"]])
    RailsFormal::Gen06.prove(g, h, evidence: e)
  end

  def test_bounded_search_is_not_a_refutation
    x = { "op" => "var", "name" => "x" }
    zero = { "op" => "eq", "args" => [x, { "op" => "const", "value" => 0 }] }
    square = { "op" => "mul", "args" => [x, x] }
    other = { "op" => "eq", "args" => [square, { "op" => "const", "value" => 1369 }] }
    # Inputs ±37 satisfy the precondition but are not literal or adjacent probes.
    result = check("op" => "or", "args" => [zero, other])
    assert_includes %w[unknown proved], result["status"]
    enumerated = check(zero)
    assert_equal "refuted", enumerated["status"]
    assert_includes enumerated["lean_source"], "theorem no_fresh_input"
  end
end
