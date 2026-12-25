require "minitest/autorun"
require_relative "gen03_fee"
require_relative "../lib/rails_formal/gen05"

class Gen05ProofTest < Minitest::Test
  def setup
    @g, @c = Gen03Fee.inputs
    @e = RailsFormal::Gen01.extract(source: File.binread(File.join(__dir__, "fixtures/gen03/fee_spec.rb")),
                                   path: "fee_spec.rb")
  end

  def proof(g = @g, c = @c, e = @e)
    RailsFormal::Gen05.prove(g, c, evidence: e)
  end

  def test_specialize_original_ids_and_check_concrete_type
    p = proof
    assert_equal "proved", p["status"], p["reason"]
    assert_empty p["axioms_by_theorem"].fetch("generalization_sound")
    assert_empty p["axioms"] - %w[propext Quot.sound Classical.choice]
    assert_equal @g["expectations"].map { |row| row["id"] }, p.fetch("source_ids")
    independent = <<~LEAN
      example : ∀ f : Int → Int, Candidate f → f 100 = 10 ∧ f 200 = 20 ∧ f 500 = 50 :=
        generalization_sound
    LEAN
    output, status = Open3.capture2e("lean", "--stdin", stdin_data: p["lean_source"] + independent)
    assert status.success?, output
    _, status = Open3.capture2e("lean", "--stdin", stdin_data: p["lean_source"] + independent.sub("= 50", "= 51"))
    refute status.success?
  end

  def test_reject_incomplete_changed_or_vacuous
    rows = @g.fetch("expectations")
    [[], rows.drop(1), rows + [rows.first], rows.map { |r| r.merge("positive" => false) },
     rows.map { |r| r.merge("expected" => 1) }].each do |change|
      refute_equal "proved", proof(@g.merge("expectations" => change))["status"]
    end
    raw = @c.slice(*RailsFormal::Gen03::CANDIDATE_KEYS)
    %w[pre body].zip([false, 42]).each do |key, val|
      changed = raw.merge(key => { "op" => "const", "value" => val })
      assert_equal "refuted", proof(@g, changed)["status"]
    end
    refute_equal "proved", proof(@g, @c.merge("payload_sha256" => "0" * 64))["status"]
  end
end
