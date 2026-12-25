require "minitest/autorun"
require "open3"
require_relative "../lib/rails_formal/gen01"

class Gen01PropositionsTest < Minitest::Test
  def test_mixed_spec_never_silently_drops_implicit_or_generated_assertions
    ["it { is_expected.to eq(4) }", "it { X.f(2).should eq(4) }",
     "include_examples 'more checks'", "it { expect { X.update! }.to change(X, :count) }",
     "it { expect(X.f(2)).to eq(4) } if false",
     "context('later', skip: true) { it { expect(X.f(2)).to eq(4) } }"].each do |extra|
      src = "RSpec.describe X do; it { expect(X.f(1)).to eq(2) }; #{extra}; end"
      e = RailsFormal::Gen01.extract(source: src, path: "mixed.rb")
      assert_equal "partial", e["status"], extra
      assert_equal [[1]], e["expectations"].map { |r| r["input"] }
      refute_empty e["exclusions"]
    end
  end

  def test_unreachable_and_skipped_examples_are_not_observations
    source = <<~SPEC
      RSpec.describe X do
        it("a", skip: true) { expect(X.f(1)).to eq(0) }
        it { expect(X.f(2)).to eq(0) if false }
        it { expect(X.f(3)).to eq(0) }
      end
    SPEC
    e = RailsFormal::Gen01.extract(source: source, path: "conditional.rb")
    assert_equal [[3]], e["expectations"].map { |r| r["input"] }
    assert_equal 2, e["exclusions"].size
  end

  def test_compile_unseen_rows_and_negative_polarity
    source = "RSpec.describe X do; it { expect(X.f(-3)).to eq(9); expect(X.f(4)).not_to eq(9) }; end"
    rows = RailsFormal::Gen01.extract(source: source, path: "new.rb").fetch("expectations")
    lean = RailsFormal::Gen01.propositions(rows)
    assert_equal 2, rows.size
    out, status = Open3.capture2e("lean", "--stdin", stdin_data: lean + <<~LEAN)
      example : OriginalRSpec (fun x => x * x) := by unfold OriginalRSpec T_0 T_1; decide
      example : ¬ OriginalRSpec (fun _ => 9) := by unfold OriginalRSpec T_0 T_1; decide
    LEAN
    assert status.success?, out
    [[], rows * 2, [rows.first.merge("input" => ["x"])], rows + [rows.first.merge("target" => "Y.f")]].each do |bad|
      assert_raises(ArgumentError) { RailsFormal::Gen01.propositions(bad) }
    end
  end
end
