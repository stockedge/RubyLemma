require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/yarv_spec_bridge"

class YarvGeneralizationTest < Minitest::Test
  B = RailsFormal::YarvSpecBridge
  SOURCE = <<~SPEC
    RSpec::Matchers.define(:above) { |n| match { |x| x > n } }
    RSpec::Matchers.define(:positive_int) { match { |x| x > 0 } }
    RSpec.describe "thresholds" do
      it "compares" do
        expect(2).to above(1)
        expect(0).not_to positive_int
        expect(4).to positive_int
      end
    end
  SPEC
  LAWS = {"above"=>"x > n","positive_int"=>"x + 3 > 3"}.freeze

  def test_joint_division_outcomes
    source = <<~SPEC
      RSpec::Matchers.define :quotient_above do |divisor, limit|
        match do |actual|
          divisor != 0 && actual / divisor > limit
        end
        match_when_negated do |actual|
          q = actual / divisor
          q <= limit
        end
      end
      RSpec.describe "quotient" do
        it "checks both blocks" do
          expect(8).to quotient_above(2,3)
          expect(-5).not_to quotient_above(2,-3)
        end
      end
    SPEC
    negative = "quotient_above#match_when_negated"
    laws = {"quotient_above"=>"divisor != 0 && actual / divisor > limit",
            negative=>"actual / divisor <= limit"}
    Dir.mktmpdir do |dir|
      assert_equal "proved",B.analyze(source:source,dir:dir)["status"]
      result = B.analyze(source:source,dir:dir,candidates:laws)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      assert_equal 2,proof.scan("theorem verifiedOutcome").size
      assert_includes proof,"generalizes verifiedLaws"
      # Fits the observed negative example but masks the exception at zero.
      masked = laws.merge(negative=>"divisor != 0 && actual / divisor <= limit")
      assert_equal "unknown",B.analyze(source:source,dir:dir,candidates:masked)["status"]
      fault = source.sub("quotient_above(2,-3)","quotient_above(0,-3)")
      assert_equal "unknown",B.analyze(source:fault,dir:dir,candidates:laws)["status"]
      assert_equal "unknown",B.analyze(source:fault,dir:dir)["status"]
    end
  end

  def test_joint_generalization_and_no_stale_proof
    Dir.mktmpdir do |dir|
      r = B.analyze(source:SOURCE,dir:dir,candidates:LAWS)
      assert_equal "proved",r["status"],r.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"))
      assert_includes proof,"theorem generalizes (laws : JointLaws)"
      assert_includes proof,"generalizes verifiedLaws"
      assert_includes proof,"Matcher1.consequence laws.2 inputs2 true"
      # Both 0 and 4 agree with x > 1, but 1 distinguishes it from x > 0.
      overfit = B.analyze(source:SOURCE,dir:dir,candidates:LAWS.merge("positive_int"=>"x > 1"))
      assert_equal "unknown",overfit["status"]
      refute_equal r.dig("certificate","sha256"),overfit.dig("certificate","sha256")
      changed = B.analyze(source:SOURCE.sub("expect(4)","expect(-1)"),dir:dir,candidates:LAWS)
      assert_equal "unknown",changed["status"]
    end
  end

  def test_literal_arguments_are_bound_to_the_original_call
    source = <<~SPEC
      RSpec::Matchers.define(:above) { |n| match { |x| x > n } }
      RSpec::Matchers.define(:positive_int) { match { |x| x > 0 } }
      RSpec.describe "literal calls" do
        it "checks order" do
          expect(15).to above(4); expect(-6).not_to above(-2)
          expect(0).not_to positive_int
          expect(123456789012345678901234567890).to positive_int
        end
      end
    SPEC
    Dir.mktmpdir do |dir|
      laws = {"above"=>"x > n","positive_int"=>"x > 0"}
      result = B.analyze(source:source,dir:dir,candidates:laws)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      assert_equal %w[Bound0 Bound1 Bound2 Bound3],result["expectations"].map { |r| r["input_namespace"] }
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      [["[(4), (15)]","[(4), (16)]"],["[(4), (15)]","[(3), (15)]"],
       ["def inputs : List Int := [(0)]","def inputs : List Int := []"]].each_with_index do |(from,to),i|
        changed = proof.sub(from,to)
        refute_equal proof,changed
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"literal#{i}.lean",changed)["status"]
      end
    end
  end

  def test_modulo_laws_and_constructor_errors
    source = <<~SPEC
      RSpec::Matchers.define :remainder_is do |divisor, result|
        match { |x| x % divisor == result }
      end
      RSpec.describe "integer modulo" do
        it "uses the divisor sign" do
          expect(-7).to remainder_is(3, 2)
          expect(7).to remainder_is(-3, -2)
          expect { remainder_is(0,0).matches?(4) }.to raise_error(ZeroDivisionError)
        end
      end
      class AboveRemainder
        def initialize(n,d)
          @limit = n % d
        end
        def matches?(x)
          x > @limit
        end
      end
      RSpec.describe "modulo" do
        it "uses constructor remainder" do
          expect(4).to AboveRemainder.new(-7,3)
          expect { AboveRemainder.new(4,0) }.to raise_error(ZeroDivisionError)
        end
      end
    SPEC
    laws = {"remainder_is"=>"x % divisor == result","AboveRemainder"=>"x > n % d"}
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir,candidates:laws,constructor_outcomes:true)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      wrong = laws.merge("remainder_is"=>"x / divisor == result")
      assert_equal "unknown",B.analyze(source:source,dir:dir,candidates:wrong,constructor_outcomes:true)["status"]
    end
  end

  def test_single_matcher
    source = SOURCE.lines.reject { |line| line.include?("above") }.join
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir,candidates:{"positive_int"=>"x > 0"})
      assert_equal "proved",result["status"],result.inspect
    end
  end

  def test_rejects_incomplete_or_executable_proposals
    Dir.mktmpdir do |dir|
      [false,{},LAWS.except("above"),LAWS.merge("other"=>"true"),
       LAWS.merge("above"=>"eval('raise')"),LAWS.merge("above"=>"x > y"),
       LAWS.merge("above"=>"x + n"),LAWS.merge("above"=>"true; raise")].each do |candidate|
        assert_equal "unknown",B.analyze(source:SOURCE,dir:dir,candidates:candidate)["status"]
      end
      assert_empty Dir.children(dir)
    end
  end
end
