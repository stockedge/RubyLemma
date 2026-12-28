require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/yarv_spec_bridge"
require_relative "../lib/rails_formal/yarv_matcher_bridge"

class SelectConditionYarvMatcherBridgeTest < Minitest::Test
  include RSpec::Matchers
  B = RailsFormal::YarvMatcherBridge

  SOURCE = <<~RUBY
    RSpec::Matchers.define :select_condition do |index, limit|
      match { |actual| [actual < limit, actual == limit, actual > limit][index] }
    end
  RUBY

  def test_neq_quantifier
    source = <<~RUBY
      RSpec::Matchers.define :same_pair do |other|
        match { |actual| [actual,other].none? { _1 != other } }
      end
      RSpec.describe "agreement" do
        it do
          expect(7).to same_pair(7)
          expect(8).not_to same_pair(7)
        end
      end
    RUBY
    Dir.mktmpdir do |dir|
      result = RailsFormal::YarvSpecBridge.analyze(source:source,dir:dir,
        candidates:{"same_pair"=>"actual == other"})
      assert_equal "proved",result["status"],result.inspect[0,600]
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      wrong_kind = proof.sub(/exact runRawScan_decode .*$/) { |line| line.sub(".noneTrue",".anyTrue") }
      refute_equal proof,wrong_kind
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_scan.lean",wrong_kind)["status"]
      bad = proof.sub(/^def rawBlock : List ArrayInsn := .*$/) { |line| line.sub('"==" 16 1 "!="','"==" 16 0 "!="') }
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_neq.lean",bad)["status"]
    end
  end

  def test_implicit_quantifier_capture
    ["it","_1"].each do |item|
      source = <<~RUBY
        RSpec::Matchers.define :within_pair do |limit|
          match { |actual| [actual,limit].all? { #{item} <= limit } }
        end
        RSpec.describe "upper bound" do
          it do
            expect(7).to within_pair(7)
            expect(8).not_to within_pair(7)
          end
        end
      RUBY
      mod = Module.new.extend(RSpec::Matchers::DSL)
      mod.module_eval(source.split("RSpec.describe").first.sub("RSpec::Matchers.define","define"))
      host = Object.new.extend(mod)
      [-2**72,0,2**72].each do |limit|
        [-1,0,1].each do |delta|
          assert_equal delta <= 0,host.within_pair(limit).matches?(limit+delta)
        end
      end
      Dir.mktmpdir do |dir|
        result = RailsFormal::YarvSpecBridge.analyze(source:source,dir:dir,
          candidates:{"within_pair"=>"actual <= limit"})
        assert_equal "proved",result["status"],result.inspect[0,500]
      end
    end
  end

  def test_quantifier_rhs_capture
    source = <<~RUBY
      RSpec::Matchers.define :above_floor do |floor|
        match { |actual| [actual,floor].all? { |v| floor-1 < v } }
      end
      RSpec.describe "floor" do
        it do
          expect(4).not_to above_floor(5)
          expect(5).to above_floor(5)
        end
      end
    RUBY
    mod = Module.new.extend(RSpec::Matchers::DSL)
    mod.module_eval(source.split("RSpec.describe").first.sub("RSpec::Matchers.define","define"))
    host = Object.new.extend(mod)
    [-2**72,0,5,2**72].each do |floor|
      [-1,0,1].each do |offset|
        assert_equal offset >= 0,host.above_floor(floor).matches?(floor+offset)
      end
    end
    Dir.mktmpdir do |dir|
      result = RailsFormal::YarvSpecBridge.analyze(source:source,dir:dir,
        candidates:{"above_floor"=>"floor-1 < actual && floor-1 < floor"})
      assert_equal "proved",result["status"],result.inspect[0,500]
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      assert_includes proof,"theorem rawProgram_agrees"
      reversed = proof.sub(/def integerItems .*?theorem rawProgram_agrees/m) do |definition|
        definition.sub(".filterMap",".reverse.filterMap")
      end
      refute_equal proof,reversed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"reverse_items.lean",reversed)["status"]
    end
  end

  def test_quantifier_unary_minus
    source = <<~RUBY
      RSpec::Matchers.define :negated_pair do |other|
        match { |actual| [actual,other].all? { |v| -(v+1) < -other+2 } }
      end
      RSpec.describe "negation" do
        it do
          expect(5).not_to negated_pair(8)
          expect(6).to negated_pair(8)
        end
      end
    RUBY
    mod = Module.new.extend(RSpec::Matchers::DSL)
    mod.module_eval(source.split("RSpec.describe").first.sub("RSpec::Matchers.define","define"))
    host = Object.new.extend(mod)
    [-(2**80),-1,0,8,2**80].each do |other|
      (-4..1).each do |offset|
        assert_equal offset >= -2,host.negated_pair(other).matches?(other+offset)
      end
    end
    importer = RailsFormal::CrubyYarvImporter
    call = [:opt_send_without_block,{mid: :-@,flag:16,orig_argc:0}]
    [{flag:0},{mid: :+@},{extra:1}].each do |change|
      assert_raises(importer::UnsupportedInstructionError) do
        importer.comparison_operand([call.first,call.last.merge(change)],1,1,[{"element"=>true}])
      end
    end
    [[],[1]].each do |stack|
      bad = stack.empty? ? call : [call.first,call.last.merge(orig_argc:1)]
      assert_raises(importer::UnsupportedInstructionError) { importer.comparison_operand(bad,1,1,stack) }
    end
    Dir.mktmpdir do |dir|
      candidate = "0-(actual+1) < (0-other)+2 && 0-(other+1) < (0-other)+2"
      result = RailsFormal::YarvSpecBridge.analyze(source:source,dir:dir,candidates:{"negated_pair"=>candidate})
      assert_equal "proved",result["status"],result.inspect[0,500]
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      forged = proof.sub(/^def rawBlock : List ArrayInsn := .*$/) { |line| line.sub('"-@" 16 0','"-@" 16 1') }
      refute_equal proof,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"arity.lean",forged)["status"]
    end
  end

  def test_quantifier_arithmetic_generalization
    source = <<~RUBY
      RSpec::Matchers.define :scaled_pair do |other|
        match { |actual| [actual,other].all? { |v| (v+1)*2 > other-3 } }
      end
      RSpec.describe "scaling" do
        it do
          expect(0).not_to scaled_pair(8)
          expect(9).to scaled_pair(8)
        end
      end
    RUBY
    Dir.mktmpdir do |dir|
      candidate = "(actual+1)*2 > other-3 && (other+1)*2 > other-3"
      result = RailsFormal::YarvSpecBridge.analyze(source:source,dir:dir,candidates:{"scaled_pair"=>candidate})
      assert_equal "proved",result["status"],result.inspect
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      assert_includes proof,"theorem rawComparison_agrees"
      assert_includes proof,"theorem rawScan_agrees"
      forged = proof.sub(/^def rawBlock : List ArrayInsn := .*$/) { |line| line.sub('"opt_minus" "-"','"opt_plus" "+"') }
      refute_equal proof,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"changed.lean",forged)["status"]
    end
  end

  def test_quantifier_literal_generalization
    source = <<~RUBY
      RSpec::Matchers.define :both_positive do |other|
        match { |actual| [actual,other].all? { |v| v > 0 } }
      end
      RSpec.describe "comparison" do
        it do
          expect(0).not_to both_positive(8)
          expect(9).to both_positive(8)
        end
      end
    RUBY
    Dir.mktmpdir do |dir|
      candidate = "actual > 0 && other > 0"
      result = RailsFormal::YarvSpecBridge.analyze(source:source,dir:dir,candidates:{"both_positive"=>candidate})
      assert_equal "proved",result["status"],result.inspect
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      forged = proof.sub(/^def rawBlock : List ArrayInsn := .*$/) { |line| line.sub(".putZero",".putOne") }
      refute_equal proof,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"changed.lean",forged)["status"]
    end
  end

  def test_quantifier_comparison_capture
    definition = <<~RUBY
      RSpec::Matchers.define :either_below do |limit,other|
        match { |actual| [actual,other].any? { |value| value < limit } }
      end
    RUBY
    mod = Module.new.extend(RSpec::Matchers::DSL)
    mod.module_eval(definition.sub("RSpec::Matchers.define","define"))
    host = Object.new.extend(mod)
    assert host.either_below(3,2).matches?(5)
    refute host.either_below(3,3).matches?(5)
    source = definition + <<~RUBY
      RSpec.describe "comparison" do
        it do
          expect(5).to either_below(3,2)
          expect(5).not_to either_below(3,3)
        end
      end
    RUBY
    Dir.mktmpdir do |dir|
      candidate = "actual < limit || other < limit"
      result = RailsFormal::YarvSpecBridge.analyze(source:source,dir:dir,candidates:{"either_below"=>candidate})
      assert_equal "proved",result["status"],result.inspect
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      {".getlocal 2 4"=>".getlocal 2 3",'.compare "opt_lt"'=>'.compare "opt_le"',
       '.blockSend "any?" 0 0'=>'.blockSend "any?" 0 1'}.each do |from,replacement|
        forged = proof.sub(from,replacement)
        refute_equal proof,forged
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"changed.lean",forged)["status"]
      end
    end
  end

  def test_quantifier_exactly_one_even_with_reversed_bounds
    source = <<~RUBY
      RSpec::Matchers.define :bounds do |lo,hi|
        match { |actual| [lo <= actual,actual <= hi].one? }
      end
      RSpec.describe "bounds" do
        it do
          expect(9).to bounds(4,8)
          expect(6).not_to bounds(8,4)
        end
      end
    RUBY
    Dir.mktmpdir do |dir|
      candidate = "(lo <= actual && actual > hi) || (lo > actual && actual <= hi)"
      result = RailsFormal::YarvSpecBridge.analyze(source:source,dir:dir,candidates:{"bounds"=>candidate})
      assert_equal "proved",result["status"],result.inspect
    end
  end

  def test_quantified_bounds_require_both_conditions
    definition = <<~RUBY
      RSpec::Matchers.define :in_bounds do |lo,hi|
        match { |actual| [lo <= actual,actual <= hi].all? }
      end
    RUBY
    mod = Module.new.extend(RSpec::Matchers::DSL)
    mod.module_eval(definition.sub("RSpec::Matchers.define","define"))
    host = Object.new.extend(mod)
    [3,4,8,9].each { |n| assert_equal n.between?(4,8),host.in_bounds(4,8).matches?(n) }
    source = definition + <<~RUBY
      RSpec.describe "bounds" do
        it do
          expect(4).to in_bounds(4,8)
          expect(9).not_to in_bounds(4,8)
        end
      end
    RUBY
    {"lo <= actual && actual <= hi"=>"proved","actual <= hi"=>"unknown"}.each do |candidate,status|
      Dir.mktmpdir do |dir|
        result = RailsFormal::YarvSpecBridge.analyze(source:source,dir:dir,candidates:{"in_bounds"=>candidate})
        assert_equal status,result["status"],result.inspect
      end
    end
  end

  def test_generalized_array_predicate
    source = <<~RUBY
      RSpec::Matchers.define :below_limit do |limit|
        match { |actual| [actual < limit, actual == limit][0] }
      end
      RSpec.describe "bounds" do
        it "compares" do
          expect(1).to below_limit(3)
          expect(4).not_to below_limit(3)
        end
      end
    RUBY
    Dir.mktmpdir do |dir|
      result = RailsFormal::YarvSpecBridge.analyze(source:source,dir:dir,candidates:{"below_limit"=>"actual < limit"})
      assert_equal "proved", result["status"], result.inspect
    end
  end

  def test_negation_and_exception_are_distinct
    definition = SOURCE.sub(/^end$/, "  match_when_negated { |actual| [actual, limit].length }\nend")
    source = definition + <<~RUBY
      RSpec.describe "selection" do
        it "checks both blocks" do
          expect(9).to select_condition(0, 10)
          expect(9).not_to select_condition(0, 10)
        end
      end
    RUBY
    Dir.mktmpdir do |dir|
      result = RailsFormal::YarvSpecBridge.analyze(source:source,dir:dir)
      assert_equal "proved", result["status"], result.inspect
    end
    overflow = source.sub(definition,SOURCE).sub("expect(9).not_to select_condition(0,", "expect(9).not_to select_condition(#{1 << 100},")
    Dir.mktmpdir do |dir|
      result = RailsFormal::YarvSpecBridge.analyze(source:overflow,dir:dir)
      assert_equal "unknown", result["status"]
    end
  end

  def test_expect_block_range_error_matches_real_rspec_and_bridge
    huge = 1 << 100
    expect { expect(10).to @host.select_condition(huge, 10) }.to raise_error(RangeError)
    assert_raises(RSpec::Expectations::ExpectationNotMetError) do
      expect { expect(10).to @host.select_condition(huge, 10) }.to raise_error(ZeroDivisionError)
    end

    [[huge, RangeError, true], [huge, ZeroDivisionError, false], [4, RangeError, false]].each do |index, error, should_prove|
      source = SOURCE + <<~RUBY
        RSpec.describe "range error" do
          it "checks the raised error" do
            expect { expect(10).to select_condition(#{index}, 10) }.to raise_error(#{error})
          end
        end
      RUBY

      Dir.mktmpdir do |dir|
        result = RailsFormal::YarvSpecBridge.analyze(source: source, dir: dir)
        if should_prove
          assert_equal "proved", result["status"], result.inspect
        else
          assert_equal "unknown", result["status"], result.inspect
        end
      end
    end
  end

  def test_generalized_source_candidates_and_unobserved_mutation
    spec = <<~RUBY
      RSpec.describe "generalized selection" do
        it "handles normal rows" do
          expect(9).to select_condition(0, 10)
          expect(10).to select_condition(1, 10)
          expect(11).to select_condition(2, 10)
          expect(9).not_to select_condition(2, 10)
        end

        it "raises RangeError for a huge index" do
          expect { expect(10).to select_condition(#{1 << 100}, 10) }.to raise_error(RangeError)
        end
      end
    RUBY

    candidate = "[actual < limit, actual == limit, actual > limit][index + 0]"
    # The mutant differs at an unobserved row: actual == limit, index == 2.
    refute @host.select_condition(2, 10).matches?(10)
    assert [10 < 10, 10 == 10, 10 >= 10][2]
    cases = [
      [SOURCE, "proved"],
      [SOURCE.sub("actual > limit", "actual >= limit"), "unknown"]
    ]

    cases.each do |definition, status|
      Dir.mktmpdir do |dir|
        result = RailsFormal::YarvSpecBridge.analyze(
          source: definition + spec,
          dir: dir,
          candidates: { "select_condition" => candidate }
        )
        assert_equal status, result["status"], result.inspect
      end
    end
  end

  def setup

    mod = Module.new.extend(RSpec::Matchers::DSL)
    mod.module_eval(SOURCE.sub("RSpec::Matchers.define", "define"))
    @host = Object.new.extend(mod)
  end

  def test_membership_generalization_rejects_candidate_missing_second_value
    definition = <<~RUBY
      RSpec::Matchers.define :one_of_pair do |lo,hi|
        match { |actual| [lo,hi].include?(actual) }
      end
    RUBY
    mod = Module.new.extend(RSpec::Matchers::DSL)
    mod.module_eval(definition.sub("RSpec::Matchers.define","define"))
    host = Object.new.extend(mod)
    assert host.one_of_pair(4,8).matches?(8)
    refute host.one_of_pair(4,8).matches?(9)
    source = definition + <<~RUBY
      RSpec.describe "pair" do
        it do
          expect(4).to one_of_pair(4,8)
          expect(9).not_to one_of_pair(4,8)
        end
      end
    RUBY
    Dir.mktmpdir do |dir|
      proof = ->(expr) { RailsFormal::YarvSpecBridge.analyze(source:source,dir:dir,candidates:{"one_of_pair"=>expr}) }
      valid = proof.call("(lo == actual) || (hi == actual)")
      assert_equal "proved",valid["status"],valid.inspect
      assert_equal "unknown",proof.call("lo == actual")["status"]
    end
  end

  def test_empty_predicate_generalizes_for_all_integer_arguments
    definition = SOURCE.sub("[actual < limit, actual == limit, actual > limit][index]",
                            "[actual,limit,index].empty?")
    source = definition + <<~RUBY
      RSpec.describe "array predicate" do
        it do
          expect(1).not_to select_condition(0,2)
          expect(-3).not_to select_condition(8,0)
        end
      end
    RUBY
    Dir.mktmpdir do |dir|
      result = RailsFormal::YarvSpecBridge.analyze(source:source,dir:dir,candidates:{"select_condition"=>"false"})
      assert_equal "proved",result["status"],result.inspect
      wrong = RailsFormal::YarvSpecBridge.analyze(source:source,dir:dir,candidates:{"select_condition"=>"actual == 0"})
      refute_equal "proved",wrong["status"]
    end
  end

  def test_empty_predicate_uses_boolean_result_in_a_custom_matcher
    source = SOURCE.sub("[actual < limit, actual == limit, actual > limit][index]",
                        "[actual,limit,index].empty?")
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.inspect
      assert result["array_matcher"]
      refute result["array_index"]
    end
  end

  def test_array_matcher
    Dir.mktmpdir do |dir|
      result = B.analyze(source: SOURCE, dir: dir)
      assert_equal "proved", result["status"], result.inspect
      assert result["array_matcher"]
    end
  end
  def test_positive_and_negative_indexes_match_real_rspec
    limit = 10
    expectations = {
      0 => { 9 => true, 10 => false, 11 => false },
      1 => { 9 => false, 10 => true, 11 => false },
      2 => { 9 => false, 10 => false, 11 => true },
      -1 => { 9 => false, 10 => false, 11 => true },
      -2 => { 9 => false, 10 => true, 11 => false },
      -3 => { 9 => true, 10 => false, 11 => false }
    }

    expectations.each do |index, rows|
      rows.each do |actual, should_match|
        matcher = @host.select_condition(index, limit)
        assert_equal should_match, matcher.matches?(actual),
                     "matches? index=#{index}, actual=#{actual}"
        should_match ? expect(actual).to(matcher) : expect(actual).not_to(matcher)
      end
    end
  end

  def test_out_of_range_index_returns_nil_and_is_falsey
    limit = 10
    [3, 4, 100, -4, -5, -100].each do |index|
      [9, 10, 11].each do |actual|
        matcher = @host.select_condition(index, limit)
        refute matcher.matches?(actual),
               "expected out-of-range index #{index} to be falsey for actual=#{actual}"
        expect(actual).not_to matcher
      end
    end
  end

  def test_nil_index_and_nil_operands_match_real_rspec_errors
    assert_raises(TypeError) { @host.select_condition(nil, 10).matches?(10) }
    assert_raises(TypeError) { expect(10).not_to @host.select_condition(nil, 10) }

    [0, 1, 2, -1].each do |index|
      assert_raises(NoMethodError) { @host.select_condition(index, 10).matches?(nil) }
      assert_raises(NoMethodError) { expect(nil).not_to @host.select_condition(index, 10) }
      assert_raises(ArgumentError) { @host.select_condition(index, nil).matches?(10) }
      assert_raises(ArgumentError) { expect(10).not_to @host.select_condition(index, nil) }
    end
  end

  def test_huge_index_raises_range_error
    huge = 1 << 100

    assert_raises(RangeError) { @host.select_condition(huge, 10).matches?(10) }
    assert_raises(RangeError) { expect(10).not_to @host.select_condition(huge, 10) }
    assert_raises(RangeError) { @host.select_condition(-huge, 10).matches?(10) }
    assert_raises(RangeError) { expect(10).not_to @host.select_condition(-huge, 10) }
  end

  def test_unsupported_side_effects_remain_inert_during_analysis
    Dir.mktmpdir do |dir|
      marker = File.join(dir, "side_effect_ran")
      source = <<~RUBY
        RSpec::Matchers.define :select_condition do |index, limit|
          match do |actual|
            File.write(#{marker.inspect}, "executed")
            [actual < limit, actual == limit, actual > limit][index]
          end
        end
      RUBY

      B.analyze(source: source, dir: dir)
      refute File.exist?(marker), "analyze evaluated matcher source and ran File.write"

      B.analyze(source: source, dir: dir, outcomes: true)
      refute File.exist?(marker), "analyze(outcomes: true) evaluated matcher source and ran File.write"
    end
  end
end
