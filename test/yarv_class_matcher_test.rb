# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/yarv_spec_bridge"

class YarvClassMatcherTest < Minitest::Test
  B = RailsFormal::YarvSpecBridge
  SOURCE = <<~RUBY
    class OutsideBand
      def initialize(low, high)
        @upper = high
        @lower = low
      end
      def matches?(x)
        x < @lower || x > @upper
      end
      def does_not_match?(value)
        value > @lower && value < @upper
      end
      def failure_message
        "outside expected band"
      end
    end
    RSpec.describe "bands" do
      it "checks" do
        expect(9).to OutsideBand.new(2, 7)
        expect(3).not_to OutsideBand.new(2, 7)
      end
    end
  RUBY
  LAWS = {"OutsideBand"=>"x < low || x > high",
          "OutsideBand#match_when_negated"=>"value > low && value < high"}.freeze

  def test_eager_constructor_division
    source = <<~RUBY
      class AboveRatio
        def initialize(n, d)
          @threshold = n / d
        end
        def matches?(x)
          x > @threshold
        end
      end
      RSpec.describe "ratios" do
        it "checks eager division" do
          expect(3).to AboveRatio.new(5,2)
          expect(-3).not_to AboveRatio.new(-5,2)
        end
      end
    RUBY
    mod = Module.new
    mod.module_eval(source.split("RSpec.describe").first)
    [-9,-1,0,2,7].repeated_permutation(3) do |n,d,x|
      if d.zero?
        assert_raises(ZeroDivisionError) { mod::AboveRatio.new(n,d) }
      else
        assert_equal x > Rational(n,d).floor,mod::AboveRatio.new(n,d).matches?(x)
      end
    end
    Dir.mktmpdir do |dir|
      laws = {"AboveRatio"=>"x > n / d"}
      result = B.analyze(source:source,dir:dir,candidates:laws,constructor_outcomes:true)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      assert_equal [1],result.dig("definitions","AboveRatio","constructor_divisors")
      bad = source.sub("AboveRatio.new(-5,2)","AboveRatio.new(-5,0)")
      assert_equal "unknown",B.analyze(source:bad,dir:dir,candidates:laws,constructor_outcomes:true)["status"]
      # Both divisions must run before matches?, even though the temporary is discarded.
      unused = source.sub("@threshold = n / d","tmp = n / d; tmp = n; tmp /= d + 1; @threshold = n")
                     .sub("expect(3)","expect(6)").sub("expect(-3)","expect(-6)")
      result = B.analyze(source:unused,dir:dir,constructor_outcomes:true)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      checks = [0,-1].map do |d|
        "example : Matcher0.classRun (fun i => if i = 1 then (#{d}) else 5) = .raised \"ZeroDivisionError\" := by rfl"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"eager.lean",proof+"\n"+checks.join("\n"))["status"]
      assert_equal "unknown",B.analyze(source:unused,dir:dir,candidates:{"AboveRatio"=>"x > n"},constructor_outcomes:true)["status"]
    end
  end

  def test_class_division_outcomes
    source = <<~RUBY
      class RatioLimit
        def initialize(divisor, limit)
          @threshold = limit
          @denominator = divisor
        end
        def matches?(actual)
          @denominator != 0 && actual / @denominator > @threshold
        end
        def does_not_match?(actual)
          q = actual / @denominator
          q <= @threshold
        end
      end
      RSpec.describe "ratios" do
        it "checks both methods" do
          expect(8).to RatioLimit.new(2,3)
          expect(-5).not_to RatioLimit.new(2,-3)
        end
      end
    RUBY
    decl = source.split("RSpec.describe").first
    mod = Module.new
    mod.module_eval(decl)
    [-9,-1,0,2,7].repeated_permutation(3) do |d,n,x|
      matcher = mod::RatioLimit.new(d,n)
      assert_equal !d.zero? && Rational(x,d).floor > n,matcher.matches?(x)
      if d.zero?
        assert_raises(ZeroDivisionError) { matcher.does_not_match?(x) }
      else
        assert_equal Rational(x,d).floor <= n,matcher.does_not_match?(x)
      end
    end
    laws = {"RatioLimit"=>"divisor != 0 && actual / divisor > limit",
            "RatioLimit#match_when_negated"=>"actual / divisor <= limit"}
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir,candidates:laws)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      assert_equal "integer_rspec_class_outcomes",result.dig("definitions","RatioLimit","scope")
      assert_equal({"@threshold"=>1,"@denominator"=>0},result.dig("definitions","RatioLimit","fields"))
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      assert_equal 2,proof.scan("theorem methodOutcome").size
      changed = proof.sub(/^def methodCode .*$/) { |line| line.sub(".inl 1",".inl 0") }
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"swapped.lean",changed)["status"]
      fault = source.sub("RatioLimit.new(2,-3)","RatioLimit.new(0,-3)")
      assert_equal "unknown",B.analyze(source:fault,dir:dir,candidates:laws)["status"]
      invalid = source.sub("@denominator = divisor","@denominator = limit / divisor")
      assert_equal "unknown",B.analyze(source:invalid,dir:dir)["status"]
    end
  end

  def test_unary_fields_and_branches
    source = SOURCE.sub("x < @lower || x > @upper","x.succ < @lower.pred || -x < -@upper")
    mod = Module.new
    mod.module_eval(source.split("RSpec.describe").first)
    [-(2**75),-2,0,2,2**75].repeated_permutation(3) do |x,l,h|
      assert_equal x + 2 < l || x > h,mod::OutsideBand.new(l,h).matches?(x)
    end
    Dir.mktmpdir do |dir|
      laws = LAWS.merge("OutsideBand"=>"x + 1 < low - 1 || x * -1 < high * -1")
      result = B.analyze(source:source,dir:dir,candidates:laws)
      assert_equal "proved",result["status"],result.inspect
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      bad = proof.sub(/def originalMethod .*$/) { |line| line.sub('("pred",16,0)','("next",16,0)') }
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_call.lean",bad)["status"]
    end
  end

  def test_constructor_and_method_agreement
    Dir.mktmpdir do |dir|
      result = B.analyze(source:SOURCE,dir:dir,candidates:LAWS)
      assert_equal "proved",result["status"],result.inspect
      assert_equal({"@upper"=>1,"@lower"=>0},result.dig("definitions","OutsideBand","fields"))
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      assert_includes proof,"Matcher1.decodedMethod"
      assert_includes proof,"Matcher0.decodeMethod"
      [proof.sub(/def initCode .*$/) { |line| line.sub(".load 3",".load 4") },
       proof.sub(/def methodCode .*$/) { |line| line.sub(".inl 1",".inl 0") }].each_with_index do |bad,i|
        refute_equal proof,bad
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_field#{i}.lean",bad)["status"]
      end
    end
  end

  def test_real_instances_and_explicit_negation
    mod = Module.new
    mod.module_eval(SOURCE.split("RSpec.describe").first)
    host = Object.new.extend(RSpec::Matchers)
    [-2**80,0,1,2**80].repeated_permutation(3) do |lo,hi,x|
      matcher = mod::OutsideBand.new(lo,hi)
      assert_equal (x < lo || x > hi),matcher.matches?(x)
      assert_equal (lo < x && x < hi),matcher.does_not_match?(x)
    end
    host.expect(9).to mod::OutsideBand.new(2,7)
    host.expect(3).not_to mod::OutsideBand.new(2,7)
    Dir.mktmpdir do |dir|
      bad = B.analyze(source:SOURCE.sub("expect(3)","expect(2)"),dir:dir)
      assert_equal "unknown",bad.fetch("certificate")["status"]
    end
  end

  def test_no_constructor_and_implicit_negative
    source = <<~RUBY
      class Positive
        def matches?(actual)
          actual > 0
        end
      end
      RSpec.describe "sign" do
        it { expect(0).not_to Positive.new }
      end
    RUBY
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.inspect
      assert_equal false,result["expectations"].first["expected_truth"]
    end
  end

  def test_temporaries_and_reassigned_parameter_do_not_change_saved_fields
    source = SOURCE.sub("low, high","center, radius")
                   .sub("@upper = high","width = radius; width *= 2; @upper = center + width")
                   .sub("@lower = low","width += 1; center -= width; @lower = center")
                   .gsub("2, 7","4, 2")
    mod = Module.new
    mod.module_eval(source.split("RSpec.describe").first)
    laws = LAWS.transform_values do |expr|
      expr.sub("low","(center - (radius * 2 + 1))").sub("high","(center + radius * 2)")
    end
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir,candidates:laws)
      assert_equal "proved",result["status"],result.inspect
      info = result.fetch("definitions").fetch("OutsideBand")
      assert_equal 3,info["constructor_slots"]
      assert_equal %w[center radius x],info["params"]
      lean = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      bad = lean.sub(/def initCode .*$/) { |line| line.sub(".assign 3",".assign 4") }
      refute_equal lean,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_local.lean",bad)["status"]
      [-2**80,-1,0,1,2**80].repeated_permutation(2) do |center,radius|
        matcher = mod::OutsideBand.new(center,radius)
        lo,hi = center-2*radius-1,center+2*radius
        assert_equal hi,matcher.instance_variable_get(:@upper)
        assert_equal lo,matcher.instance_variable_get(:@lower)
        lean << "\nexample : Matcher0.runInit 2 (fun i => if i = 0 then (#{center}) else (#{radius})) Matcher0.initCode [] [] = some [(1,(#{lo})),(0,(#{hi}))] := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"temporaries.lean",lean)["status"]
    end
  end

  def test_constructor_rejects_uninitialized_or_effectful_temporary
    ["tmp += 1","tmp = tmp + 1","tmp = send(:unsafe)","tmp = high; tmp /= 2"].each do |statement|
      bad = SOURCE.sub("@upper = high","#{statement}; @upper = tmp")
      assert_raises(ArgumentError) { B.prepare(bad) }
    end
  end

  def test_constructor_reads_only_initialized_fields
    source = SOURCE.sub("@upper = high","@width = (high - low) * 2; @upper = low + @width")
    mod = Module.new
    mod.module_eval(source.split("RSpec.describe").first)
    host = Object.new.extend(RSpec::Matchers)
    host.expect(13).to mod::OutsideBand.new(2,7)
    host.expect(3).not_to mod::OutsideBand.new(2,7)
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source.sub("expect(9)","expect(13)"),dir:dir)
      assert_equal "proved",result["status"],result.inspect
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      bad = proof.sub(/def initCode .*$/) { |line| line.sub(".read 0",".read 1") }
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"forward_read.lean",bad)["status"]
    end
    assert_raises(ArgumentError) { B.prepare(source.sub("low + @width","low + @lower")) }
    assert_raises(ArgumentError) { B.prepare(source.sub("low + @width","low + @upper")) }
  end

  def test_incremented_field_rejects_old_law
    source = SOURCE.sub("@upper = high","@upper = high + 1")
    laws = LAWS.transform_values { |expr| expr.sub("high","(high + 1)") }
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir,candidates:laws)
      assert_equal "proved",result["status"],result.inspect
      stale = B.analyze(source:source,dir:dir,candidates:LAWS)
      assert_equal "unknown",stale.fetch("certificate")["status"]
    end
  end

  def test_computed_fields_and_real_instances
    source = SOURCE.sub("low, high","center, radius")
                   .sub("@upper = high","@upper = center + radius * 2")
                   .sub("@lower = low","@lower = center - radius * 2")
                   .gsub("2, 7","4, 2")
    mod = Module.new
    mod.module_eval(source.split("RSpec.describe").first)
    laws = LAWS.transform_values { |expr| expr.sub("low","(center - radius * 2)").sub("high","(center + radius * 2)") }
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir,candidates:laws)
      assert_equal "proved",result["status"],result.inspect
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      bad = proof.sub(/def initCode .*$/) { |line| line.sub(".sub",".add") }
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_op.lean",bad)["status"]
      [-2**80,-1,0,1,2**80].repeated_permutation(2) do |center,radius|
        matcher = mod::OutsideBand.new(center,radius)
        lo,hi = center-2*radius,center+2*radius
        [lo-1,lo,center,hi,hi+1].each do |x|
          assert_equal (x-center).abs > 2*radius,matcher.matches?(x)
          assert_equal (x-center).abs < 2*radius,matcher.does_not_match?(x)
        end
        proof << "\nexample : Matcher0.runInit 2 (fun i => if i = 0 then (#{center}) else (#{radius})) Matcher0.initCode [] [] = some [(1,(#{lo})),(0,(#{hi}))] := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"field_values.lean",proof)["status"]
    end
  end

  def test_unsupported_state_and_ambiguous_binding
    ["@upper = high / 2","@lower = high","@upper = missing","raise 'unsafe'"].each do |statement|
      assert_raises(ArgumentError) { B.prepare(SOURCE.sub("@upper = high",statement)) }
    end
    [SOURCE.sub("x < @lower","@lower = x; x < @lower"),
     SOURCE.sub("OutsideBand.new(2, 7)","OutsideBand.new(2)"),
     SOURCE.sub("OutsideBand.new(2, 7)","OutsideBand(2, 7)"),
     SOURCE.sub("class OutsideBand","class OutsideBand < Parent"),
     SOURCE.sub("def matches?","def self.matches?")].each do |bad|
      Dir.mktmpdir { |dir| assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"] }
    end
  end
end
