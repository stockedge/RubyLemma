# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/yarv_spec_bridge"

class YarvConstructorFlowTest < Minitest::Test
  B = RailsFormal::YarvSpecBridge
  SOURCE = <<~RUBY
    class OutsideBand
      def initialize(center, radius)
        if radius < 0
          width = 0 - radius
        else
          width = radius
        end
        @upper = center + width
        width += 1
        center -= width
        @lower = center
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
        expect(9).to OutsideBand.new(4, 2)
        expect(9).to OutsideBand.new(4, -2)
        expect(3).not_to OutsideBand.new(4, -2)
        expect(3).not_to OutsideBand.new(4, 2)
      end
    end
  RUBY
  LAWS = {
    "OutsideBand#path0"=>"x < center + radius - 1 || x > center - radius",
    "OutsideBand#path1"=>"x < center - (radius + 1) || x > center + radius",
    "OutsideBand#match_when_negated#path0"=>"value > center - (1 - radius) && value < center - radius",
    "OutsideBand#match_when_negated#path1"=>"value > center - (radius + 1) && value < center + radius"
  }.freeze

  SHORT = <<~RUBY
    class GuardLimit
      def initialize(a, b)
        if (a < 0 && b > 0) || a == 3
          limit = a + b
        else
          limit = a - b
        end
        @limit = limit
      end
      def matches?(x)
        x > @limit
      end
    end
    RSpec.describe "limits" do
      it do
        expect(1).to GuardLimit.new(-1,1)
        expect(0).not_to GuardLimit.new(-1,-2)
        expect(6).to GuardLimit.new(3,2)
        expect(0).not_to GuardLimit.new(1,1)
      end
    end
  RUBY

  def test_mixed_guard_order_and_reused_comparison
    mod = Module.new
    mod.module_eval(SHORT.split("RSpec.describe").first)
    laws = (0...5).to_h { |i| ["GuardLimit#path#{i}",[0,1,3].include?(i) ? "x > a + b" : "x > a - b"] }
    Dir.mktmpdir do |dir|
      result = B.analyze(source:SHORT,dir:dir,candidates:laws)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      assert_equal [0,2,3,4].map { |i| "GuardLimit#path#{i}" },result["expectations"].map { |r| r["predicate_key"] }
      assert_equal 5,result["definitions"].size
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      offsets = { :< => SHORT.index("a < 0"), :> => SHORT.index("b > 0"), :== => SHORT.index("a == 3") }
      [[-1,1,0],[-1,-2,2],[3,2,3],[1,1,4]].each do |a,b,i|
        visited = []
        trace = TracePoint.new(:c_call) do |event|
          visited << event.method_id if event.defined_class == Integer && offsets.key?(event.method_id)
        end
        instance = trace.enable(target_thread:Thread.current) { mod::GuardLimit.new(a,b) }
        path = result["definitions"].fetch("GuardLimit#path#{i}")
        assert_equal visited.map { |op| offsets.fetch(op) },path["guards"].map { |g| g.fetch("offset") }
        assert_equal ([0,3].include?(i) ? a+b : a-b),instance.instance_variable_get(:@limit)
        hits = visited.zip(path["trace"]).map { |op,truth| "(#{offsets.fetch(op)},#{truth})" }
        ns = "Matcher0.Path#{i}"
        proof << "\nexample : #{ns}.visitedInit (fun j => if j = 0 then (#{a}) else (#{b})) = some ([#{hits.join(',')}],#{ns}.initCode) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"visits.lean",proof)["status"]
      bad = proof.sub(/\.test \.lt \d+/,".test .lt 999")
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_offset.lean",bad)["status"]
      bad = proof.sub(".emit (.dup),.take",".pop,.take")
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"lost_copy.lean",bad)["status"]
    end
  end

  def test_negated_guard_and_unsupported_rhs
    source = SHORT.sub("(a < 0 && b > 0) || a == 3","!(a >= 0 || b <= 0) || a == 3")
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      bad = SHORT.sub("b > 0","side_effect(b)")
      assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
    end
  end

  def test_division_in_short_circuit_guard_and_selected_arm
    source = <<~RUBY
      class ConditionalRatio
        def initialize(n,d)
          if d == 0 || n / d > 1
            @limit = n
          else
            @limit = n / (d + 1)
          end
        end
        def matches?(x)
          x > @limit
        end
      end
      RSpec.describe "division" do
        it "chooses the active branch" do
          expect(4).to ConditionalRatio.new(3,0)
          expect(6).to ConditionalRatio.new(5,2)
          expect(0).not_to ConditionalRatio.new(1,2)
        end
      end
    RUBY
    laws = {"ConditionalRatio#path0"=>"x > n",
            "ConditionalRatio#path1"=>"n / d == n / d && x > n",
            "ConditionalRatio#path2"=>"n / d == n / d && x > n / (d + 1)"}
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir,constructor_outcomes:true,candidates:laws)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      assert_equal laws.keys,result["expectations"].map { |e| e["predicate_key"] }
      assert_nil result.dig("definitions","ConditionalRatio#path0","constructor_divisors")
      assert_equal [1],result.dig("definitions","ConditionalRatio#path1","constructor_divisors")
      assert_equal 2,result.dig("definitions","ConditionalRatio#path2","constructor_divisors").size
      proof = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      checks = <<~LEAN
        example : Matcher0.Path0.initOutcome (fun i => if i = 0 then 1 else -1) =
          some (.error "ZeroDivisionError") := by rfl
        example : Matcher0.Path0.selectedInit (fun _ => 0) =
          some ([true], Matcher0.Path0.initCode) := by rfl
      LEAN
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"route.lean",proof+"\n"+checks)["status"]
      fault = source.sub("ConditionalRatio.new(1,2)","ConditionalRatio.new(1,-1)")
      assert_equal "unknown",B.analyze(source:fault,dir:dir,constructor_outcomes:true)["status"]
      unguarded = source.sub("d == 0 || ","")
      assert_equal "unknown",B.analyze(source:unguarded,dir:dir,constructor_outcomes:true)["status"]
      masked = laws.merge("ConditionalRatio#path1"=>"x > n")
      assert_equal "unknown",B.analyze(source:source,dir:dir,constructor_outcomes:true,candidates:masked)["status"]
    end
  end

  def test_division_after_constructor_selection
    source = <<~RUBY
      class RatioSign
        def initialize(d)
          if d < 0
            @denominator = 0 - d
          else
            @denominator = d
          end
        end
        def matches?(x)
          x / @denominator > 0
        end
      end
      RSpec.describe "paths" do
        it "selects fields" do
          expect(5).to RatioSign.new(-2)
          expect(-1).not_to RatioSign.new(2)
        end
      end
    RUBY
    laws = {"RatioSign#path0"=>"x / (0 - d) > 0","RatioSign#path1"=>"x / d > 0"}
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir,candidates:laws)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      assert_equal laws.keys,result["expectations"].map { |row| row.fetch("predicate_key") }
      fault = source.sub("RatioSign.new(2)","RatioSign.new(0)")
      assert_equal "unknown",B.analyze(source:fault,dir:dir,candidates:laws)["status"]
    end
  end

  def test_paths_jointly_prove_both_polarities
    Dir.mktmpdir do |dir|
      result = B.analyze(source:SOURCE,dir:dir,candidates:LAWS)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      assert_equal [1,0,2,3].map { |i| LAWS.keys[i] },result["expectations"].map { |r| r["predicate_key"] }
      lean = File.read(File.join(dir,"spec_yarv.lean"),encoding:"UTF-8")
      assert_includes lean,"theorem constructorRoute"
      wrong = lean.sub(".branch .lt false",".branch .lt true")
      refute_equal lean,wrong
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_target.lean",wrong)["status"]
      wrong = lean.sub(/selectedInit .*? = some \(\[false\],Matcher0\.Path1\.initCode/) { |s| s.sub("[false]","[true]") }
      refute_equal lean,wrong
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_trace.lean",wrong)["status"]
      missing = LAWS.except("OutsideBand#path0")
      assert_equal "unknown",B.analyze(source:SOURCE,dir:dir,candidates:missing)["status"]
    end
  end

  def test_nested_unless_and_real_instances
    source = <<~RUBY
      class StepLimit
        def initialize(n)
          limit = n
          unless n < 0
            if n == 0
              limit = 1
            else
              limit *= 2
            end
          end
          @limit = limit
        end
        def matches?(x)
          x > @limit
        end
      end
      RSpec.describe "limits" do
        it do
          expect(0).to StepLimit.new(-1)
          expect(1).not_to StepLimit.new(0)
          expect(5).to StepLimit.new(2)
        end
      end
    RUBY
    mod = Module.new
    mod.module_eval(source.split("RSpec.describe").first)
    host = Object.new.extend(RSpec::Matchers)
    host.expect(0).to mod::StepLimit.new(-1)
    host.expect(1).not_to mod::StepLimit.new(0)
    host.expect(5).to mod::StepLimit.new(2)
    Dir.mktmpdir do |dir|
      result = B.analyze(source:source,dir:dir)
      assert_equal "proved",result["status"],result.inspect
      assert_equal 3,result["definitions"].size
      assert_equal [true,false,true],result["expectations"].map { |r| r["expected_truth"] }
    end
  end

  def test_partial_initialization_effects_and_wrong_branch_are_rejected
    Dir.mktmpdir do |dir|
      [SOURCE.sub("width = radius","limit = radius"),
       SOURCE.sub("radius < 0","unsafe(radius)"),
       SOURCE.sub("radius < 0","radius / 2 < 0")].each do |bad|
        assert_equal "unknown",B.analyze(source:bad,dir:dir)["status"]
      end
      wrong = SOURCE.sub("expect(9).to OutsideBand.new(4, -2)","expect(4).to OutsideBand.new(4, -2)")
      assert_equal "unknown",B.analyze(source:wrong,dir:dir).fetch("certificate")["status"]
    end
  end
end
