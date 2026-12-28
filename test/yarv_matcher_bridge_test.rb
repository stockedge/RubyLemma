require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/yarv_matcher_bridge"

class YarvMatcherBridgeTest < Minitest::Test
  B = RailsFormal::YarvMatcherBridge
  SOURCE = <<~RUBY
    RSpec::Matchers.define :within_square do |center, limit|
      match do |actual|
        delta = actual - center
        delta *= delta
        delta <= limit
      end
    end
  RUBY

  def test_integer_predicate_branches
    source = <<~RUBY
      RSpec::Matchers.define :signed_parity do |offset|
        match do |actual|
          delta = actual - offset
          if delta.negative?
            delta.odd?
          else
            delta.zero? || (delta.positive? && delta.even?)
          end
        end
      end
    RUBY
    mod = Module.new.extend(RSpec::Matchers::DSL)
    mod.module_eval(source.sub("RSpec::Matchers.define","define"))
    host = Object.new.extend(mod)
    [-(2**90)-1,-4,-1,0,1,4,2**90+1].repeated_permutation(2) do |x,n|
      delta = x - n
      assert_equal delta % 2 == (delta < 0 ? 1 : 0),host.signed_parity(n).matches?(x)
    end
    Dir.mktmpdir do |dir|
      [false,true].each do |mode|
        result = B.analyze(source:source,dir:dir,outcomes:mode)
        assert_equal "proved",result["status"],result.inspect
      end
      proof = File.read(File.join(dir,"matcher_yarv.lean"),encoding:"UTF-8")
      changed = proof.sub(/^def originalBlock .*$/) { |line| line.sub('"odd?",16,0','"even?",16,0') }
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"altered_parity.lean",changed)["status"]
      ["delta.odd?(1)","delta&.odd?","(delta > 0).odd?"].each do |bad|
        assert_equal "unknown",B.analyze(source:source.sub("delta.odd?",bad),dir:dir)["status"]
      end
    end
  end

  def test_unary_branch
    source = <<~RUBY
      RSpec::Matchers.define :successor_limit do |limit|
        match do |actual|
          actual.succ > limit.pred && (-actual).next <= (~limit).succ
        end
      end
    RUBY
    mod = Module.new.extend(RSpec::Matchers::DSL)
    mod.module_eval(source.sub("RSpec::Matchers.define","define"))
    host = Object.new.extend(mod)
    [-(2**80),-1,0,1,2**80].repeated_permutation(2) do |x,n|
      assert_equal x + 1 > n - 1 && 1 - x <= -n,host.successor_limit(n).matches?(x)
    end
    Dir.mktmpdir do |dir|
      [false,true].each do |mode|
        result = B.analyze(source:source,dir:dir,outcomes:mode)
        assert_equal "proved",result["status"],result.inspect
      end
      proof = File.read(File.join(dir,"matcher_yarv.lean"),encoding:"UTF-8")
      altered = proof.sub(/^def originalBlock .*$/) { |line| line.sub('("succ",16,0)','("succ",16,1)') }
      refute_equal proof,altered
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_arity.lean",altered)["status"]
    end
  end

  def test_integer_division_methods
    meta = {mid: :div,flag:16,orig_argc:1}
    [[:opt_div,meta],[:opt_send_without_block,meta.merge(flag:0)],
     [:opt_send_without_block,meta.merge(orig_argc:1.0)],[:opt_send_without_block,meta,nil]].each do |ins|
      assert_nil RailsFormal::CrubyYarvImporter.integer_binary_call(ins)
    end
    source = <<~RUBY
      RSpec::Matchers.define :quotient_below_modulo do |d|
        match { |x| x.div(d) < x.modulo(d) }
        match_when_negated { |x| x.modulo(d) <= x.div(d) }
      end
    RUBY
    mod = Module.new.extend(RSpec::Matchers::DSL)
    mod.module_eval(source.sub("RSpec::Matchers.define","define"))
    host = Object.new.extend(mod)
    checks = []
    [-(2**75)-1,-7,-1,0,1,8,2**75+1].product([-3,0,3]).each do |x,d|
      matcher = host.quotient_below_modulo(d)
      [[:matches?,""],[:does_not_match?,"Negated."]].each do |method,ns|
        if d.zero?
          assert_raises(ZeroDivisionError) { matcher.public_send(method,x) }
          result = '.error "ZeroDivisionError"'
        else
          q = Rational(x,d).floor
          expected = q < x - d*q
          expected = !expected unless ns.empty?
          assert_equal expected,matcher.public_send(method,x)
          result = ".ok #{expected}"
        end
        env = "(fun i => if i < 2 then .int (if i = 0 then #{d} else #{x}) else .nilVal)"
        checks << "example : matcherResult (evalYarv #{ns}emitted.length #{ns}emitted #{env}) = some (#{result}) := by rfl"
      end
    end
    Dir.mktmpdir do |dir|
      assert_equal "unknown",B.analyze(source:source,dir:dir)["status"]
      info = B.analyze(source:source,dir:dir,outcomes:true)
      assert_equal "proved",info["status"],info.inspect
      proof = File.read(File.join(dir,"matcher_yarv.lean"),encoding:"UTF-8")
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"signed.lean",proof+"\n"+checks.join("\n"))["status"]
      bad = proof.sub(/^def originalBlock .*$/) { |line| line.sub('"div",16,1','"div",16,0') }
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_div.lean",bad)["status"]
      %w[x.div x.div(d,d) x.remainder(d) x.div(false)].each do |expr|
        assert_equal "unknown",B.analyze(source:source.sub("x.div(d)",expr),dir:dir,outcomes:true)["status"]
      end
    end
  end

  def test_matcher_outcomes
    source = <<~RUBY
      RSpec::Matchers.define :quotient_above do |divisor, limit|
        match do |actual|
          divisor != 0 && actual / divisor > limit
        end
        match_when_negated do |actual|
          q = actual / divisor
          q <= limit
        end
      end
    RUBY
    mod = Module.new.extend(RSpec::Matchers::DSL)
    mod.module_eval(source.sub("RSpec::Matchers.define","define"))
    host = Object.new.extend(mod)
    Dir.mktmpdir do |dir|
      assert_equal "unknown",B.analyze(source:source,dir:dir)["status"]
      result = B.analyze(source:source,dir:dir,outcomes:true)
      assert_equal "proved",result["status"],result.inspect
      assert_equal "integer_rspec_match_outcomes",result["scope"]
      assert_equal "match_when_negated",result.dig("match_when_negated","block")
      proof = File.read(File.join(dir,"matcher_yarv.lean"),encoding:"UTF-8")
      checks = []
      [-9,-1,0,2,7].repeated_permutation(3) do |d,n,x|
        pos = host.quotient_above(d,n).matches?(x)
        assert_equal !d.zero? && Rational(x,d).floor > n,pos
        if d.zero?
          assert_raises(ZeroDivisionError) { host.quotient_above(d,n).does_not_match?(x) }
          neg = '.error "ZeroDivisionError"'
        else
          value = host.quotient_above(d,n).does_not_match?(x)
          assert_equal Rational(x,d).floor <= n,value
          neg = ".ok #{value}"
        end
        [["",".ok #{pos}"],["Negated.",neg]].each do |ns,expected|
          code = "#{ns}emitted"
          env = "(fun i => if i < 3 then .int (if i = 0 then #{d} else if i = 1 then #{n} else #{x}) else .nilVal)"
          checks << "example : matcherResult (evalYarv #{code}.length #{code} #{env}) = some (#{expected}) := by rfl"
        end
      end
      cert = RailsFormal::GenAudit.verify(dir,"checks.lean",proof+"\n"+checks.join("\n"))
      assert_equal "proved",cert["status"],cert.inspect
      altered = proof.sub("(.le (.var 3) (.var 1))","(.lt (.var 3) (.var 1))")
      refute_equal proof,altered
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"altered.lean",altered)["status"]
      ["actual / divisor","foo(actual)","actual / false > limit"].each do |expr|
        invalid = source.sub("q <= limit",expr)
        assert_equal "unknown",B.analyze(source:invalid,dir:dir,outcomes:true)["status"]
      end
    end
  end

  def test_captured_slots_and_real_rspec
    Dir.mktmpdir do |dir|
      result = B.analyze(source:SOURCE,dir:dir)
      assert_equal "proved",result["status"],result.inspect
      assert_equal %w[center limit actual],result["params"]
      assert_equal Digest::SHA256.hexdigest(SOURCE),result["source_sha256"]
      proof = File.read(File.join(dir,"matcher_yarv.lean"))
      assert_includes proof,"theorem matchBlockTruth"
      # Test only the literal fixture, in an isolated matcher namespace.
      mod = Module.new.extend(RSpec::Matchers::DSL)
      mod.module_eval(SOURCE.sub("RSpec::Matchers.define","define"))
      host = Object.new.extend(mod)
      [-2**72,-1,0,1,2,2**72].repeated_permutation(3) do |center,limit,actual|
        expected = (actual-center)**2 <= limit
        assert_equal expected,host.within_square(center,limit).matches?(actual)
      end
      [".getlocal_WC_1 3",".plain (.getlocal_WC_0 4)",".getlocal_WC_1 5"].each_with_index do |replacement,i|
        altered = proof.sub(/^def rawBlock .*$/) { |line| line.sub(".getlocal_WC_1 4",replacement) }
        refute_equal proof,altered
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad#{i}.lean",altered)["status"]
      end
    end
  end

  def test_zero_and_single_capture
    Dir.mktmpdir do |dir|
      ["RSpec::Matchers.define(:positive_int) { match { |x| x > 0 } }",
       "RSpec::Matchers.define(:bounded) { |n| match { |x| x > 0 && x <= n } }"].each do |source|
        result = B.analyze(source:source,dir:dir)
        assert_equal "proved",result["status"],result.inspect
      end
    end
  end

  def test_rejects_unmodelled_declarations
    Dir.mktmpdir do |dir|
      [SOURCE.sub("actual - center","eval('raise')"),
       SOURCE.sub("delta *= delta","center += delta"),
       SOURCE.sub("center, limit","center, limit=2"),
       SOURCE.sub("|actual|","|center|"),
       SOURCE.sub("match do","match_when_negated do"),
       SOURCE.sub("delta *= delta","raise 'bad'"),
       SOURCE.sub("delta *= delta","delta = Class.new"),
       SOURCE.sub("RSpec::Matchers","Other::Matchers"),
       "raise 'bad'\n" + SOURCE].each do |source|
        assert_equal "unknown",B.analyze(source:source,dir:dir)["status"],source
      end
      assert_empty Dir.children(dir)
    end
  end
end
