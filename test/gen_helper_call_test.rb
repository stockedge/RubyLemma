require "minitest/autorun"
require "tmpdir"
require "open3"
require_relative "../lib/rails_formal/gen_helper_call"

class GenHelperCallTest < Minitest::Test
  SOURCE = <<~'SPEC'
    RSpec::Matchers.define :helper_order do
      def gap(a,b)
        d = a - b
        d
      end
      def passes(x,y)
        gap(y,x) > x + 1
      end
      match { |x| passes(x,4) }
    end
  SPEC

  def test_call_and_mutations
    doc = RailsFormal::GenHelperCall.new.generate(SOURCE)
    assert_equal [["helper_order","passes","gap"]],doc.fetch(:edges)
    src = doc.fetch(:lean)
    Dir.mktmpdir do |dir|
      path = File.join(dir,"call.lean")
      [src,src.sub("runCall [1, 0]", "runCall [0, 1]"),
       src.sub(".compare .gt", ".compare .lt")].each_with_index do |code,i|
        refute_equal src,code unless i.zero?
        File.write(path,code)
        out,status = Open3.capture2e("lake","env","lean",path)
        assert_equal i.zero?,status.success?,out
        assert_match(/type mismatch/i,out) unless i.zero?
      end
    end
  end

  def test_single_expression_and_rspec
    require "rspec/expectations"
    source = SOURCE.sub("d = a - b\n    d", "a - b")
    refute_equal SOURCE,source
    doc = RailsFormal::GenHelperCall.new.generate(source)
    assert_equal [["helper_order","passes","gap"]],doc[:edges]
    Dir.mktmpdir do |dir|
      file = File.join(dir,"matcher.rb")
      File.write(file,source)
      load file
      context = Object.new.extend(RSpec::Matchers)
      (-16..16).each do |x|
        assert_equal (4 - x > x + 1),context.helper_order.matches?(x)
      end
    end
  end

  def test_block_chain
    source = SOURCE.sub(":helper_order do",":helper_order do |n|").sub("match { |x| passes(x,4) }", <<~'BLOCK')
      match { passes(_1,n) }
      match_when_negated do |v|
        d = gap(n,v)
        d == 1
      end
    BLOCK
    doc = RailsFormal::GenHelperCall.new.generate(source)
    assert_equal [["helper_order","match","passes"],["helper_order","match_when_negated","gap"]],doc[:blocks]
    require "rspec/expectations"
    src = doc[:lean].dup
    Dir.mktmpdir do |dir|
      file = File.join(dir,"matchers.rb")
      File.write(file,source)
      load file
      context = Object.new.extend(RSpec::Matchers)
      [-3,0,4].product([-2,0,1,4]).each do |n,x|
        obj = context.helper_order(n)
        positive = obj.matches?(x)
        negative = obj.does_not_match?(x)
        assert_equal (n - x > x + 1),positive
        assert_equal (n - x == 1),negative
        src << <<~LEAN
          example : (helperSpec0 (frame [#{x}, #{n}])).2 = #{positive ? 1 : 0} := by decide +kernel
          example : (stored [2, 0] blockBody1 1 (.lit 1) .eq (frame [#{x}, 0, #{n}])).2 =
            #{negative ? 1 : 0} := by decide +kernel
        LEAN
      end
    end
    Dir.mktmpdir do |dir|
      path = File.join(dir,"block.lean")
      [src,src.sub("relay [0, 1]", "relay [1, 0]"),
       src.sub(".store 1, .load 1", ".store 1, .load 0")].each_with_index do |code,i|
        refute_equal src,code unless i.zero?
        File.write(path,code)
        out,status = Open3.capture2e("lake","env","lean",path)
        assert_equal i.zero?,status.success?,out
        assert_match(/type mismatch/i,out) unless i.zero?
      end
    end
    unsupported = source.sub("passes(_1,n)", "passes(_1,rand)").sub("gap(n,v)", "gap(n,@x)")
    assert_empty RailsFormal::GenHelperCall.new.generate(unsupported)[:blocks]
  end

  def test_unsupported
    ["gap(x)", "other(y,x)", "gap(*[y,x])", "self.gap(y,x)", "gap(y,x) { true }"].each do |expr|
      assert_empty RailsFormal::GenHelperCall.new.generate(SOURCE.sub("gap(y,x)",expr))[:edges]
    end
  end
end
