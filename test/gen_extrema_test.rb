require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_audit"

class GenExtremaTest < Minitest::Test
  SRC = <<~'RUBY'
    def low(x,y) = [x,y,-4].min
    def high(x,y) = [x+1,y*2,x].max
    def one(x) = [x].max
    def clamp(x) = [[x,0].max,9].min
    def local(x); y = [x,0].min; y + 1; end
    def member(x) = [-1,3,3,8].include?(x)
    RSpec::Matchers.define(:over_both) do |a,b|
      match { |x| x > [a,b].max }
    end
    RSpec::Matchers.define(:known_code) do
      match { |x| [-1,3,8].include?(x) }
    end
  RUBY

  def test_translation
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(SRC,"extrema.rb")
    assert_equal 8,scan.proofs.size
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.source_proof(scan,dir)
      assert_equal ["proved"]*8,scan.proofs.map { |entry,| entry["status"] },result.inspect
    end
    obj = Class.new { include RSpec::Matchers; class_eval(SRC) }.new
    [-2**100,-4,-1,0,3,8,9,2**100].repeated_permutation(2) do |x,y|
      assert_equal [x,y,-4].sort.first,obj.low(x,y)
      assert_equal [x+1,y*2,x].sort.last,obj.high(x,y)
      assert_equal x,obj.one(x)
      assert_equal x.clamp(0,9),obj.clamp(x)
      assert_equal (x < 0 ? x : 0)+1,obj.local(x)
      expected = x == -1 || x == 3 || x == 8
      assert_equal expected,obj.member(x)
      assert_equal expected,obj.known_code.matches?(x)
      assert_equal x > y && x > 0,obj.over_both(y,0).matches?(x)
    end
  end

  def test_runtime
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","extrema_spec.rb"),SRC + <<~'RUBY')
        RSpec.describe "integer arrays" do
          it { expect(12).to over_both(2,11) }
          it { expect(12).not_to over_both(12,-7) }
          it { expect(-1).to known_code }
          it { expect(4).not_to known_code }
        end
      RUBY
      out = File.join(dir,"out")
      capture_io { assert_equal 0,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      report = JSON.parse(File.binread(File.join(out,"audit.json")))
      rows = report["runtime"]["events"].select { |e| e["kind"] == "matcher_body" }
      assert_equal ["proved"]*4,rows.map { |e| e["instance_check"] }
    end
  end

  def test_invalid
    scan = RailsFormal::GenSourceAudit.new
    scan.scan('def a(x) = [].max; def b(x) = [x,nil].min; def c(x) = [x,1].max(1); def d(x) = [x,1].max { |a,b| b <=> a }; def e(x) = [1,nil].include?(x)',"bad.rb")
    assert_empty scan.proofs
    [[[], :include?,1],[[1,nil],:include?,1],[[1],:any?,1],[[1],:include?,0]].each do |args|
      assert_nil RailsFormal::GenBranch.comparison_code([:opt_duparray_send,*args],[[:getlocal_WC_0,3]],["bool",true],["bool",false])
    end
    [[:opt_newarray_send,0,1],[:opt_newarray_send,2,3],[:opt_newarray_send,2,1,nil],
     [:opt_newarray_send,65,2],[:opt_newarray_send,2,1.0]].each do |op|
      assert_raises(ArgumentError) { RailsFormal::GenBranch.expand_integer_ops([[:getlocal_WC_0,3],op]) }
    end
  end
end
