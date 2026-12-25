require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_audit"

class GenRangeTest < Minitest::Test
  SRC = <<~'RUBY'
    def closed(x) = (-2..3).cover?(x)
    def half(x,a,b) = (a...b).include?(x)
    def before(x,b) = (...b).member?(x)
    def after(x,a) = (a..).cover?(x)
    def literal(x) = (..3) === x
    def computed(x,a,b) = (a+1...b.succ).cover?(x-1) ? x : -1
    def dynamic(x,a,b) = x.between?(a,b)
    def classify(x,a,b)
      case x
      when a...b then :first
      when 0..5, 9..10 then :second
      when 7 then :third
      else :outside
      end
    end
    RSpec::Matchers.define(:in_band) do |lo,hi|
      match { |x| (lo...hi).cover?(x) }
    end
  RUBY

  def test_translation
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(SRC,"ranges.rb")
    assert_equal 9,scan.proofs.size
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.source_proof(scan,dir)
      assert_equal ["proved"]*9,scan.proofs.map { |entry,| entry["status"] },result.inspect
    end
    obj = Class.new { include RSpec::Matchers; class_eval(SRC) }.new
    assert_equal :third,obj.classify(7,8,9)
    assert_equal :second,obj.classify(10,0,1)
    assert_equal :first,obj.classify(3,1,4)
    [-2**90,-2,0,3,2**90].repeated_permutation(3) do |x,a,b|
      assert_equal x >= -2 && x <= 3,obj.closed(x)
      assert_equal a <= x && x < b,obj.half(x,a,b)
      assert_equal x < b,obj.before(x,b)
      assert_equal x >= a,obj.after(x,a)
      assert_equal x <= 3,obj.literal(x)
      assert_equal ((a+1 <= x-1 && x-1 < b+1) ? x : -1),obj.computed(x,a,b)
      assert_equal a <= x && x <= b,obj.dynamic(x,a,b)
      expected = if a <= x && x < b then :first
                 elsif (0 <= x && x <= 5) || (9 <= x && x <= 10) then :second
                 elsif x == 7 then :third
                 else :outside
                 end
      assert_equal expected,obj.classify(x,a,b)
      assert_equal a <= x && x < b,obj.in_band(a,b).matches?(x)
    end
  end

  def test_runtime
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","ranges_spec.rb"),SRC + <<~'RUBY')
        RSpec.describe "bounds" do
          it { expect(-2).to in_band(-2,4) }
          it { expect(4).not_to in_band(-2,4) }
          it { expect(3).not_to in_band(4,2) }
        end
      RUBY
      out = File.join(dir,"out")
      capture_io { assert_equal 0,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      rows = JSON.parse(File.binread(File.join(out,"audit.json")))["runtime"]["events"]
      assert_equal ["proved"]*3,rows.select { |e| e["kind"] == "matcher_body" }.map { |e| e["instance_check"] }
    end
  end

  def test_reject
    scan = RailsFormal::GenSourceAudit.new
    scan.scan('def a(x) = ("a".."z").cover?(x); def b(x,l,h)=(l..h).cover?(x) { true }; def c(x,r)=r.include?(x)',"invalid.rb")
    assert_empty scan.proofs
    seq = RubyVM::InstructionSequence.compile("def a(x,l,h)=(l..h).cover?(x)").to_a[13].grep(Array).first.last
    assert RailsFormal::GenBranch.bytecode(seq)
    range = seq[13].grep(Array).find { |v| v.first == :newrange }
    [2,nil,1.0,-1].each do |bad|
      range[1] = bad
      assert_nil RailsFormal::GenBranch.bytecode(seq)
    end
    fallback = RubyVM::InstructionSequence.compile("def a(x) = case x; when 1..2 then true; else false; end").to_a[13].grep(Array).first.last
    assert RailsFormal::GenBranch.bytecode(fallback)
    fallback[13].grep(Array).find { |v| v.first == :topn }[1] = 2
    assert_nil RailsFormal::GenBranch.bytecode(fallback)
    range[1] = 0
    seq[13].grep(Array).find { |v| v.first == :opt_send_without_block }[1][:flag] = 0
    assert_nil RailsFormal::GenBranch.bytecode(seq)
  end
end
