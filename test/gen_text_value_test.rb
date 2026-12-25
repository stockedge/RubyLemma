require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_audit"

class GenTextValueTest < Minitest::Test
  SRC = <<~'RUBY'
    def exact(x) = x == "ab".freeze
    def other(x) = -"ab" != x
    def utf(x) = x == "\u3042"
    def length_ok(x) = ("ab".freeze + x).length == 4
    def byte_ok(x) = (x + -"\u3042").bytesize == 5
    RSpec::Matchers.define(:is_code) do
      match { |x| x == -"ab" }
    end
  RUBY

  def test_values
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(SRC,"values.rb")
    assert_equal 6,scan.proofs.size
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.source_proof(scan,dir)
      assert_equal ["proved"]*6,scan.proofs.map { |entry,| entry["status"] },result.inspect
    end
    obj = Class.new { include RSpec::Matchers; class_eval(SRC) }.new
    ["ab".dup,"ba","aa","","\u3042","\u3044","a\0"].each do |str|
      assert_equal str.bytes == [97,98],obj.exact(str)
      assert_equal str.bytes != [97,98],obj.other(str)
      assert_equal str.bytes == [227,129,130],obj.utf(str)
      assert_equal str.length == 2,obj.length_ok(str)
      assert_equal str.bytesize == 2,obj.byte_ok(str)
      assert_equal str.bytes == [97,98],obj.is_code.matches?(str)
    end
  end

  def test_runtime_comparison
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","value_spec.rb"),SRC + <<~'RUBY')
        RSpec.describe "codes" do
          it { expect("ab").to is_code }
          it { expect("ba").not_to is_code }
          it { expect("private_input").not_to is_code }
        end
      RUBY
      out = File.join(dir,"out")
      capture_io { assert_equal 0,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      raw = File.binread(File.join(out,"audit.json"))
      refute_includes raw,"private_input"
      rows = JSON.parse(raw)["runtime"]["events"].select { |e| e["kind"] == "matcher_body" }
      assert_equal [false,false,true],rows.map { |e| e["literal_equal"] }.sort_by { |x| x ? 1 : 0 }
      assert_equal ["proved"]*3,rows.map { |e| e["instance_check"] }
    end
  end

  def test_bad_operands
    scan = RailsFormal::GenSourceAudit.new
    scan.scan('def identity(x) = x.equal?("ab".freeze); def mut(x) = x.freeze == "ab"',"bad.rb")
    assert_empty scan.proofs
    seq = RubyVM::InstructionSequence.compile('def exact(x) = x == "ab".freeze').to_a[13].grep(Array).first.last
    assert RailsFormal::GenText.decode(seq)
    item = seq[13].grep(Array).find { |v| v.first == :opt_str_freeze }
    [:flag,:orig_argc,:mid].each do |key|
      old = item.last[key]
      item.last[key] = :wrong
      assert_nil RailsFormal::GenText.decode(seq)
      item.last[key] = old
    end
    item[1] = "\xff".b
    assert_nil RailsFormal::GenText.decode(seq)
  end
end
