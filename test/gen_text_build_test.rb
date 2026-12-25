require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenTextBuildTest < Minitest::Test
  SRC = <<~'RUBY'
    RSpec::Matchers.define(:framed) { |n| match { |s| "A#{s}:#{s}".bytesize == n } }
    RSpec::Matchers.define(:tagged) { |n| match { |s| ("\u65e5" + s + "!").length == n } }
    RSpec.describe "utf8" do
      it { expect("\u{1f600}").to framed(10) }
      it { expect("e\u0301").to tagged(4) }
      it { expect("").to framed(2) }
      it { expect("private_input").not_to tagged(2) }
    end
  RUBY

  def test_metrics
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","text_spec.rb"),SRC)
      out = File.join(dir,"out")
      capture_io { assert_equal 0,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      raw = File.binread(File.join(out,"audit.json"))
      refute_includes raw,"private_input"
      report = JSON.parse(raw)
      assert_equal ["proved"]*2,report["units"].first["methods"].map { |m| m["status"] }
      assert_equal ["passed"]*4,report.dig("runtime","examples").values
      assert_equal 4,File.read(File.join(out,"instances0.lean")).scan(/^theorem observedMatcher/).size
    end
  end

  def test_literal_modes_and_corrupt_interpolation
    src = 'def f(x) = ("a" + x).length == 3'
    [true,false,nil].each do |mode|
      opts = mode.nil? ? {} : {frozen_string_literal:mode}
      seq = RubyVM::InstructionSequence.compile(src,"f.rb","f.rb",1,opts)
      scan = RailsFormal::GenSourceAudit.new
      scan.scan(src,"f.rb",compiled:seq)
      assert_equal ["build",[[1,1],"input"],"length","eq",["lit",3]],scan.proofs.fetch(0).last
    end
    ins = RubyVM::InstructionSequence.compile('def f(x) = "a#{x}".empty?').to_a
    RailsFormal::GenSourceAudit.sequences(ins) do |seq|
      next unless seq[9] == :method
      assert RailsFormal::GenText.decode(seq)
      seq[13].grep(Array).find { |op| op.first == :objtostring }[1][:mid] = :inspect
      assert_nil RailsFormal::GenText.decode(seq)
    end
  end

  def test_other_conversion_is_not_identity

    ['"#{x.inspect}".length == 3','(x << "a").empty?', '"#{y}".empty?', '("a" + x.to_s).size == 1'].each do |expr|
      scan = RailsFormal::GenSourceAudit.new
      scan.scan("def f(x,y) = #{expr}","bad.rb")
      assert_empty scan.proofs
    end
  end
end
