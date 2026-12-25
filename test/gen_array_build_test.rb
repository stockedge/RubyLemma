require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenArrayBuildTest < Minitest::Test
  SRC = <<~'RUBY'
    RSpec::Matchers.define(:framed_at) { |i,v| match { |xs| [v,nil,*xs,9][i] == v } }
    RSpec::Matchers.define(:trailing) { |v| match { |xs| [*xs,v][-1] == v } }
    RSpec::Matchers.define(:joined) { |i| match { |xs| (xs + [nil,3])[i].nil? } }
    RSpec.describe "arrays" do
      it { expect([4,5]).to framed_at(-3,4) }
      it { expect([]).not_to framed_at(1,2) }
      it { expect([nil]).to trailing(-9) }
      it { expect([4]).to joined(-2) }
      it { expect([]).not_to joined(-1) }
    end
  RUBY

  def test_live_builds
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","build_spec.rb"),SRC)
      out = File.join(root,"out")
      capture_io { assert_equal 0,RailsFormal::GenAudit.run(["--app",root,"--out",out,"--runtime"]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal ["proved"]*3,doc["units"].first["methods"].map { |m| m["status"] }
      assert_equal ["passed"]*5,doc["runtime"]["examples"].values
      assert_equal 5,File.read(File.join(out,"instances0.lean")).scan(/^theorem observedMatcher/).size
    end
  end

  def test_borrowed_array_cannot_be_modified
    input = [:getlocal_WC_0,3]
    append = [[:putobject,7],[:pushtoarray,1]]
    decoder = RailsFormal::GenArray
    assert_nil decoder.build_ops([input,*append],1)
    assert_nil decoder.build_ops([input,[:splatarray,false],*append],1)
    assert_nil decoder.build_ops([input,input,[:concattoarray]],1)
    assert_nil decoder.build_ops([input,[:newarray,3]],1)
    assert_equal [["input"],["lit",7]],decoder.build_ops([input,[:splatarray,true],*append],1)
  end

  def test_wrong_literal_does_not_prove
    scan = RailsFormal::GenSourceAudit.new
    scan.scan("def f(xs) = [0,*xs,1][-1] == 1","f.rb")
    row,_,code = scan.proofs.fetch(0)
    code.last.last[1] = 2
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(scan,dir)
      assert_equal "unknown",row["status"]
    end
  end

  def test_no_mutation_or_arbitrary_coercion

    ['(xs << 1)','[*xs.to_a,2]','[xs,nil]','[1,*other]','(xs + ["a"])'].each do |expr|
      scan = RailsFormal::GenSourceAudit.new
      scan.scan("def f(xs,other) = #{expr}[0].nil?","bad.rb")
      assert_empty scan.proofs
    end
  end
end
