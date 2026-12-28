require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/yarv_source_bridge"

class YarvProcLocalsTest < Minitest::Test
  B = RailsFormal::YarvSourceBridge

  def test_uninitialized_or_unsupported_rhs
    Dir.mktmpdir do |dir|
      ["x = x + 1; x", "x = a.to_s; x", "if a > b then x = a; x else x end"].each do |body|
        assert_equal "unknown",B.analyze(params:%w[a b],body:body,dir:dir)["status"],body
      end
      assert_empty Dir.children(dir)
    end
  end

  def test_local_assignments_preceding_return
    examples = {
      "d = a - b; a = d * d; a > 0 ? a : b" => ->(a,b) { a == b ? b : (a-b)**2 },
      "ok = a > b; ok ? a : b" => ->(a,b) { [a,b].max },
      "if a > b then x = a-b; x else y = b-a; y end" => ->(a,b) { (a-b).abs },
      "x = a + b; y = a - b; x - y" => ->(a,b) { b + b },
      "x = a - b; y = b + 1; x + y" => ->(a,b) { a + 1 },
      "a = a + b; b = a - b; a + b" => ->(a,b) { a + a + b },
      "x = a + b; x" => ->(a,b) { [a,b].sum }
    }
    Dir.mktmpdir do |dir|
      examples.each do |body,oracle|
        result = B.analyze(params:%w[a b],body:body,dir:dir)
        assert_equal "proved",result["status"],result.dig("certificate","diagnostic") || body
        proof = File.read(File.join(dir,"source_yarv.lean"))
        assert_includes proof,"theorem rawSourceReturns"
        assert_includes proof,"else YarvVal.nilVal" if result["instructions"].any? { |op| op["op"] == "setlocal" && op["idx"] >= 2 }
        assert_match(/\.setlocal_WC_0 \d+/,proof)
        fn = RubyVM::InstructionSequence.compile("proc { |a,b| #{body} }",peephole_optimization:false).eval
        [-2**72,-1,0,1,2,3,2**72].repeated_permutation(2) do |a,b|
          assert_equal oracle.call(a,b),fn.call(a,b),"#{body} at #{[a,b].inspect}"
        end
      end
    end
  end

  def test_malformed_rawblock_setlocal_slot_mutation
    Dir.mktmpdir do |dir|
      r = B.analyze(params:%w[a b],body:"x = a + b; x",dir:dir)
      assert_equal "proved",r["status"],r.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,"source_yarv.lean"))
      assert_match(/\.setlocal_WC_0 \d+/,proof)
      pattern = /\.setlocal_WC_0 \d+/
      [0,4].each do |slot|
        altered = proof.sub(/^def rawBlock .*$/) { |line| line.sub(pattern,".setlocal_WC_0 #{slot}") }
        refute_equal proof,altered
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_slot#{slot}.lean",altered)["status"]
      end
    end
  end
end
