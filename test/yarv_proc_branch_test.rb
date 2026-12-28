require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/yarv_source_bridge"

class YarvProcBranchTest < Minitest::Test
  B = RailsFormal::YarvSourceBridge

  def test_decisions
    examples = {
      "(a > 0 || b > 0) && a < b ? 1 : 0" => ->(a,b) { b.positive? && a < b ? 1 : 0 },
      "a > 0 && b > 0" => ->(a,b) { [a,b].min.positive? },
      "a > 0 || b > 0" => ->(a,b) { [a,b].max.positive? },
      "a > 0 && b" => ->(a,b) { a.positive? ? b : false },
      "a > 0 && b > 0 ? a : b" => ->(a,b) { [a,b].min.positive? ? a : b },
      "a > 0 || b > 0 ? a : b" => ->(a,b) { [a,b].max.positive? ? a : b },
      "a > 0 || b > 0 && a < b ? 1 : 0" => ->(a,b) { [a,b].max.positive? ? 1 : 0 },
      "a > 0 && a < b || b < 0 ? 1 : 0" => ->(a,b) { b.negative? || (1...b).cover?(a) ? 1 : 0 },
      "a > b ? a-b : b-a" => ->(a,b) { (a-b).abs },
      "if a == 1 then b elsif a == 2 then b+1 else b+2 end" => ->(a,b) { b+{1=>0,2=>1}.fetch(a,2) },
      "unless a < b then a else b end" => ->(a,b) { [a,b].max },
      "a > 0 ? (b > 0 ? 1 : -1) : 0" => ->(a,b) { a.positive? ? (b.positive? ? 1 : -1) : 0 }
    }
    Dir.mktmpdir do |dir|
      examples.each do |body,oracle|
        result = B.analyze(params:%w[a b],body:body,dir:dir)
        assert_equal "proved",result["status"],result.dig("certificate","diagnostic") || body
        assert_includes File.read(File.join(dir,"source_yarv.lean")),"theorem rawSourceReturns"
        fn = RubyVM::InstructionSequence.compile("proc { |a,b| #{body} }",peephole_optimization:false).eval
        [-2**72,-1,0,1,2,3,2**72].repeated_permutation(2) do |a,b|
          assert_equal oracle.call(a,b),fn.call(a,b)
        end
      end
    end
  end

  def test_branch_mutations
    Dir.mktmpdir do |dir|
      r = B.analyze(params:%w[a b],body:"a > b ? a-b : b-a",dir:dir)
      assert_equal "proved",r["status"]
      proof = File.read(File.join(dir,"source_yarv.lean"))
      [[/\.branchunless \d+/,".branchunless 0"],[/\.jump \d+/,".jump 0"],
       [/\.pop/,".nop"],[/\.mark \d+/,".mark 0"]].each_with_index do |(pattern,replacement),i|
        altered = proof.sub(/^def rawBlock .*$/) { |line| line.sub(pattern,replacement) }
        refute_equal proof,altered
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad#{i}.lean",altered)["status"]
      end
    end
  end

  def test_branch_mutations_or
    Dir.mktmpdir do |dir|
      r = B.analyze(params:%w[a b],body:"a > 0 || b > 0",dir:dir)
      assert_equal "proved",r["status"]
      proof = File.read(File.join(dir,"source_yarv.lean"))
      [[/\.dup/,".nop"],[/\.branchif \d+/,".branchif 0"],
       [/\.pop/,".nop"]].each_with_index do |(pattern,replacement),i|
        altered = proof.sub(/^def rawBlock .*$/) { |line| line.sub(pattern,replacement) }
        refute_equal proof,altered
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad#{i}.lean",altered)["status"]
      end
    end
  end
end
