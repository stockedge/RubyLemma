# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_nested_matcher"
require_relative "../lib/rails_formal/gen_boundary_proposal"

class GenBoundaryProposalTest < Minitest::Test
  def test_tighten_and_relax_with_verified_counterexamples
    [["v==38761",">",[4,1,-1],[38761,38765]],
     ["n==-104",">=",[3,1,-1],[-108,-104]]].each do |guard,comparison,initial,witness|
      other = comparison == ">" ? ">=" : ">"
      source = "RSpec::Matchers.define(:probe) { |n| match { |v| a=v+4; if #{guard} then a#{comparison}n else a#{other}n end } }"
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      rows = (-2..2).to_a.product([-1,0,1]).map do |x,d|
        n = x+4+d
        [[x,n],receiver.probe(n).matches?(x)]
      end
      text = RailsFormal::GenNestedMatcher.certificate(source,nil)
      original = Marshal.dump(rows)
      calls = 0
      Dir.mktmpdir do |dir|
        result = RailsFormal::GenBoundaryProposal.refine(text,rows,2,dir,1) do |_|
          calls += 1
          initial
        end
        assert_equal "proved",result["status"],result.inspect[0,600]
        assert_equal 1,calls
        evidence = result.fetch("history").first.fetch("counterexample")
        assert_equal "proved",evidence["status"]
        assert_equal witness,evidence["inputs"]
        assert_equal receiver.probe(witness.last).matches?(witness.first),evidence["actual"]
        assert_equal original,Marshal.dump(rows)
      end
    end
  end

  def test_one_witness_does_not_prove_the_adjusted_slice
    source = "RSpec::Matchers.define(:probe) { |n| match { |v| a=v+4; if v==215 then a>n+2 else a>=n end } }"
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    rows = [[[0,4],true],[[0,5],false],[[215,219],false]]
    adjusted = RailsFormal::GenBoundaryProposal.adjust(text,[4,1,-1],rows.last)
    refute_nil adjusted
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenNestedLaw.check(text,rows,2,adjusted,dir,2)
      assert_equal "proved",result.dig("instances","status")
      assert_equal "unknown",result["status"]
      evidence = result.fetch("counterexample")
      assert_equal "proved",evidence["status"]
      x,n = evidence.fetch("inputs")
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      assert_equal evidence["actual"],receiver.probe(n).matches?(x)
      refute_equal evidence["predicted"],evidence["actual"]
    end
  end

  def test_second_witness_locates_distant_threshold_in_both_directions
    [173,-59].each do |offset|
      source = "RSpec::Matchers.define(:probe) { |n| match { |v| a=v+4; if v==215 then a>=n+(#{offset}) else a>=n end } }"
      text = RailsFormal::GenNestedMatcher.certificate(source,nil)
      rows = [[[0,4],true],[[0,5],false],[[1,5],true]]
      calls = 0
      Dir.mktmpdir do |dir|
        result = RailsFormal::GenBoundaryProposal.refine(text,rows,2,dir,3) do |_|
          calls += 1
          [4,1,-1]
        end
        assert_equal "proved",result["status"],result.inspect[0,300]
        assert_equal 1,calls
        assert_equal 2,result["history"].size
        receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
        result["history"].each do |attempt|
          evidence = attempt.fetch("counterexample")
          x,n = evidence.fetch("inputs")
          assert_equal "proved",evidence["status"]
          assert_equal 215,x
          assert_equal evidence["actual"],receiver.probe(n).matches?(x)
        end
        assert receiver.probe(219-offset).matches?(215)
        refute receiver.probe(220-offset).matches?(215)
      end
    end
  end

  def test_two_dormant_guards_preserve_both_repairs
    source = "RSpec::Matchers.define(:probe) { |n| match { |v| a=v+4; if v==215 then a>n elsif v==-309 then a+1>=n else a>=n end } }"
    receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    rows = (-2..2).to_a.product([-1,0,1]).map { |x,d| [[x,x+4+d],d<=0] }
    calls = 0
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenBoundaryProposal.refine(text,rows,2,dir,5) do |_|
        calls += 1
        [4,1,-1]
      end
      assert_equal "proved",result["status"],result.inspect[0,350]
      assert_equal 1,calls
      evidence = result["history"].map { |r| r.fetch("counterexample") }
      assert_equal [[-309,-304],[215,219]],evidence.map { |e| e["inputs"] }.sort
      evidence.each do |e|
        assert_equal "proved",e["status"]
        x,n = e["inputs"]
        assert_equal e["actual"],receiver.probe(n).matches?(x)
      end
      assert_equal 15,rows.size
    end
  end

  def test_overlapping_guards_obey_matcher_order
    arms = ["v==215 then a>m","n==-309 then a+1>=m"]
    rows = (-2..2).to_a.product([-1,1],[-1,0,1]).map { |x,n,d| [[x,n,x+4+d],d<=0] }
    arms.permutation.each_with_index do |order,i|
      source = "RSpec::Matchers.define(:probe) { |n,m| match { |v| a=v+4; if #{order.join(' elsif ')} else a>=m end } }"
      text = RailsFormal::GenNestedMatcher.certificate(source,nil)
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      assert_equal i==1,receiver.probe(-309,219).matches?(215)
      calls = 0
      Dir.mktmpdir do |dir|
        result = RailsFormal::GenBoundaryProposal.refine(text,rows,3,dir,i) do |_|
          calls += 1
          [4,1,0,-1]
        end
        assert_equal "proved",result["status"],result.inspect[0,400]
        assert_equal 1,calls
        assert_equal 2,result["history"].size
        result["history"].each do |prior|
          proof = prior.fetch("counterexample")
          x,n,m = proof.fetch("inputs")
          assert_equal "proved",proof["status"]
          assert_equal proof["actual"],receiver.probe(n,m).matches?(x)
        end
      end
    end
  end

  def test_three_distant_exceptions_in_one_proposal
    source = "RSpec::Matchers.define(:probe) { |n| match { |v| a=v+4; if v==215 then a>n elsif v==-309 then a+13>=n elsif v==991 then a>=n+75 else a>=n end } }"
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
    rows = (-2..2).to_a.product([-1,0,1]).map { |x,d| [[x,x+4+d],d<=0] }
    calls = 0
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenBoundaryProposal.refine(text,rows,2,dir,6) do |_|
        calls += 1
        [4,1,-1]
      end
      assert_equal "proved",result["status"],result.inspect[0,320]
      assert_equal 1,calls
      assert_equal 1,result["history"].size
      assert_equal "proved",result.dig("history",0,"counterexample","status")
      [[215,218],[-309,-292],[991,920],[992,996]].each do |x,edge|
        assert receiver.probe(edge).matches?(x)
        refute receiver.probe(edge+1).matches?(x)
      end
    end
  end

  def test_integer_stride_and_negative_boundaries
    source="RSpec::Matchers.define(:probe) { |n| match { |v| a=v*2+4; if v==215 then a>=n*3+8 elsif v==-309 then a+13>=n*3 elsif v==991 then a>=n*3+75 else a>=n*3 end } }"
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    refute_nil text
    receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
    [[215,142],[-309,-201],[991,637],[992,662]].each do |x,edge|
      assert receiver.probe(edge).matches?(x)
      refute receiver.probe(edge+1).matches?(x)
    end
    rows = (-6..6).to_a.product((-4..4).to_a).map { |x,n| [[x,n],x*2+4>=n*3] }
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenBoundaryProposal.refine(text,rows,2,dir,7) { [4,2,-3] }
      assert_equal "proved",result["status"],result.inspect[0,320]
      assert_equal "proved",result.dig("history",0,"counterexample","status")
    end
  end

  def test_all_axes_guarded_with_an_overridden_point
    source="RSpec::Matchers.define(:probe) { |n| match { |v| a=v*2+4; if v==215 then a>=n*3+8 elsif n==144 then a+13>=n*3 elsif v==991 then a>=n*3+75 else a>=n*3 end } }"
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
    [[207,false],[208,true],[214,true],[215,false],[216,true]].each do |x,label|
      assert_equal label,receiver.probe(144).matches?(x)
    end
    rows = (-6..6).to_a.product((-4..4).to_a).map { |x,n| [[x,n],x*2+4>=n*3] }
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenBoundaryProposal.refine(text,rows,2,dir,8) { [4,2,-3] }
      assert_equal "proved",result["status"],result.inspect[0,320]
      assert_equal 1,result["history"].size
      assert_equal "proved",result.dig("history",0,"counterexample","status")
    end
  end

  def test_reverse_intercept_limits_and_stride
    proposal = RailsFormal::GenBoundaryProposal
    [-1_000_000,1_000_000].each do |edge|
      model = "def nestedModel (x n : Int) : Option Bool := some (decide (2*n <= (#{edge} : Int)))"
      rows = [[[0,edge/2],true],[[0,edge/2+1],false]]
      candidate = proposal.batch(model,[0,1,2],rows,[[0,0]])
      rule = candidate.fetch("or").first.fetch("and").last
      assert_equal [-1,-2],rule.drop(1)
      assert_includes edge..[edge+1,1_000_000].min,rule.first
      outside = edge + (edge.positive? ? 2 : -2)
      assert_nil proposal.batch(model.sub(edge.to_s,outside.to_s),[0,1,2],[],[[0,0]])
    end
  end

  def test_reverse_threshold_and_forward_guards
    source="RSpec::Matchers.define(:probe) { |n| match { |v| a=v+4; if v==215 then a<=n+8 elsif v==-309 then a>n+1 elsif v==991 then a>=n+75 else a>=n end } }"
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
    refute receiver.probe(210).matches?(215)
    assert receiver.probe(211).matches?(215)
    assert receiver.probe(-307).matches?(-309)
    refute receiver.probe(-306).matches?(-309)
    rows = (-4..4).to_a.product([0,1]).map { |x,d| [[x,x+4+d],d.zero?] }
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenBoundaryProposal.refine(text,rows,2,dir,12) { [4,1,-1] }
      assert_equal "proved",result["status"],result.inspect[0,320]
      assert_equal "proved",result.dig("history",0,"counterexample","status")
    end
  end

  def test_constant_slices_and_moving_boundary
    source="RSpec::Matchers.define(:probe) { |n| match { |v| a=v+4; if v==215 then a<a elsif v==-309 then n>=n elsif v==991 then a>=n+75 else a>=n end } }"
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
    [-10**15,0,10**15].each do |n|
      refute receiver.probe(n).matches?(215)
      assert receiver.probe(n).matches?(-309)
    end
    assert receiver.probe(920).matches?(991)
    refute receiver.probe(921).matches?(991)
    rows = (-4..4).to_a.product([0,1]).map { |x,d| [[x,x+4+d],d.zero?] }
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenBoundaryProposal.refine(text,rows,2,dir,9) { [4,1,-1] }
      assert_equal "proved",result["status"],result.inspect[0,320]
      assert_equal "proved",result.dig("history",0,"counterexample","status")
    end
  end

  def test_replacement_linear_proposal_can_still_repair_constant_guard
    source = "RSpec::Matchers.define(:probe) { |n| match { |v| a=v+4; if v==215 then a<a else a>=n end } }"
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    rows = (-4..4).to_a.product([0,1]).map { |x,d| [[x,x+4+d],d.zero?] }
    candidates = [{"eq"=>[[4],[1,0],[-1,1]]},[4,1,-1]]
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenBoundaryProposal.refine(text,rows,2,dir,11) { candidates.shift }
      assert_equal "proved",result["status"],result.inspect[0,320]
      assert_equal 2,result["history"].size
      assert result["history"].all? { |r| r.dig("counterexample","status") == "proved" }
    end
  end

  def test_constant_probe_cannot_hide_an_isolated_exception
    source = "RSpec::Matchers.define(:probe) { |n| match { |v| a=v+4; if v==215 then n+1==18 else a>=n end } }"
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
    assert receiver.probe(17).matches?(215)
    refute receiver.probe(16).matches?(215)
    rows = [[[0,4],true],[[0,5],false],[[215,0],false]]
    proposal = RailsFormal::GenBoundaryProposal
    candidate = proposal.batch(text,[4,1,-1],rows,proposal.equality_guards(text))
    refute_nil candidate
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenNestedLaw.check(text,rows,2,candidate,dir,10)
      refute_equal "proved",result["status"]
      assert_equal "proved",result.dig("instances","status")
      assert_equal "proved",result.dig("counterexample","status")
      assert_equal [215,17],result.dig("counterexample","inputs")
      repaired = proposal.refine(text,rows.take(2),2,dir,13) { [4,1,-1] }
      assert_equal "proved",repaired["status"],repaired.inspect[0,300]
      assert_equal [215,17],repaired.dig("history",1,"counterexample","inputs")
    end
  end

  def test_adjacent_overrides_at_upper_limit
    text = <<~LEAN
      def nestedModel (x n : Int) : Option Bool :=
        if x == 500000 then some (decide (n <= 3))
        else if x == 500001 then some (decide (n <= 4))
        else if n == 0 then some (decide (x >= 500000))
        else some (decide (2*x >= n))
    LEAN
    guards = [[0,500000],[0,500001],[1,0]]
    rows = [[[499999,0],false],[[500000,0],true],[[500001,0],true],[[500002,0],true]]
    proposal = RailsFormal::GenBoundaryProposal
    candidate = proposal.batch(text,[0,2,-1],rows,guards)
    assert_equal [-1000000,2,-1],candidate.fetch("or")[2].fetch("and").last
    assert_nil proposal.batch(text,[0,2,-1],rows+[[[500002,0],false]],guards)
  end

  def test_steps_preserve_guards_and_span_reachable_scores
    proposal = RailsFormal::GenBoundaryProposal
    [-6,-3,0,2,4].repeated_permutation(2) do |a,b|
      result = proposal.score_step([a,1,b],[1])
      if a.zero? && b.zero?
        assert_nil result
        next
      end
      stride,(x,y,z) = result
      assert_equal 0,y
      assert_equal a.gcd(b),stride
      assert_equal stride,a*x+b*z
    end
    text = "def nestedModel (x n m : Int) : Option Bool := some (decide (x + 4*n - 6*m >= 1000000))"
    rows = [[[1,250000,0],true],[[1,249999,0],false]]
    candidate = proposal.batch(text,[0,1,4,-6],rows,[[0,1]])
    assert_includes candidate.inspect,"[-1000000, 1, 4, -6]"
  end

  def test_batch_limits_and_missing_transitions
    proposal = RailsFormal::GenBoundaryProposal
    guards = (0..6).map { |i| [0,i] }
    text = "def nestedModel (x n : Int) : Option Bool := some (decide (n <= x + 1000000))"
    rows = [[[0,1000000],true],[[1,1000002],false]]
    candidate = proposal.batch(text,[0,1,-1],rows,guards)
    assert_equal 8,candidate.fetch("or").size
    assert_nil proposal.batch(text,[0,1,-1],rows,guards+[[0,7]])
    assert_nil proposal.batch(text,[0,1,-2],rows,guards)
    assert_nil proposal.batch(text.sub("1000000","1000001"),[0,1,-1],rows,guards)
    assert_nil proposal.batch(text,[0,1,-1],rows+[[[0,1000000],false]],guards)
  end

  def test_repair_order_and_overlapping_axes
    proposal = RailsFormal::GenBoundaryProposal
    text = "theorem nestedMatcherTranslation : x = (15 : Int) / x = (-21 : Int) / x1 = (70 : Int) := by"
    rows = [[[15,19],false],[[-21,-16],true]]
    candidates = [rows,rows.reverse].map do |ordered|
      repairs = {}
      first = proposal.adjust(text,[4,1,-1],ordered.first,repairs:repairs)
      refute_nil first
      both = proposal.adjust(text,[4,1,-1],ordered.last,rows:rows,repairs:repairs)
      refute_nil both
      snapshot = Marshal.dump(repairs)
      assert_nil proposal.adjust(text,[4,1,-1],[[66,70],false],repairs:repairs)
      assert_nil proposal.adjust(text,[4,1,-1],[[15,70],true],repairs:repairs)
      assert_equal snapshot,Marshal.dump(repairs)
      both
    end
    assert_equal candidates.first,candidates.last
  end

  def test_no_transition_or_inconsistent_slice
    proposal = RailsFormal::GenBoundaryProposal
    model = "def nestedModel (x n : Int) : Option Bool := some false"
    assert_nil proposal.transition_distance(model,[4,1,-1],[37,41],false,0)
    assert_nil proposal.transition_distance(model,[4,1,-2],[37,41],false,0)
    guard = "theorem nestedMatcherTranslation : x = (37 : Int) := by"
    rows = [[[37,42],true],[[37,41],false]]
    assert_nil proposal.adjust(guard,[4,1,-1],rows.last,rows:rows)
  end

  def test_no_arbitrary_exception_without_guard
    assert_nil RailsFormal::GenBoundaryProposal.adjust("",[4,1,-1],[[37,41],false])
    guard = "theorem nestedMatcherTranslation : x = (37 : Int) := by"
    assert_nil RailsFormal::GenBoundaryProposal.adjust(guard,[4,1,-1],[[38,42],false])
    assert_nil RailsFormal::GenBoundaryProposal.adjust(guard,[4,1,-1],[[37,41],true])
    assert_nil RailsFormal::GenBoundaryProposal.adjust(guard,{"eq"=>[[1,0]]},[[37,41],false])
  end
end
