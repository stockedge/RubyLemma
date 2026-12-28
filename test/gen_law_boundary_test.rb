# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_nested_matcher"
require_relative "../lib/rails_formal/gen_law_boundary"

class GenLawBoundaryTest < Minitest::Test
  def test_unobserved_guard_at_candidate_boundary
    source = "RSpec::Matchers.define(:probe) { |n| match { |v| a=v+4; if v==38761 then a>n else a>=n end } }"
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    samples = (-2..2).to_a.product([-1,0,1]).map { |x,d| [[x,x+4+d],d<=0] }
    receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
    samples.each { |(v,n),actual| assert_equal actual,receiver.probe(n).matches?(v) }
    assert_equal false,receiver.probe(38765).matches?(38761)
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenNestedLaw.check(text,samples,2,[4,1,-1],dir,17)
      assert_equal "unknown",result["status"]
      assert_equal "proved",result.dig("instances","status")
      evidence = result.fetch("counterexample")
      assert_equal "proved",evidence["status"],evidence.inspect
      assert_equal [38761,38765],evidence["inputs"]
      assert_equal [false,true],evidence.values_at("actual","predicted")
    end
  end

  def test_model_boundary_budget_and_negative_constants
    model = "theorem nestedMatcherTranslation (x : Int) : nestedModel x = some (decide (x < (-731 : Int))) := by"
    samples = [[[0],false],[[1],false]]
    points = RailsFormal::GenNestedLaw.model_boundary_vectors(model,samples,[0,1],3)
    assert_equal [[-731],[-732],[-730]],points
    assert_equal [[-731]],RailsFormal::GenNestedLaw.model_boundary_vectors(model,samples,[0,1],1)
    assert_empty RailsFormal::GenNestedLaw.model_boundary_vectors("",samples,[0,1],3)
    assert_equal [[[0],false],[[1],false]],samples
  end

  def test_affine_root_hints_exclude_non_linear_or_ambiguous_terms
    require_relative "../lib/rails_formal/gen_affine_guards"
    roots = RailsFormal::GenAffineGuards
    assert_equal [[1,-7]],roots.roots("decide ((x1 + (4 : Int)) = (((2 : Int) * x1) + (11 : Int)))")
    assert_empty roots.roots("decide ((x * x) = (4 : Int))")
    assert_empty roots.roots("decide ((x + x1) = (4 : Int))")
    assert_empty roots.roots("decide (x = x)")
    assert_empty roots.roots("decide ((x + (1 : Int)) = (1000002 : Int))")
  end

  def test_cross_guard_with_computed_integer_root
    model = "theorem nestedMatcherTranslation (x x1 : Int) : nestedModel x x1 = some " \
      "((decide (x = (215 : Int))) && (decide (((x1 * (-3 : Int)) + (37 : Int)) = (50863 : Int)))) := by"
    rows = [[[1,0],true]]
    points = RailsFormal::GenNestedLaw.model_boundary_vectors(model,rows,[4,1,-1],4)
    assert_includes points,[215,-16942]
    assert_operator points.size,:<=,4
    refute_includes RailsFormal::GenNestedLaw.model_boundary_vectors(model.sub("50863","50864"),rows,[4,1,-1],4),[215,-16942]
  end

  def test_small_polynomials_against_exhaustive_grid
    # The root bound is at most four for these nonconstant polynomials.
    (-3..3).to_a.repeated_permutation(5) do |c|
      next if c.drop(1).all?(&:zero?)
      expected = (-6..6).select do |x|
        a,b = [x,x+1].map { |y| c.each_with_index.sum { |k,i| k*y**i } }
        a.zero? || a*b<0
      end
      assert_equal expected,RailsFormal::GenLawBoundary.crossings(c),c.inspect
    end
  end

  def test_integer_polynomial_boundaries
    random = Random.new(401)
    [[0,0,1],[16,-32,24,-8,1],[-36,0,13,0,-1],[1,-2,1]].concat(
      Array.new(120) { Array.new(random.rand(3..5)) { random.rand(-8..8) } }
    ).each do |coeff|
      next if coeff.drop(1).all?(&:zero?)
      points = RailsFormal::GenLawBoundary.crossings(coeff)
      values = (-12..12).map { |x| coeff.each_with_index.sum { |c,i| c*x**i } }
      values.each_cons(2).with_index(-12) do |(a,b),x|
        assert_includes points,x,coeff.inspect if a.zero? || a*b<0
      end
    end
    big = 10**40+1
    assert_includes RailsFormal::GenLawBoundary.crossings([big*big,-2*big,1]),big
  end

  def test_distant_quartic_guard
    source = "RSpec::Matchers.define(:probe) { |n| match { |v| a=v+0; a>=n } }"
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    rows = (-3..3).to_a.product([-1,0,1]).map { |x,n| [[x,n],x>=n] }
    wrong = {"and"=>[[0,1,-1],{"ge"=>[[999999],[-1,0,0,0,0]]}]}
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenLawBoundary.refine(text,rows,2,dir,1) do |samples|
        samples.size == rows.size ? wrong : [0,1,-1]
      end
      assert_equal "proved",result["status"],result.inspect
      evidence = result.fetch("history").first.fetch("boundary_search")
      assert_equal "proved",evidence["status"]
      x,n = evidence.fetch("inputs")
      assert_operator x**4,:>,999999
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      assert_equal true,receiver.probe(n).matches?(x)
      assert_equal false,evidence.fetch("predicted")
    end
  end

  def test_coupled_polynomial_substitution
    random = Random.new(402)
    100.times do
      seed,step = Array.new(2) { Array.new(4) { random.rand(-6..6) } }
      poly = Array.new(9) { [random.rand(-8..8)] + Array.new(random.rand(0..4)) { random.rand(4) } }
      coefficients = RailsFormal::GenLawBoundary.along_line(poly,seed,step)
      (-4..4).each do |t|
        point = seed.zip(step).map { |a,b| a+t*b }
        expected = poly.sum { |c,*indices| c*point.values_at(*indices).reduce(1,:*) }
        assert_equal expected,coefficients.each_with_index.sum { |c,i| c*t**i }
      end
    end
  end

  def test_coupled_boundary
    source = "RSpec::Matchers.define(:probe) { |n| match { |v| a=n*2; v==a } }"
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    rows = (-3..3).to_a.product([-1,0,1]).map { |x,n| [[x,n],x==2*n] }
    correct = {"eq"=>[[1,0],[-2,1]]}
    wrong = {"and"=>[correct,{"ge"=>[[999999],[-1,0,0]]}]}
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenNestedLaw.refine(text,rows,2,dir,2) do |samples|
        samples.size == rows.size ? wrong : correct
      end
      assert_equal "proved",result["status"],result.inspect
      evidence = result.fetch("history").first.fetch("boundary_search")
      assert_equal "proved",evidence["status"]
      x,n = evidence.fetch("inputs")
      assert_equal 2*n,x
      assert_operator x*x,:>,999999
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      assert_equal true,receiver.probe(n).matches?(x)
      assert_equal false,evidence.fetch("predicted")
    end
  end

  def test_sparse_guard_directions
    poly = [[3,0],[3,0],[-4,1],[8,2],[-6],[5,3],[-5,3]]
    rows = [[[1,0,0,10],false],[[0,0,0,10],true]]
    lines = RailsFormal::GenLawBoundary.enum_for(:guard_lines,rows,[poly]).to_a
    assert_equal 3,lines.size
    lines.each do |seed,step|
      assert_equal [1,0,0,10],seed
      assert_equal 1,step.reduce(0,:gcd)
      assert_equal 0,step.last
      assert_equal 0,6*step[0]-4*step[1]+8*step[2]
    end
  end

  def test_sparse_shifted_guard
    source = "RSpec::Matchers.define(:probe) { |n| match { |v| a=n*7+1; v==a } }"
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    rows = (-2..2).to_a.product([-1,0,1]).map { |x,n| [[x,n],x==7*n+1] }
    assert_equal 1,rows.count(&:last)
    correct = {"eq"=>[[2,0],[-14,1],[-2]]}
    wrong = {"and"=>[correct,{"ge"=>[[999999],[-1,0,0]]}]}
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenNestedLaw.refine(text,rows,2,dir,3) do |samples|
        samples.size == rows.size ? wrong : {"eq"=>[[1,0],[-7,1],[-1]]}
      end
      assert_equal "proved",result["status"],result.inspect
      evidence = result.fetch("history").first.fetch("boundary_search")
      assert_equal "proved",evidence["status"]
      x,n = evidence.fetch("inputs")
      assert_equal 7*n+1,x
      assert_operator x*x,:>,999999
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      assert_equal true,receiver.probe(n).matches?(x)
      assert_equal false,evidence.fetch("predicted")
    end
  end

  def test_joint_guard_directions
    random = Random.new(405)
    100.times do
      width = random.rand(3..8)
      rows = (1...width).map do |i|
        {0=>random.rand(-50..50),i=>random.rand(1..50)}
      end
      rows << rows.first.transform_values { |v| -2*v }
      basis = RailsFormal::GenLawBoundary.joint_steps(rows.shuffle(random: random),width)
      assert_equal 1,basis.size
      step = basis.first
      assert_equal 1,step.reduce(0,:gcd)
      rows.each { |row| assert_equal 0,row.sum { |i,c| step.fetch(i)*c } }
      assert_empty RailsFormal::GenLawBoundary.joint_steps(rows+[{0=>1}],width)
    end
  end

  def test_joint_guard_refinement
    source = "RSpec::Matchers.define(:probe) { |n,m| match { |v| a=n*3; v==a && n==m } }"
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    rows = (-1..1).to_a.repeated_permutation(3).map { |x,n,m| [[x,n,m],x==3*n && n==m] }
    correct = {"and"=>[{"eq"=>[[1,0],[-3,1]]},{"eq"=>[[1,1],[-1,2]]}]}
    wrong = {"and"=>correct["and"]+[{"ge"=>[[999999],[-1,0,0]]}]}
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenNestedLaw.refine(text,rows,3,dir,4) do |samples|
        samples.size == rows.size ? wrong : correct
      end
      assert_equal "proved",result["status"],result.inspect
      evidence = result.fetch("history").first.fetch("boundary_search")
      assert_equal "proved",evidence["status"]
      x,n,m = evidence.fetch("inputs")
      assert_equal [3*n,n],[x,m]
      assert_operator x*x,:>,999999
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      assert_equal true,receiver.probe(n,m).matches?(x)
      assert_equal false,evidence.fetch("predicted")
    end
  end

  def test_curved_vectors_are_exact_integer_points
    search = RailsFormal::GenLawBoundary
    rows = [[[0,0],true]]
    (2..4).each do |degree|
      law = {"and"=>[{"eq"=>[[1,0],[-1]+[1]*degree]},{"ge"=>[[987654],[-1,0]]}]}
      points = search.curved_vectors(rows,law,96)
      assert points.any? { |x,_| x>987654 }
      assert points.all? { |x,n| x==n**degree }
      refute_includes points,[0,0]
      assert_equal points.uniq,points
    end
    impossible = {"eq"=>[[2,0],[-2,1,1],[1]]}
    assert_empty search.curved_vectors([[[1,1],false]],impossible,96)
  end

  def test_curved_guard
    source = "RSpec::Matchers.define(:probe) { |n| match { |v| a=n*n; v==a } }"
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    rows = (-2..2).to_a.product((-2..2).to_a).map { |x,n| [[x,n],x==n*n] }
    correct = {"eq"=>[[1,0],[-1,1,1]]}
    wrong = {"and"=>[correct,{"ge"=>[[987654],[-1,0]]}]}
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenNestedLaw.refine(text,rows,2,dir,5) do |samples|
        samples.size == rows.size ? wrong : correct
      end
      assert_equal "proved",result["status"],result.inspect
      evidence = result.fetch("history").first.fetch("boundary_search")
      assert_equal "proved",evidence["status"]
      x,n = evidence.fetch("inputs")
      assert_equal n*n,x
      assert_operator x,:>,987654
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      assert_equal true,receiver.probe(n).matches?(x)
      assert_equal false,evidence.fetch("predicted")
    end
  end

  def test_extra_condition
    source = "RSpec::Matchers.define(:probe) { |n,low| match { |v| base=v**2; n==1 && base**n>=low } }"
    text = RailsFormal::GenNestedMatcher.certificate(source,nil)
    samples = (-3..3).to_a.product((-1..4).to_a,[-1,0,1]).map do |x,n,d|
      [[x,n,x*x+d],n==1 && d<=0]
    end
    correct = {"and"=>[{"eq"=>[[1,1],[-1]]},{"ge"=>[[1,0,0],[-1,2]]}]}
    wrong = {"and"=>correct["and"]+[{"ge"=>[[1,2],[1]]}]}
    original = Marshal.load(Marshal.dump(samples))
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenLawBoundary.refine(text,samples,3,dir,0) do |rows|
        rows.size == samples.size ? wrong : correct
      end
      assert_equal original,samples
      evidence = result.fetch("history").first.fetch("counterexample")
      assert_equal "proved",evidence.fetch("status")
      x,n,low = evidence.fetch("inputs")
      assert_operator low,:<,-1
      receiver = Class.new { include RSpec::Matchers; class_eval(source) }.new
      assert_equal true,receiver.probe(n,low).matches?(x)
      assert_equal true,evidence.fetch("actual")
      assert_equal false,evidence.fetch("predicted")
      assert_equal "proved",result.dig("instances","status")
      assert_equal "proved",result["status"]
    end
  end

  def test_conditional_affine_boundary
    rows = [[[3,10],false]]
    vectors = RailsFormal::GenLawBoundary.vectors(rows,{"ge"=>[[-2,0,1],[7]]},12)
    assert_includes vectors,[3,1]
    assert_includes vectors,[3,2]
    assert_equal [],RailsFormal::GenLawBoundary.vectors(rows,{"eq"=>[[1,0,0]]},12)
    assert_equal 1,RailsFormal::GenLawBoundary.vectors(rows,[1,2,3],1).size
  end
end
