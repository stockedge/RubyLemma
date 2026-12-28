require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenEvalGuardsTest < Minitest::Test
  SOURCE = <<~'RUBY'
    def install(flag,other)
      if flag
        name = "first"
      elsif other
        name = "second"
      else
        name = "third"
      end
      unless flag
        k = 4
      else
        k = 7
      end
      eval("def #{name}(x) = x * #{k}")
    end
  RUBY

  def test_integer_steps_projection
    check_pair_projection("(x-y).succ.next","y.pred",[-2**80,-3,-1,0,1,4,2**80])
  end

  def test_complement_projection_against_cruby
    check_pair_projection("~(x-y)","(~y).succ",[-2**80,-3,-1,0,1,4,2**80])
    [["~"],["~","x",1],["~",nil]].each do |tree|
      refute RailsFormal::GenGuardProjection.valid?(tree)
    end
  end

  def test_magnitude_projection_against_cruby
    check_pair_projection("(x-y).abs","(y+1).magnitude",[-2**80,-3,-1,0,1,4,2**80])
    [["abs"],["abs","x",1],["abs",nil]].each do |tree|
      refute RailsFormal::GenGuardProjection.valid?(tree)
    end
  end

  def test_signed_operand_projection
    check_pair_projection("+(-(x-y))","-y",[-2**80,-1,0,1,2**80])
    %w[+@ -@].each do |op|
      assert RailsFormal::GenGuardProjection.valid?([op,"x"])
      refute RailsFormal::GenGuardProjection.valid?([op,"x",1])
    end
  end

  def test_unary_integer_guards_against_cruby
    %w[< <= > >= == !=].each do |op|
      check_partition("-x #{op} 2")
      check_partition("+(-(x + 2)) #{op} -3")
      check_partition("-((x + 1) / 3) #{op} 0")
    end
  end

  def test_affine_partitions_against_cruby
    [-5,-2,0,2,5].product(%w[< <= > >= == !=]).each do |a,op|
      check_partition("(x + 1) * #{a} #{op} 3")
    end
  end

  def test_quotient_partitions_against_cruby
    [-5,-2,2,5].product(%w[< <= > >= == !=]).each do |d,op|
      check_partition("(x + 1) / #{d} #{op} -1")
      check_partition("1 #{op} ((x / #{d}) - 1) / -2")
    end
  end

  def test_signed_modulo_partitions
    [-5,-2,2,5].product(%w[< <= > >= == !=]).each do |d,op|
      check_partition("x % #{d} #{op} -1")
      check_partition("((2*x + 1) / -3) % #{d} #{op} 1")
    end
  end

  def test_cross_projection_against_cruby
    check_pair_projection("(x + 1) % -3","(y - 2) % -5",(-6..6).to_a)
  end

  def test_nonlinear_projection_against_cruby
    check_pair_projection("(x + 1) * (y - 2)","x * x",(-6..6).to_a + [-2**100,2**100])
  end

  def check_pair_projection(left,right,inputs)
    probe = Struct.new(:binding)
    runtime = RailsFormal::GenGuardRuntime.new({})
    %w[< <= > >= == !=].each do |op|
      src = "def f(x,y); eval(#{left} #{op} #{right} ? '11' : '22'); end"
      instance = Class.new { class_eval(src) }.new
      scan = RailsFormal::GenSourceAudit.new
      scan.scan(src,"pair.rb")
      site = scan.units.first.fetch("dynamic").first
      groups = site.fetch("candidate_guards")
      keys = groups.flatten.flat_map(&:keys).uniq
      inputs.product(inputs).each do |x,y|
        observed = runtime.send(:tests,probe.new(binding),keys)
        hits = groups.each_index.select { |i| groups[i].any? { |g| g <= observed } }
        assert_equal 1,hits.size
        candidate = scan.units.fetch(site["candidates"].fetch(hits.first))
        assert_equal Digest::SHA256.hexdigest(instance.f(x,y).to_s),candidate.fetch("sha256")
      end
    end
  end

  def test_cross_projection_invalidation_and_rejection
    %w[x y].each do |var|
      scan = RailsFormal::GenSourceAudit.new
      scan.scan("def f(x,y); a = x < y ? 'a' : 'b'; #{var} = 1; eval(a); end","pair.rb")
      refute scan.units.first["dynamic"].first.key?("candidate_guards")
    end
    [["send","x",2],["/","x",0],["*","x",nil],["*","x",["send","y",2]],["%","x","y"],["-","x"]].each do |tree|
      assert_nil RailsFormal::GenGuardProjection.tree("expr:"+JSON.generate(tree))
    end
  end

  def test_assignment_invalidates_modulo_guard
    scan = RailsFormal::GenSourceAudit.new
    scan.scan('def f(x); a = x % 2 == 0 ? "a" : "b"; x = 1; eval(a); end',"assign.rb")
    site = scan.units.first["dynamic"].first
    assert_equal 2,site.fetch("candidates").size
    refute site.key?("candidate_guards")
  end

  def test_projection_parser_rejects_bad_operations
    ["x | % 0","x | / 0","x | send 1","x | % 3 extra","x | + 1 | "].each do |key|
      assert_nil RailsFormal::GenGuardProjection.parse(key)
    end
  end

  def check_partition(expr)
    src = "def f(x); eval(#{expr} ? '11' : '22'); end"
    klass = Class.new
    klass.class_eval(src)
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(src,"affine.rb")
    site = scan.units.first.fetch("dynamic").first
    (-9..9).each do |x|
      hits = site.fetch("candidate_guards").each_index.select do |i|
        site["candidate_guards"][i].any? do |g|
          g.all? do |key,v|
            expression,bound = key.split(" < ")
            name,*ops = expression.split(" | ")
            raise unless name == "x"
            value = ops.reduce(x) do |n,step|
              op,literal = step.split
              raise unless %w[+ * / %].include?(op)
              n.public_send(op,Integer(literal))
            end
            (value < Integer(bound)) == v
          end
        end
      end
      assert_equal 1,hits.size,[expr,x].inspect
      unit = scan.units.fetch(site.fetch("candidates").fetch(hits.first))
      assert_equal Digest::SHA256.hexdigest(klass.new.f(x).to_s),unit.fetch("sha256"),[expr,x].inspect
    end
  end

  def test_unsafe_operands_have_no_selection_certificate
    ["x % 0","x % y","x / 0","x / y","x * x.foo","x * y.to_i","x&.*(2)","x * foo()"].each do |expr|
      scan = RailsFormal::GenSourceAudit.new
      scan.scan("def f(x,y); eval(#{expr} < 3 ? '11' : '22'); end","unsupported.rb")
      site = scan.units.first.fetch("dynamic").first
      assert_nil scan.guard_sources[site.object_id]&.certificate(site,scan.units),expr
    end
  end

  def test_ternary_and_reassignment
    src = 'def make(flag); a = flag ? "a" : "b"; b = flag ? "1" : "2"; eval(a+b); end'
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(src,"same.rb")
    assert_equal %w[a1 b2].map { |v| Digest::SHA256.hexdigest(v) },scan.units.drop(1).map { |u| u["sha256"] }
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(src.sub("b = flag","flag = 1; b = flag"),"changed.rb")
    site = scan.units.first["dynamic"].first
    assert_equal 4,site["candidates"].size
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.guard_partition(site,dir,0)
      assert_equal "unknown",result["status"]
    end
  end

  def test_consistent_paths

    Dir.mktmpdir do |dir|
      File.write(File.join(dir,"gen.rb"),SOURCE)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--out",out]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      site = doc["units"].first["dynamic"].first
      assert_equal 3,site["candidates"].size
      assert_equal "proved",site.dig("guard_partition","status")
      assert_equal "unknown",site["status"]
      klass = Class.new { class_eval(SOURCE) }
      [true,false].repeated_permutation(2) do |flag,other|
        env = {"flag"=>flag,"other"=>other}
        indices = site["candidate_guards"].each_index.select { |i| site["candidate_guards"][i].any? { |g| g.all? { |key,v| env[key] == v } } }
        assert_equal 1,indices.size
        unit = doc["units"][site["candidates"][indices.first]]
        obj = klass.new
        obj.install(flag,other)
        name = unit["methods"].first["name"]
        assert_equal(flag ? 21 : 12,obj.public_send(name,3))
        assert_equal Digest::SHA256.hexdigest("def #{name}(x) = x * #{flag ? 7 : 4}"),unit["sha256"]
      end
    end
  end
end
