require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenGuardIseqTest < Minitest::Test
  def check(src,compiled = src,**options)
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(src,"check.rb",compiled: RubyVM::InstructionSequence.compile(compiled,**options))
    site = scan.units.first.fetch("dynamic").first
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenAudit.guard_correspondence(scan,site,dir,0)
      assert_equal "proved",r["status"],r.inspect
      result = RailsFormal::GenAudit.guard_bytecode(scan,site,dir,0)
      if result["status"] == "proved"
        proof = File.read(File.join(dir,result.fetch("file")))
        assert_includes proof,"theorem bytecodeCoverage"
        assert_includes proof,"theorem bytecodePath"
        assert_includes proof,"theorem replayComplete"
        assert_includes proof,"theorem replayPath"
        assert_includes proof,"theorem replaySound"
        assert_includes proof,"theorem outputUnique"
        if proof.include?("  .dispatch [")
          refute_includes proof,"theorem pathUnique"
        else
          assert_includes proof,"theorem pathUnique"
        end
      end
      result
    end
  end

  def test_symbolic_executor_hides_changed_constant
    src = 'def f(x); eval(x < 3 ? "low" : "big"); end'
    faulty = Class.new(RailsFormal::GenGuardIseq) do
      def constant(value)
        super(value == 4 ? 3 : value)
      end
    end.new
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(src,"check.rb",compiled: RubyVM::InstructionSequence.compile(src.sub("3","4")))
    site = scan.units.first["dynamic"].first
    model = scan.guard_sources.fetch(site.object_id)
    model.certificate(site,scan.units)
    text = faulty.certificate(*%i[@seq @method @call].map { |k| model.instance_variable_get(k) },
                              *model.instance_variable_get(:@bytecode_args))
    Dir.mktmpdir do |dir|
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"fault.lean",text)["status"]
    end
  end

  def test_missing_dispatch_route_despite_fallback_coverage
    src = 'def f(x); eval(case x; when 1,2 then "a"; when 3 then "b"; else "c"; end); end'
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(src,"dispatch.rb")
    site = scan.units.first["dynamic"].first
    model = scan.guard_sources.fetch(site.object_id)
    model.certificate(site,scan.units)
    faulty = Class.new(RailsFormal::GenGuardIseq) do
      def walk(pc,*args)
        super
        @rows.reject! { |_,_,hints| hints.first == 4 } if pc.zero?
      end
    end.new
    text = faulty.certificate(*%i[@seq @method @call].map { |k| model.instance_variable_get(k) },
                              *model.instance_variable_get(:@bytecode_args))
    Dir.mktmpdir do |dir|
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"missing.lean",text)["status"]
    end
  end

  def test_changed_bytecode
    src = 'def f(x); eval(x < 3 ? "low" : "big"); end'
    r = check(src)
    assert_equal "proved",r["status"],r.inspect
    [src.sub("<",">"),src.sub("big","bad"),src.sub("eval","send")].each do |mutant|
      assert_equal "unknown",check(src,mutant)["status"]
    end
  end

  def test_arithmetic_guard
    src = 'def f(x); eval(10 - (x + 2) <= 3 ? "11" : "22"); end'
    klass = Class.new
    klass.class_eval(src)
    assert_equal [22,22,11,11],[-2**80,4,5,2**80].map { |x| klass.new.f(x) }
    assert_equal "proved",check(src)["status"]
    assert_equal "proved",check(src,src,specialized_instruction:false)["status"]
    assert_equal "unknown",check(src,src.sub("x +","x -"))["status"]
    assert_equal "unknown",check(src,src.sub("10 -","10 +"))["status"]
  end

  def test_shifted_interval_and_string_addition
    src = 'def f(x); eval("v" + ((-2...4).cover?(3 - x) ? "a" : "b")); end'
    assert_equal "proved",check(src)["status"]
    assert_equal "unknown",check(src,src.sub("3 - x","x - 3"))["status"]
    assert_equal "proved",check('def f(x); eval(-4 != (2 + x) - 1 ? "a" : "b"); end')["status"]
  end

  def test_affine_multiply
    src = 'def f(x); eval(-3 * (x + 1) < x * 2 - 10 ? "11" : "22"); end'
    klass = Class.new
    klass.class_eval(src)
    assert_equal [22,22,11,11],[-2**90,1,2,2**90].map { |x| klass.new.f(x) }
    assert_equal "proved",check(src)["status"]
    assert_equal "proved",check(src,src,specialized_instruction:false)["status"]
    assert_equal "unknown",check(src,src.sub("-3","-1"))["status"]
    assert_equal "proved",check('def f(x); eval((-7...6).cover?(x * -3) ? "a" : "b"); end')["status"]
    assert_equal "proved",check('def f(x); eval(x * 0 == 0 ? "a" : "b"); end')["status"]
    assert_equal "proved",check('def f(x); eval(x * 3 != 5 ? "a" : "b"); end')["status"]
  end

  def test_signed_floor_division
    src = 'def f(x); eval((2*x + 1) / -3 < -2 ? "11" : "22"); end'
    assert_equal "proved",check(src)["status"]
    assert_equal "proved",check(src,src,specialized_instruction:false)["status"]
    assert_equal "unknown",check(src,src.sub("/ -3","/ 3"))["status"]
    assert_equal "unknown",check(src,src.sub("/ -3","/ 0"))["status"]
    assert_equal "proved",check('def f(x); eval((-2..1).cover?((x / 3 + 2) / -2) ? "a" : "b"); end')["status"]
  end

  def test_signed_modulo
    src = 'def f(x); eval((2*x + 1) % -5 < -2 ? "11" : "22"); end'
    assert_equal "proved",check(src)["status"]
    assert_equal "proved",check(src,src,specialized_instruction:false)["status"]
    assert_equal "unknown",check(src,src.sub("% -5","% 5"))["status"]
    assert_equal "unknown",check(src,src.sub("% -5","% 0"))["status"]
    assert_equal "proved",check('def f(x); eval((1..2).cover?(x % 4) ? "a" : "b"); end')["status"]
  end

  def test_multiple_integer_operands
    src = 'def f(x,y); eval(x % 3 < y % 5 ? "11" : "22"); end'
    assert_equal "proved",check(src)["status"]
    assert_equal "proved",check(src,src,specialized_instruction:false)["status"]
    assert_equal "unknown",check(src,src.sub("y %","x %"))["status"]
    assert_equal "proved",check('def f(x); eval(x % 3 == x % 5 ? "a" : "b"); end')["status"]
    assert_equal "proved",check('def f(x,y,z); eval((x - y + z) / -3 >= y ? "a" : "b"); end')["status"]
  end

  def test_integer_products
    src = 'def f(x,y); eval(x * y < 3 ? "11" : "22"); end'
    assert_equal "proved",check(src)["status"]
    assert_equal "proved",check(src,src,specialized_instruction:false)["status"]
    assert_equal "unknown",check(src,src.sub("x * y","x * x"))["status"]
    assert_equal "unknown",check(src,src.sub("x * y","x + y"))["status"]
    assert_equal "proved",check('def f(x); eval(x * x < 3 ? "11" : "22"); end')["status"]
    assert_equal "proved",check('def f(x,y); eval((x+y)*(x-y) >= x*y ? "a" : "b"); end')["status"]
  end

  def test_mixed
    src = 'def f(x,b); if b && !(-2 > x); s = "a"; else; s = "b"; end; eval(s + (x == 0 ? "0" : "1")); end'
    r = check(src)
    assert_equal "proved",r["status"],r.inspect
    assert_equal "unknown",check(src,src.sub("x,b","b,x"))["status"]
  end

  def test_optimized_case_and_not_equal
    src = 'def f(x); eval(case x; when 1,2 then "a"; when 3 then "b"; else "c"; end); end'
    r = check(src)
    assert_equal "proved",r["status"],r.inspect
    plain = check(src,src,specialized_instruction: false)
    assert_equal "proved",plain["status"],plain.inspect
    assert_equal "unknown",check(src,src.sub("1,2","1,4"))["status"]
    r = check('def f(x); eval(x != 0 ? "a" : "b"); end')
    assert_equal "proved",r["status"],r.inspect
  end

  def test_case
    src = 'def f(x); s = case x; when ..-1 then "a"; when 0,1..3 then "b"; when 2..3 then "never"; else "c"; end; k = (0...4).cover?(x) ? 2 : 9; eval("def #{s}(v) = v * #{k}"); end'
    r = check(src)
    assert_equal "proved",r["status"],r.inspect
    assert_equal "unknown",check(src,src.sub("1..3","1..2").sub("2..3","2..2"))["status"]
  end
end
