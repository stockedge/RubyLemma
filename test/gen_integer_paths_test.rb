require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenIntegerPathsTest < Minitest::Test
  def check(body,expected)
    src = "def install(x); #{body}; end"
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(src,"numeric.rb")
    site = scan.units.first["dynamic"].first
    assert_equal expected.map { |s| Digest::SHA256.hexdigest(s) }.sort,scan.units.drop(1).map { |u| u["sha256"] }.sort
    klass = Class.new { def eval(s) = s }
    klass.class_eval(src)
    [-10**40,*(-6..8),10**40].each do |x|
      hits = site.fetch("candidate_guards").each_index.select do |i|
        site["candidate_guards"][i].any? { |g| g.all? { |k,v| (x < Integer(k.split.last)) == v } }
      end
      assert_equal 1,hits.size
      assert_equal Digest::SHA256.hexdigest(klass.new.install(x)),scan.units[site["candidates"][hits.first]]["sha256"]
    end
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenAudit.guard_partition(site,dir,0)
      assert_equal "proved",r["status"],r.inspect
      assert_equal "integer_guard_partition",r["scope"]
      broken = site.merge("candidate_guards"=>site["candidate_guards"].drop(1))
      assert_equal "unknown",RailsFormal::GenAudit.guard_partition(broken,dir,1)["status"]
    end
  end

  def test_interval
    check('s = (-2...5).cover?(x) ? "a" : "b"; eval(s + (x <= -3 || 5 <= x ? "0" : "1"))',%w[a1 b0])
  end

  def test_case_ranges
    check('s = case x; when ..-1 then "a"; when 0,1..3 then "b"; when 2..3 then "dead"; else "c"; end; eval(s + (x >= 4 ? "1" : "0"))',%w[a0 b0 c1])
  end

  def test_endless_and_reversed
    check('s = (3..).cover?(x) ? "a" : "b"; eval(s + (2 < x ? "1" : "0"))',%w[a1 b0])
  end

  def test_not_equal
    check('s = x != -1 ? "a" : "b"; eval(s + ((-1..-1).cover?(x) ? "1" : "0"))',%w[a0 b1])
  end

  def test_reassignment_forgets_bounds
    scan = RailsFormal::GenSourceAudit.new
    scan.scan('def f(x); s = x < 3 ? "a" : "b"; x = 4; eval(s); end',"change.rb")
    site = scan.units.first["dynamic"].first
    assert_nil site["candidate_guards"]
    assert_equal 2,site.fetch("candidates").size
  end

  def test_ordered
    check('if x < 0; s = "a"; elsif x == 0; s = "b"; else; s = "c"; end; eval(s + (x > 0 ? "1" : "0"))',%w[a0 b0 c1])
  end
end
