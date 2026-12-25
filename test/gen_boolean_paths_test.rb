require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenBooleanPathsTest < Minitest::Test
  SOURCE = <<~'RUBY'
    def install(a,b,c)
      if a && (!b || c)
        prefix = "high"
      else
        prefix = "low"
      end
      scale = (!a || (b && !c)) ? 2 : 9
      eval("def #{prefix}(x) = x * #{scale}")
    end
  RUBY

  def audit(text)
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(text,"guards.rb")
    [scan,scan.units.first["dynamic"].first]
  end

  def test_correlated_unexecuted_arms
    scan,site = audit(SOURCE)
    assert_equal 2,site.fetch("candidates",[]).size
    assert_equal "unknown",site["status"]
    Dir.mktmpdir do |dir|
      assert_equal "proved",RailsFormal::GenAudit.guard_partition(site,dir,0)["status"]
      RailsFormal::GenAudit.source_proof(scan,dir)
      assert_equal %w[proved proved],scan.proofs.map { |r| r.first["status"] }
    end
    klass = Class.new { class_eval(SOURCE) }
    [false,nil,true,0].repeated_permutation(3) do |a,b,c|
      env = {"a"=>!!a,"b"=>!!b,"c"=>!!c}
      matches = site["candidate_guards"].each_index.select do |i|
        site["candidate_guards"][i].any? { |arm| arm.all? { |k,v| env.fetch(k) == v } }
      end
      assert_equal 1,matches.size
      unit = scan.units[site["candidates"][matches.first]]
      obj = klass.new
      obj.install(a,b,c)
      assert_equal (a && (!b || c) ? 27 : 6),obj.public_send(unit["methods"].first["name"],3)
    end
  end

  def test_inline_repeated_predicate
    scan,site = audit('def f(a,b); eval((a && b ? "x" : "y") + (!a || !b ? "2" : "1")); end')
    assert_equal %w[x1 y2].map { |v| Digest::SHA256.hexdigest(v) }.sort,scan.units.drop(1).map { |u| u["sha256"] }.sort
    assert_equal 2,site.fetch("candidate_guards").size
  end

  def test_long_short_circuit_partition
    _,site = audit('def f(a,b,c,d,e,f); eval(a && b && c && d && e && f ? "yes" : "no"); end')
    assert_equal 2,site["candidates"].size
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.guard_partition(site,dir,0)
      assert_equal "proved",result["status"],result.inspect
      assert_operator File.read(File.join(dir,"guards_0.lean")).scan("cases ").size,:<=,6
      broken = site.merge("candidate_guards"=>site["candidate_guards"].map(&:dup))
      broken["candidate_guards"].last.pop
      assert_equal "unknown",RailsFormal::GenAudit.guard_partition(broken,dir,1)["status"]
    end
  end

  def test_ordered_when_guards
    body = 'case; when a,b; "x"; when a && b; "dead"; when c; "y"; else; "z"; end'
    [body.gsub(/"\w+"/) { |v| "s = #{v}" }, "s = #{body}"].each do |stmt|
      scan,site = audit("def f(a,b,c); #{stmt}; eval(s + (a || b ? '1' : '2')); end")
      expected = %w[x1 y2 z2].map { |v| Digest::SHA256.hexdigest(v) }
      assert_equal expected.sort,scan.units.drop(1).map { |u| u["sha256"] }.sort
      [false,true].repeated_permutation(3) do |a,b,c|
        env = %w[a b c].zip([a,b,c]).to_h
        hits = site.fetch("candidate_guards").each_index.select do |i|
          site["candidate_guards"][i].any? { |g| g <= env }
        end
        assert_equal 1,hits.size
        assert_equal expected[a || b ? 0 : c ? 1 : 2],scan.units[site["candidates"][hits.first]]["sha256"]
      end
    end
  end

  def test_unknown_and_overflow
    ["a && mutate(s)","a || (s = input)","a && b && c && d && e && f && g && h && i && j && k && l && m && n && o && p && q"].each do |test|
      _,site = audit("def f(a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q); s = 'x'; if #{test}; v = '1'; else; v = '2'; end; eval(s+v); end")
      assert_nil site["candidates"]
    end
  end
end
