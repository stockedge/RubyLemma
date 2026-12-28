require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenGuardSourceTest < Minitest::Test
  def audit(body)
    scan = RailsFormal::GenSourceAudit.new
    scan.scan("def f(x,b); #{body}; end","source.rb")
    site = scan.units.first["dynamic"].first
    Dir.mktmpdir { |dir| yield scan,site,dir }
  end

  def check(scan,site,dir)
    RailsFormal::GenAudit.guard_correspondence(scan,site,dir,0)
  end

  def test_membership_requires_integer_range_and_ordinary_send
    ['(0..2).include?(x) { true }','[1,2].member?(x)','("a".."z").include?(x)',
     '(0..2).member?(1.5)','(0..2).include?(x, 2)','(0..2)&.member?(x)'].each do |condition|
      audit("eval(#{condition} ? 'low' : 'high')") do |scan,site,dir|
        assert_equal "unknown",check(scan,site,dir)["status"],condition
      end
    end
  end

  def test_swapped_branches
    audit('eval(x <= 3 ? "low" : "high")') do |scan,site,dir|
      site["candidate_guards"].reverse!
      assert_equal "proved",RailsFormal::GenAudit.guard_partition(site,dir,0)["status"]
      assert_equal "unknown",check(scan,site,dir)["status"]
      site["candidate_guards"].reverse!
      assert_equal "proved",check(scan,site,dir)["status"]
      site["candidates"].reverse!
      assert_equal "unknown",check(scan,site,dir)["status"]
    end
  end

  def test_composition
    audit('s = case x; when ..-1 then "a"; when 0,1..3 then "b"; when 2..3 then "never"; else "c"; end; k = (0...4).cover?(x) ? 2 : 9; eval("def #{s}(v) = v * #{k}")') do |scan,site,dir|
      r = check(scan,site,dir)
      assert_equal "proved",r["status"],r.inspect
    end
  end

  def test_untrusted_or_incomplete_guards
    audit('eval(x < 4 ? "low" : "high")') do |scan,site,dir|
      site["candidate_guards"].first.first["x < 4"] = nil
      assert_equal "unknown",check(scan,site,dir)["status"]
      site["candidate_guards"].shift
      assert_equal "unknown",check(scan,site,dir)["status"]
    end
    audit('mutate(); eval(b ? "low" : "high")') do |scan,site,dir|
      assert_equal "unknown",check(scan,site,dir)["status"]
    end
  end

  def test_path_omission
    audit('eval(x < 0 ? "a" : "b")') do |scan,site,dir|
      model = scan.guard_sources.fetch(site.object_id)
      def model.choice(...)
        super.take(1)
      end
      assert_equal "unknown",check(scan,site,dir)["status"]
    end
  end

  def test_output_expression_mutation
    audit('eval((b ? "a" : "b") + "z")') do |scan,site,dir|
      model = scan.guard_sources.fetch(site.object_id)
      def model.join(...)
        super.each { |row| row[2] = "([97,121] : List UInt8)" }
      end
      assert_equal "unknown",check(scan,site,dir)["status"]
    end
  end

  def test_source_branch_exchange
    audit('eval(x < 0 ? "a" : "b")') do |scan,site,dir|
      model = scan.guard_sources.fetch(site.object_id)
      def model.choice(...)
        super.each { |row| row[3] = "(if v0 < 0 then ([98] : List UInt8) else [97])" }
      end
      assert_equal "unknown",check(scan,site,dir)["status"]
    end
  end

  def test_binary_and_integer_interpolation
    audit('n = b ? -123 : 10; eval("# \xC3\xA9 #{n}\r\n")') do |scan,site,dir|
      result = check(scan,site,dir)
      assert_equal "proved",result["status"],result.inspect
      lean = File.read(File.join(dir,result.fetch("file")))
      assert_includes lean,"theorem pathsCover"
      assert_includes lean,"theorem outputBytes"
      assert_includes lean,"toString (-123 : Int)"
    end
  end

  def test_consistent_guard_corruption
    audit('eval(x < 3 ? "a" : "b")') do |scan,site,dir|
      model = scan.guard_sources.fetch(site.object_id)
      def model.condition(node)
        super.sub("<","<=")
      end
      site["candidate_guards"].flatten.each { |g| g["x < 4"] = g.delete("x < 3") }
      assert_equal "proved",RailsFormal::GenAudit.guard_partition(site,dir,0)["status"]
      assert_equal "unknown",check(scan,site,dir)["status"]
    end
  end

  def test_consistent_literal_corruption
    audit('eval(b ? "a" : "b")') do |scan,site,dir|
      model = scan.guard_sources.fetch(site.object_id)
      def model.literal(text)
        super(text == "a" ? "z" : text)
      end
      assert_equal "unknown",check(scan,site,dir)["status"]
    end
  end

  def test_guard_ast_operators
    [
      'eval((b || x != -1) ? "a" : "b")',
      's = unless x >= 8; "a"; else; "b"; end; eval(s)',
      'eval((1..).cover?(x) ? "a" : "b")',
      'eval(case; when x <= 1 then "a"; when x > 3 then "b"; else "c"; end)'
    ].each do |body|
      audit(body) do |scan,site,dir|
        result = check(scan,site,dir)
        assert_equal "proved",result["status"],[body,result].inspect
        assert_includes File.read(File.join(dir,result.fetch("file"))),"theorem astTranslation"
      end
    end
  end

  def test_mixed
    audit('if b && !(-2 > x); s = "a"; else; s = "b"; end; eval(s + (x == 0 ? "0" : "1"))') do |scan,site,dir|
      r = check(scan,site,dir)
      assert_equal "proved",r["status"],r.inspect
    end
  end
end
