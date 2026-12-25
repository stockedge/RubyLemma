require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenDynamicFlowTest < Minitest::Test
  def analyze(body)
    scan = RailsFormal::GenSourceAudit.new
    scan.scan("def build(flag,other); #{body}; end","builder.rb")
    assert_equal "compiled",scan.units.first["status"]
    scan
  end

  def test_correlated_case_and_elsif
    scan = analyze(<<~'RUBY')
      prefix = "def "
      case flag
      when 1
        name = "one"
        scale = 1
      when 2
        name = "two"
        scale = 2
      else
        if other
          name = "three"
          scale = 3
        elsif flag
          name = "four"
          scale = 4
        else
          name = "five"
          scale = 5
        end
      end
      code = prefix + "#{name}(x) = x * #{scale}"
      eval(code)
    RUBY
    expected = %w[one two three four five].each_with_index.map { |n,i| Digest::SHA256.hexdigest("def #{n}(x) = x * #{i+1}") }
    assert_equal expected,scan.units.drop(1).map { |u| u["sha256"] }
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(scan,dir)
      assert_equal ["proved"]*5,scan.proofs.map { |m,| m["status"] }
    end
    assert_equal "unknown",scan.units.first["dynamic"].first["status"]
  end

  def test_fallthrough_and_in_branch_calls
    scan = analyze('s="def first(x) = x"; unless flag; s="def second(x) = x"; end; if other; eval(s); end')
    assert_equal %w[first second],scan.proofs.map { |m,| m["name"] }.sort
    assert_equal 1,scan.units.first["dynamic"].size
  end

  def test_expression_candidates_match_real_ruby
    source = <<~'RUBY'
      factor = case flag
               when 1 then 2
               when 2 then 3
               else unless other then 4 else 5 end
               end
      eval("def scaled(x) = x * #{factor}")
    RUBY
    scan = analyze(source)
    assert_equal 4,scan.proofs.size
    target = Class.new
    target.class_eval("def build(flag,other); #{source}; end")
    [[1,false,2],[2,true,3],[3,false,4],[3,true,5]].each do |flag,other,k|
      obj = target.new
      obj.build(flag,other)
      assert_equal(-7*k,obj.scaled(-7))
      assert_includes scan.units.drop(1).map { |u| u["sha256"] },
                      Digest::SHA256.hexdigest("def scaled(x) = x * #{k}")
    end
  end

  def test_mutations_missing_paths_and_limits
    ['s="1"; alias_s=s; if flag; alias_s.clear; end; eval(s)',
     's="1"; if flag; s.clear; end; eval(s)',
     'if flag; s="1"; end; eval(s)',
     's="1"; t=s.clear ? 1 : 2; eval(s)',
     's="1"; if s.replace("2"); t="3"; end; eval(s)',
     's="1"; if flag; s=other; end; eval(s)',
     (1..5).map { |i| "if flag; a#{i}=1; else; a#{i}=2; end" }.join(";") + ';eval("#{a1}#{a2}#{a3}#{a4}#{a5}")'].each do |body|
      scan = analyze(body)
      assert_equal 1,scan.units.size,body
      assert_equal "unknown",scan.units.first["dynamic"].first["status"]
    end
  end
end
