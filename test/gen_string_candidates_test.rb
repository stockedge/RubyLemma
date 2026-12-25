# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenStringCandidatesTest < Minitest::Test
  def scan(source)
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(source,"generator.rb")
    audit
  end

  def test_never_run_alternatives_remain_conditional
    audit = scan(<<~'RUBY')
      def dormant(flag)
        name = flag ? "first" : "second"
        factor = 7
        body = "def " + "#{name}(x) = x * #{factor}"
        eval(body)
      end
    RUBY
    call = audit.units.first["dynamic"].first
    assert_equal "unknown",call["status"]
    assert_equal [1,2],call["candidates"]
    assert_equal %w[first second],audit.proofs.map { |entry,| entry["name"] }
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal %w[proved proved],audit.proofs.map { |entry,| entry["status"] }
      assert_equal "unknown",call["status"]
    end
  end

  def test_intervening_writes_calls_and_shadowing
    [
      's = "def f(x) = x"; s = input; eval(s)',
      's = "def f(x) = x"; s.replace(input); eval(s)',
      's = "def f(x) = x"; def another(s); eval(s); end',
      's = "def f(x) = x"; 2.times { |s| eval(s) }',
      's = "def f(x) = x"; eval("#{unknown}#{s}")'
    ].each do |source|
      audit = scan(source)
      assert_empty audit.proofs,source
      assert_equal "unknown",audit.units.first["dynamic"].first["status"]
    end
  end

  def test_bounded_cross_product
    audit = scan('a = flag ? "a" : "b"; eval(a+a+a+a+a)')
    assert_equal 1,audit.units.size
    assert_equal "unknown",audit.units.first["dynamic"].first["status"]
  end
end
