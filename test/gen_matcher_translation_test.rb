require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_audit"

class GenMatcherTranslationTest < Minitest::Test
  def scan(source)
    RailsFormal::GenSourceAudit.new.tap { |s| s.scan(source,"matcher.rb") }
  end

  def test_direct_blocks
    src = <<~RUBY
      RSpec::Matchers.define(:near_target) { |e, delta| match { |a| (a-e).abs <= delta } }
      RSpec::Matchers.define(:is_odd_number) { match { |a| a.odd? } }
    RUBY
    audit = scan(src)
    assert_equal 2, audit.proofs.size
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal %w[proved proved],audit.proofs.map { |row| row.first["status"] }
    end
    eval(src)
    context = Object.new.extend(RSpec::Matchers)
    (-4..4).each do |x|
      assert_equal (1..3).cover?(x),context.near_target(2,1).matches?(x)
      assert_equal x % 2 == 1,context.is_odd_number.matches?(x)
    end
  end

  def test_swapped_capture_fails_lean
    audit = scan("RSpec::Matchers.define(:inside) { |lo, hi| match { |x| x > lo } }")
    entry, _, code = audit.proofs.fetch(0)
    assert_equal "unknown",entry["dispatch"]
    assert_equal ["bound",1],code[1].last
    code[1][-1] = ["bound",2]
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal "unknown",entry["status"]
    end
  end

  def test_uncertain_capture_and_redefinition
    ["|x| match { |x| x > 1 }", "match { |a| a > free }",
     "match { |a| a > 1 }; match { |a| a < 1 }",
     "|x=1| match { |a| a > x }", "match { |a| a.abs.digits == [1] }"].each do |body|
      audit = scan("RSpec::Matchers.define(:example) { #{body} }")
      assert_empty audit.proofs
      assert_equal "unknown",audit.units.first["methods"].first.fetch("status")
    end
  end
end
