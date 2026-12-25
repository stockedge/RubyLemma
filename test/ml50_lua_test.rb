require "minitest/autorun"
require_relative "../tools/ml50_lua"

class Lua143Test < Minitest::Test
  def test_domain
    rows = Lua143.model
    assert_equal 488, rows.length
    assert_equal Lua143.reference, rows
    assert_equal %w[allowed below disabled hole shape wrongType], rows.map { |s| s.split[2] }.uniq.sort
  end

  def test_grammar
    src = File.read(File.join(Lua143::FIX, "rule.lua"))
    emitted = Lua143.emitted
    Lua143.check_source(src, emitted)
    Lua143.check_source(emitted, emitted)
    refute_equal src, emitted
    [src + "return nil", src.sub("rawget", "lookup"), src.sub("integer", "float")].each do |bad|
      assert_raises(RuntimeError) { Lua143.check_source(bad, emitted) }
    end
  end
end
