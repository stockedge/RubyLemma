require "minitest/autorun"
require_relative "../tools/ml50_vbscript"

class VBScript151Test < Minitest::Test
  def test_fee
    src = VBScript151.read("test/fixtures/ml50/vbscript151/charge.vbs")
    threshold, span, generated = VBScript151.lower(src)
    assert_equal 200, threshold
    assert_equal "200", src[span.first...span.last]
    assert_includes generated, "200 < nextValue"
    rows = VBScript151.lean("cases151 200").lines.map(&:chomp)
    assert_equal 176, rows.size
    assert_equal VBScript151.oracle(200), rows
    assert_equal 11, rows.count { |row| row.include?(" input13 ") }
  end

  def test_gate
    src = VBScript151.read("test/fixtures/ml50/vbscript151/charge.vbs")
    [src.sub("200","2.5"),src.sub("200","other"),src.sub("ByRef","ByVal"),
     src + "Call Other()"].each do |bad|
      assert_raises(RuntimeError) { VBScript151.lower(bad) }
    end
  end
end
