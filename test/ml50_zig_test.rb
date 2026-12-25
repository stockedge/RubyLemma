require "minitest/autorun"
require_relative "../tools/ml50_zig"

class Zig150Test < Minitest::Test
  def test_all_bytes
    rows = Zig150.model(200)
    assert_equal 66049, rows.length
    assert_equal 257, rows.count("257 256")
    assert_equal 32640, rows.count { |r| r.start_with?("258 ") }
    assert_equal "256 0", rows[257]
    assert_equal "200 200", rows[201*257+1]
    assert_equal "259 200", rows[201*257+2]
    assert_equal "258 255", rows.last
    assert_equal "e668e2de3f948a150d140b22568a146d2f5232b088beec3f1466e8ebd6d98a3b",
                 Digest::SHA256.hexdigest(rows.join("\n"))
  end

  def test_gate
    src = Zig150.read("rule.zig")
    i = src.index("200")
    span = "#{i} #{i+3} 200\n"
    n, generated = Zig150.lower(src,span)
    assert_equal 200,n
    assert_includes generated, "200 < sum[0]"
    [span+span,"0 3 200\n","#{i} #{i+3} 256\n",""].each do |bad|
      assert_raises(RuntimeError) { Zig150.lower(src,bad) }
    end
    assert_raises(RuntimeError) { Zig150.lower(src.sub("?*u8","?*i8"),span) }
    Zig150::MUTANTS.each { |from,_| assert_equal 1,src.scan(from).length }
  end
end
