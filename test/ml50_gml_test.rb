require "minitest/autorun"
require_relative "../tools/ml50_gml"

class GML144Test < Minitest::Test
  def test_domain
    files = GML144.sources
    ir = GML144.parse(files)
    assert_equal "10.0", files["end"].byteslice(ir.start_byte...ir.end_byte)
    rows = GML144.model(ir)
    assert_equal 486, rows.uniq.size
    assert GML144.check_log(rows.each_slice(2).flat_map(&:reverse), rows)
    assert_raises(RuntimeError) { GML144.check_log(rows.rotate(2), rows) }
    assert_raises(RuntimeError) { GML144.check_log(rows.drop(1), rows) }
    assert_raises(RuntimeError) { GML144.check_log(rows.map { |r| r.sub("absent", "waiting") }, rows) }
    other = GML144.parse(files.merge("end" => files["end"].sub("10.0","10.5")))
    assert_equal 21, other.goal_twice
    refute_equal rows, GML144.model(other)
  end

  def test_reject
    files = GML144.sources
    ["10.25", "global.goal", "-1.0", "1e3", "10.0 + 0", "100.0"].each do |bad|
      assert_raises(RuntimeError) { GML144.parse(files.merge("end" => files["end"].sub("10.0",bad))) }
    end
    files.each_key do |key|
      assert_raises(RuntimeError) { GML144.parse(files.except(key)) }
      assert_raises(RuntimeError) { GML144.parse(files.merge(key => files[key] + "exit;")) }
    end
  end
end
