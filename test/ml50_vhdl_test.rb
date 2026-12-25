require "minitest/autorun"
require_relative "../tools/ml50_vhdl"

class VHDL145Test < Minitest::Test
  def test_model
    rows = VHDL145.model
    assert_equal 17_496, VHDL145.inputs.uniq.length
    assert_equal 17_496, rows.length
    assert_includes rows, "7 0 0"
    assert_includes rows, "0 1 1"
    assert_equal 4 * (9 + 2), rows.count("7 0 0")
  end

  def test_model_mutations
    root = VHDL145::ROOT
    body = File.read(File.join(root,"formal/ML50/VHDL.lean"), encoding: "UTF-8")
    driver = File.read(File.join(root,"tools/ml50_vhdl.lean.in"))
    src = driver.sub("import ML50.VHDL") { body.split("theorem refines").first + "\nend ML50.ExtendedIR.VHDL" }
    expected = VHDL145.reference
    [["rising i.before i.after","i.before != i.after && i.after == .one"],
     ["i.enable == .one","i.enable == .h"], ["(q + 1)","(q + 7)"],
     ["⟨q,v,v⟩","⟨v,v,v⟩"], ["⟨q,v,v⟩","⟨q,v,q⟩"],
     ["i.reset == .one","i.reset != .zero"]].each do |from,to|
      actual = VHDL145.lean(src.sub(from,to)).lines.map(&:chomp)
      assert_equal VHDL145::COUNT, actual.length
      refute_equal expected, actual, to
    end
  end

  def test_rewrite
    src = VHDL145.source
    emitted = VHDL145.emit(src)
    assert_includes emitted, "if q = 7 then"
    assert_includes emitted, "old_q := q;"
    refute_includes emitted, "v := v + 1;"
    VHDL145::MUTANTS.each { |from,_| assert_equal 1, src.scan(from).length }
  end
end
