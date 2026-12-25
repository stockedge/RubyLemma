require "minitest/autorun"
require_relative "../tools/ml50_caml_light"

class CamlLight142Test < Minitest::Test
  def test_model
    rows, calls = Caml142.model
    assert_equal 363, rows.size
    assert_equal 363, calls.uniq.size
    assert_includes rows, "FLL negative -1073741824"
    assert_includes rows, "FLL positive 1073741823"
    assert_includes rows, "FE error 7"
    assert_includes rows, "FFLLFLE error 9"
  end

  def test_boundaries
    assert_raises(RangeError) { Caml142.reference(Caml142::LO - 1) }
    assert_raises(RangeError) { Caml142.reference(Caml142::HI + 1) }
    assert_raises(ArgumentError) { Caml142.reference([1,2,3]) }
    assert_raises(ArgumentError) { Caml142.reference(:unknown) }
    assert_equal "FE error 8", Caml142.reference([:e8,:e7])
  end
end
