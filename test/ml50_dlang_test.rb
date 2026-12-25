require "minitest/autorun"
require_relative "../tools/ml50_dlang"

class DLang152Test < Minitest::Test
  def test_model
    rows = DLang152.model
    assert_equal 1764, rows.size
    assert_equal 1029, rows.count("range")
    assert_equal 284, rows.count("overflow")
    assert_equal 451, rows.count { |r| r.start_with?("ok ") }
    assert_equal "b454bf890cb49a6973200ae5f9bfad82d559ac53388f73d8f1ada7a49e480e21",
                 Digest::SHA256.hexdigest(rows.join("\n"))
  end

  def test_exact_subset
    src = DLang152.read("invoice.d")
    emitted = DLang152.generated
    DLang152.validate(src,emitted)
    DLang152::MUTANTS.each do |from,to|
      assert_equal 1, src.scan(from).size
      assert_raises(RuntimeError) { DLang152.validate(src.sub(from,to),emitted) }
    end
    ["@system","@trusted",""].each do |change|
      assert_raises(RuntimeError) { DLang152.validate(src.sub("@safe",change),emitted) }
    end
    assert_raises(RuntimeError) { DLang152.validate(src.sub("uint base","int base"),emitted) }
  end
end
