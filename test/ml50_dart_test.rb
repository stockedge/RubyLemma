require "minitest/autorun"
require_relative "../tools/ml50_dart"

class Dart141Test < Minitest::Test
  def test_targets
    %w[vm js].each do |target|
      rows = Dart141.lean("report .#{target}").lines.map(&:chomp)
      assert_equal Dart141.reference(target), rows
      assert_equal 196, rows.last(196).uniq.size
    end
    assert_raises(RuntimeError) { Dart141.reference("wasm") }
  end

  def test_source
    source = File.read(File.join(Dart141::FIX, "fee.dart"))
    Dart141.validate(source)
    assert_raises(RuntimeError) { Dart141.validate(source.sub("int?", "dynamic")) }
    assert_raises(RuntimeError) { Dart141.validate(source + "void other() {}") }
  end
end
