# frozen_string_literal: true

require "json"
require "minitest/autorun"
require_relative "../lib/ml50/native_batch"

class ML50NativeBatchTest < Minitest::Test
  def test_valid_rows_return_last_four_values_per_row
    rows = [
      { "unit" => 10, "qty" => 2 },
      { "unit" => 25, "qty" => 5 }
    ]
    stdout = [
      [0, 10, 2, 100, 95, 3, 1],
      [1, 25, 5, 200, 190, 4, 2]
    ].map { |line| JSON.generate(line) }.join("\n") + "\n"

    assert_equal [[100, 95, 3, 1], [200, 190, 4, 2]],
                 ML50::NativeBatch.decode(stdout.encode("UTF-8"), rows)
  end

  def test_empty_rows_with_empty_stdout
    assert_raises(ArgumentError) { ML50::NativeBatch.decode("", []) }
  end

  def test_non_empty_rows_with_empty_stdout_raises
    rows = [{ "unit" => 10, "qty" => 2 }]

    assert_raises(ArgumentError) do
      ML50::NativeBatch.decode("".encode("UTF-8"), rows)
    end
  end

  def test_reordered_lines_are_rejected
    rows = [
      { "unit" => 10, "qty" => 2 },
      { "unit" => 25, "qty" => 5 },
      { "unit" => 40, "qty" => 8 }
    ]
    stdout = [
      [2, 40, 8, 300, 290, 5, 3],
      [0, 10, 2, 100, 95, 3, 1],
      [1, 25, 5, 200, 190, 4, 2]
    ].map { |line| JSON.generate(line) }.join("\n")

    assert_raises(ArgumentError) { ML50::NativeBatch.decode(stdout, rows) }
  end

  def test_partial_output_raises
    rows = [
      { "unit" => 10, "qty" => 2 },
      { "unit" => 25, "qty" => 5 }
    ]
    stdout = JSON.generate([0, 10, 2, 100, 95, 3, 1]) + "\n"

    assert_raises(ArgumentError) do
      ML50::NativeBatch.decode(stdout, rows)
    end
  end

  def test_duplicate_index_raises
    rows = [
      { "unit" => 10, "qty" => 2 },
      { "unit" => 25, "qty" => 5 }
    ]
    stdout = [
      [0, 10, 2, 100, 95, 3, 1],
      [0, 10, 2, 100, 95, 3, 1]
    ].map { |line| JSON.generate(line) }.join("\n")

    assert_raises(ArgumentError) do
      ML50::NativeBatch.decode(stdout, rows)
    end
  end

  def test_wrong_input_echo_unit_raises
    rows = [{ "unit" => 10, "qty" => 2 }]
    stdout = JSON.generate([0, 99, 2, 100, 95, 3, 1])

    assert_raises(ArgumentError) do
      ML50::NativeBatch.decode(stdout, rows)
    end
  end

  def test_wrong_input_echo_qty_raises
    rows = [{ "unit" => 10, "qty" => 2 }]
    stdout = JSON.generate([0, 10, 99, 100, 95, 3, 1])

    assert_raises(ArgumentError) do
      ML50::NativeBatch.decode(stdout, rows)
    end
  end

  def test_non_integer_float_value_raises
    rows = [{ "unit" => 10, "qty" => 2 }]
    stdout = "[0, 10, 2, 100.0, 95, 3, 1]"

    assert_raises(ArgumentError) do
      ML50::NativeBatch.decode(stdout, rows)
    end
  end

  def test_non_integer_string_and_boolean_values_raise
    rows = [{ "unit" => 10, "qty" => 2 }]

    [
      '["0", 10, 2, 100, 95, 3, 1]',
      "[0, 10, 2, 100, true, 3, 1]",
      "[0, 10, 2, 100, 95, null, 1]"
    ].each do |stdout|
      assert_raises(ArgumentError) do
        ML50::NativeBatch.decode(stdout, rows)
      end
    end
  end

  def test_malformed_json_and_wrong_shape_raise
    rows = [{ "unit" => 10, "qty" => 2 }]

    [
      "[0, 10, 2, 100, 95, 3",
      '{"index":0}',
      "[0, 10, 2, 100, 95, 3]",
      "[0, 10, 2, 100, 95, 3, 1, 0]"
    ].each do |stdout|
      assert_raises(ArgumentError) do
        ML50::NativeBatch.decode(stdout, rows)
      end
    end
  end

  def test_extra_output_raises
    rows = [{ "unit" => 10, "qty" => 2 }]

    [
      "[0, 10, 2, 100, 95, 3, 1]\n[1, 25, 5, 200, 190, 4, 2]",
      "[0, 10, 2, 100, 95, 3, 1]\nextra trailing line",
      "banner\n[0, 10, 2, 100, 95, 3, 1]"
    ].each do |stdout|
      assert_raises(ArgumentError) do
        ML50::NativeBatch.decode(stdout, rows)
      end
    end
  end
end
