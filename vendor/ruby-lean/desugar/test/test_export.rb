# frozen_string_literal: true

require_relative "test_helper"

# The JSON the model reads (`Export.json`): its version, and the encoding of
# each kind of value.
class TestExport < Minitest::Test
  include DesugarTestHelper

  def export(src) = JSON.parse(Export.json(core(src)))

  def test_the_document_carries_the_format_version
    assert_equal({ "v" => Export::VERSION, "ast" => ["int", 1] }, export("1"))
  end

  def test_source_locations_export_as_contextual_literals
    core, = Desugar.program("__FILE__\n__LINE__", filepath: "app/policy.rb")

    assert_equal({ "v" => Export::VERSION,
                   "ast" => ["seq", ["str", "app/policy.rb"], ["int", 2]] },
                 JSON.parse(Export.json(core)))
  end

  def test_symbols_become_strings_and_nil_becomes_null
    assert_equal ["vasgn", "local", "a", ["nil"]], export("a = nil")["ast"]
    assert_equal ["send", nil, "f", [], nil], export("f()")["ast"]
  end

  def test_implicit_it_uses_the_distinct_pit_parameter_head
    document = export("[1].map { it }")
    assert_equal Export::VERSION, document.fetch("v")
    assert_equal ["pit"], document.dig("ast", 4, 1, 0)
  end

  def test_each_numeric_literal_gets_its_own_site
    assert_equal ["send", ["rat", 1, 1, "program:0"], "+", [["rat", 2, 1, "program:1"]], nil],
                 export("1r + 2r")["ast"]
  end

  def test_the_literal_namespace_names_the_sites
    doc = JSON.parse(Export.json(core("1r"), literal_namespace: "prelude"))
    assert_equal ["rat", 1, 1, "prelude:0"], doc["ast"]
  end

  def test_an_imaginary_float_keeps_its_bits
    assert_equal ["imag", ["flt_bits", [1.5].pack("G").unpack1("Q>")], "program:0"], export("1.5i")["ast"]
    assert_equal ["imag", ["int", 2], "program:0"], export("2i")["ast"]
  end

  def test_a_regexp_literal_has_its_own_node
    assert_equal ["regexp_lit", "a", 1], export("/a/i")["ast"]
  end

  def test_an_explicit_regexp_new_with_other_arguments_stays_a_send
    assert_equal "send", export("Regexp.new(a, 0)")["ast"][0]
  end

  def test_a_float_that_is_not_finite_is_refused
    assert_raises(ArgumentError) { Export.json([:flt, Float::INFINITY]) }
  end

  def test_json_export_has_no_arbitrary_default_nesting_limit
    core = 120.times.reduce(:leaf) { |node, _| [node] }
    document = JSON.parse(Export.json(core), max_nesting: false)
    assert_equal Export::VERSION, document.fetch("v")
  end

  def test_invalid_utf8_string_is_an_explicit_unsupported_boundary
    binary = +"\x89PNG"
    binary.force_encoding(Encoding::UTF_8)
    error = assert_raises(Export::Unsupported) { Export.json([:str, binary]) }
    assert_includes error.message, "valid UTF-8 string literals"
  end

  def test_ascii_8bit_string_is_not_relabelled_as_utf8
    binary = "ASCII".b
    error = assert_raises(Export::Unsupported) { Export.json([:str, binary]) }
    assert_includes error.message, "valid UTF-8 string literals"
  end

  def test_invalid_utf8_metadata_string_is_rejected
    invalid = +"\x89PNG"
    invalid.force_encoding(Encoding::UTF_8)
    error = assert_raises(Export::Unsupported) { Export.json(invalid) }
    assert_includes error.message, "invalid UTF-8 strings"
  end

  def test_an_unexpected_value_is_refused
    assert_raises(ArgumentError) { Export.json([:str, :not_a_string_payload, Object.new]) }
  end
end
