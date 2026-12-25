require "minitest/autorun"
require_relative "../tools/ml50_lisp"

class Lisp149Test < Minitest::Test
  def test_model
    src = Lisp149.read("test/fixtures/ml50/lisp149/rule.lisp")
    ir, generated = Lisp149.lower(src)
    assert_equal "10", src.byteslice(ir.first...ir.last)
    assert_includes generated, "(seed -1)"
    rows = Lisp149.lean("cases149 #{ir.threshold}").lines.map(&:chomp)
    assert_equal 1539, rows.size
    assert_equal Lisp149.oracle(ir.threshold), rows
  end

  def test_closed_reader
    src = Lisp149.read("test/fixtures/ml50/lisp149/rule.lisp")
    ["#.(error)", "'x", "pkg:name", "10000", "-2", "01", "(+ 1 2)"].each do |bad|
      assert_raises(RuntimeError) { Lisp149.lower(src.sub("10",bad)) }
    end
    [src + " nil",src.sub("or","when"),src.sub("1+ limit","1+ outer"),
     src.sub("(and role","(and (eval role)")].each do |bad|
      assert_raises(RuntimeError) { Lisp149.lower(bad) }
    end
  end
end
