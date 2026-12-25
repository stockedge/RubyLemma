# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_roundtrip"

class ML50RoundTripTest < Minitest::Test
  G = ML50::GuardedRoundTrip
  R = ML50::RoundTripReplay

  def rejects(reason, &block)
    assert_equal reason, assert_raises(G::Rejection, &block).kind
  end

  def test_refinement_after_erasure
    assert_equal 496, R::ROWS.uniq.size
    (-1..33).to_a.repeated_permutation(2).each do |u, q|
      args = { "unit" => u, "qty" => q }
      if u.negative? || q.negative? || u >= 32
        rejects(:range) { G.guard!(args) }
      elsif q.zero? || q > u
        rejects(:predicate) { G.guard!(args) }
      else
        assert_equal args, G.guard!(args)
      end
    end
    rejects(:wrong_type) { G.guard!("unit" => 1, "qty" => true) }
    rejects(:wrong_type) { G.guard!("unit" => 1.0, "qty" => 1) }
    rejects(:wrong_type) { G.guard!("unit" => 1, "qty" => 1, "within" => true) }
    rejects(:null_input) { G.execute("ruby", "unit qty add", { "unit" => nil, "qty" => 1 }) }
    rejects(:null_input) { G.execute("ruby", "unit qty add", { "unit" => 1, "qty" => nil }) }
    assert_equal({ "status" => "ok", "value" => 1054 },
                 G.execute("ruby", "unit 3 add qty mul", { "unit" => 31, "qty" => 31 }))
  end

  def test_nonrepresentable_and_overflow
    %w[Prop Type Lambda Subtype Option List Float].each do |ty|
      rejects(:unsupported) { G.artifact("ruby", "unit", types: G::TYPES.merge("unit" => ty)) }
    end
    ["within", "unit qty div", "unit qty", "qty mul", "null", "-1", ""].each do |term|
      rejects(:unsupported) { G.emit("ruby", term) }
    end
    rejects(:range) { G.emit("c", "unit 2147483647 add 0 mul") }
    rejects(:resource) { G.decode("unit " * 32) }
    rejects(:resource) { G.import("ruby", "1" * 513) }
    R::LANGS.each do |lang|
      rejects(:unsupported) { G.import(lang, "010 + unit") }
      rejects(:unsupported) { G.import(lang, "within + qty") }
    end
  end

  def test_bounded_batches_reject_unsafe_syntax_and_inputs
    G::ARITHMETIC.each do |lang|
      expression = G.emit(lang, "unit qty mul qty add")
      rows = [{ "unit" => 31, "qty" => 31 }]
      assert G.bounded_batch?(lang, [expression] * 4, rows)
      refute G.bounded_batch?(lang, [expression] * 4, [{ "unit" => 1, "qty" => 2 }])
      ["unit++", "2**3", "1;2", "2147483647 + 1", "010", "1 / 0"].each do |bad|
        refute G.bounded_batch?(lang, [expression, bad, expression, expression], rows)
      end
    end
    rejects(:unsupported) { G.import("perl", "unit + qty") }
    rejects(:unsupported) { G.import("perl", "$unit + $other") }
  end

  def test_seeded_structural_roundtrips
    rng = Random.new(104)
    R::LANGS.each do |lang|
      12.times do
        a, b = rng.rand(0..100), rng.rand(0..100)
        term = "unit #{a} add qty #{b} add mul"
        generated = G.artifact(lang, term)
        assert_equal G::CONTRACT, generated.fetch("contract")
        assert_equal term, G.import(lang, generated.fetch("source"))
      end
    end
  end

  def test_both_directions_checked_independently
    expected = R::ROWS.map do |r|
      u, q = r.values_at("unit", "qty")
      [u, q, (u + 3) * q, (u + 3) * q, u * q + q]
    end
    good = expected.map { |_, _, x, y, z| [x, y, z, z] }
    assert R.check!(good, expected)
    4.times do |i|
      bad = good.map(&:dup)
      bad.last[i] += 1
      error = assert_raises(RuntimeError) { R.check!(bad, expected) }
      assert_includes error.message, i < 2 ? "forward" : "reverse"
    end
    assert_raises(RuntimeError) { R.check!([], []) }
  end
end
