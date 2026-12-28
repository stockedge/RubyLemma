require "minitest/autorun"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_audit"

class GenMatcherTranslationTest < Minitest::Test
  def scan(source)
    RailsFormal::GenSourceAudit.new.tap { |s| s.scan(source,"matcher.rb") }
  end

  def test_repeated_translation_boundaries
    source = 3.times.flat_map do |i|
      count = i.zero? ? 31 : 29
      methods = count.times.map { |j| "def filler_#{i}_#{j}(x); x + #{j}; end" }
      methods << "RSpec::Matchers.define(:cut_#{i}) { |n| match { |x| x < n }; match_when_negated { |x| x >= n } }"
    end
    audit = scan(source.join("\n"))
    original = audit.proofs.map(&:object_id)
    chunks = RailsFormal::GenAudit.translation_chunks(audit, audit.proofs)
    assert_equal [31, 31, 31, 2], chunks.map(&:size)
    assert_equal original, chunks.flatten(1).map(&:object_id)
    assert_equal original, audit.proofs.map(&:object_id)

    # Identical names in distinct definitions must not force a split.
    distinct = scan((source.first(31) + ["RSpec::Matchers.define(:cut) { match { |x| x < 1 } }"] * 2).join("\n"))
    assert_equal [32, 1], RailsFormal::GenAudit.translation_chunks(distinct, distinct.proofs).map(&:size)
  end

  def test_boundary_pair
    src = (1..31).map { |i| "def filler_#{i}(x); x + #{i}; end" }.join("\n") + <<~RUBY

      RSpec::Matchers.define(:cut_limit) do |n|
        match { |x| x < n }
        match_when_negated { |x| x >= n }
      end
    RUBY

    audit = scan(src)
    assert_equal 33, audit.proofs.size

    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit, dir)

      entries = audit.proofs.map(&:first)
      assert entries.all? { |entry| entry["status"] == "proved" }
      pair = entries.last(2)
      assert_equal %w[proved proved], pair.map { |entry| entry["decision_check"] }
      assert_equal %w[proved proved], pair.map { |entry| entry["complement_check"] }
      files = pair.map { |entry| entry.fetch("complement_certificate") }.uniq
      assert_equal 1, files.size
      assert_includes File.read(File.join(dir, files.first)), "theorem matcherComplement31 "
    end
  end

  def test_quadratic_slices
    gen = RailsFormal::GenQuadraticWitness
    [-7, -1, 1, 3].product([-19, 0, 7, 2**100 + 1], [-13, 0, 7]).each do |a, r, s|
      candidates = gen.near_roots(a*r*s, -a*(r+s), a)
      assert_includes candidates, r
      assert_includes candidates, s
    end
    x = ["var"]
    n = ["bound", 1]
    square = ["mul", ["sub", x, n], ["sub", x, n]]
    assert_equal [25, 10, 1], gen.polynomial(square, [3, -5], 0)
    assert_equal [9, -6, 1], gen.polynomial(square, [3, -5], 1)
    assert_nil gen.polynomial(["mul", x, square], [3, -5], 0)
    assert_nil gen.polynomial(["quot", x, n], [3, -5], 0)
    tree = ["ite", "eq", square, ["lit", 121], ["boolean", true], ["boolean", false]]
    candidates = gen.candidates(2, [tree], [[42, 17]])
    assert_includes candidates, [28, 17]
    assert_includes candidates, [42, 31]
  end

  def test_nested_complement
    source = <<~RUBY
      RSpec::Matchers.define(:nested_cut) do |n|
        match { |x| x * x < n ? x < 0 : x > 1 }
        match_when_negated { |x| x * x >= n ? x <= 1 : x >= 0 }
      end
    RUBY

    audit = scan(source)
    assert_equal 2, audit.proofs.size
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit, dir)
      audit.proofs.each do |entry,|
        assert_equal "unknown", entry.fetch("dispatch")
        assert_equal "proved", entry.fetch("decision_check")
        assert_equal "proved", entry.fetch("complement_check")
        refute entry.key?("complement_counterexample")
      end
      file = audit.proofs.first.first.fetch("complement_certificate")
      certificate = File.read(File.join(dir, file), encoding: "UTF-8")
      assert_includes certificate, "theorem matcherComplement0 "
      forged = certificate.sub("Option.map GenBranch.rubyNot", "Option.map id")
      refute_equal certificate, forged
      assert_equal "unknown", RailsFormal::GenAudit.verify(dir, "wrong_nested.lean", forged)["status"]
    end
    eval(source)
    context = Object.new.extend(RSpec::Matchers)
    (-5..5).each do |x|
      [x*x - 1, x*x, x*x + 1].each do |n|
        matcher = context.nested_cut(n)
        expected = n > x**2 ? x.negative? : x >= 2
        assert_equal expected, matcher.matches?(x)
        assert_equal !expected, matcher.does_not_match?(x)
      end
    end
  end

  def test_quadratic_gap
    src = <<~RUBY
      RSpec::Matchers.define(:curved) do
        match { |x| x*x - 6*x < 280 }
        match_when_negated { |x| x*x - 6*x > 280 }
      end
    RUBY
    audit = scan(src)
    assert_equal 2, audit.proofs.size
    trees = audit.proofs.map { |row| row[1] }
    assert_empty RailsFormal::GenAffineWitness.boundaries(1, *trees)
    refute RailsFormal::GenDecisionPredicate.witness_inputs(1, *trees).any? { |x,| (x-3)**2 == 289 }
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit, dir)
      pos, neg = audit.proofs.map(&:first)
      assert_equal "unknown", pos.fetch("complement_check")
      witness = pos.fetch("complement_counterexample")
      assert_equal witness, neg.fetch("complement_counterexample")
      assert_includes [[20], [-14]], witness.fetch("inputs")
      assert_equal false, witness.fetch("result")
      assert_includes File.read(File.join(dir, witness.fetch("certificate"))), "theorem matcherCounterexample0 "
      eval(src)
      matcher = Object.new.extend(RSpec::Matchers).curved
      [-15, -14, -13, 19, 20, 21].each do |x|
        assert_equal((x-3).abs < 17, matcher.matches?(x))
        assert_equal((x-3).abs > 17, matcher.does_not_match?(x))
      end
    end
  end

  def test_integer_systems
    generator = RailsFormal::GenAffineWitness
    assert_nil generator.solve_system(2, [[[1, 1], 3], [[1, -1], 2]])
    assert_nil generator.solve_system(2, [[[1, 2], 3], [[2, 4], 7]])
    assert_nil generator.solve_system(2, [[[0, 0], 1]])
    assert_equal [2, -3], generator.solve_system(2, [[[0, -1], 3], [[1, 0], 2], [[1, 1], -1]])
    rng = Random.new(328)
    100.times do
      arity = rng.rand(1..6)
      sample = Array.new(arity) { rng.rand(-10..10) }
      equations = Array.new(rng.rand(1..8)) do
        coeffs = Array.new(arity) { rng.rand(-5..5) }
        [coeffs, coeffs.each_index.sum { |i| coeffs[i] * sample[i] }]
      end
      solution = generator.solve_system(arity, equations)
      refute_nil solution
      equations.each do |coeffs, target|
        assert_equal target, coeffs.each_index.sum { |i| coeffs[i] * solution[i] }
      end
    end
  end

  def test_joint_boundary
    src = <<~RUBY
      RSpec::Matchers.define(:joint_gap) do |n|
        match { |x| x + n == 13 ? x - n == 5 : false }
        match_when_negated { |x| x == x }
      end
    RUBY

    audit = scan(src)
    assert_equal 2, audit.proofs.size
    trees = audit.proofs.map { |row| row[1] }
    rows = RailsFormal::GenAffineWitness.boundaries(2, *trees)
    refute_includes rows, [9, 4]
    refute_includes RailsFormal::GenDecisionPredicate.witness_inputs(2, *trees), [9, 4]

    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit, dir)
      pos, neg = audit.proofs.map(&:first)
      witness = pos.fetch("complement_counterexample")
      assert_equal witness, neg.fetch("complement_counterexample")
      assert_equal [9, 4], witness.fetch("inputs")
      assert_equal true, witness.fetch("result")
      assert_equal "unknown", pos.fetch("complement_check")

      eval(src)
      matcher = Object.new.extend(RSpec::Matchers).joint_gap(4)
      assert matcher.matches?(9)
      assert matcher.does_not_match?(9)

      matcher = Object.new.extend(RSpec::Matchers).joint_gap(3)
      refute matcher.matches?(9)
      assert matcher.does_not_match?(9)
    end
  end

  def test_signed_linear_solutions
    generator = RailsFormal::GenAffineWitness
    (-2..2).to_a.repeated_permutation(3) do |coeffs|
      (-4..4).each do |target|
        row = generator.solve(coeffs, target)
        gcd = coeffs.reduce(0, :gcd)
        if gcd.zero? ? target.zero? : target % gcd == 0
          assert_equal 3, row.size
          assert_equal target, coeffs.zip(row).sum { |c, v| c * v }
        else
          assert_nil row
        end
      end
    end
    assert_nil generator.affine(["mul", ["var"], ["bound", 1]], 2)
    assert_nil generator.affine(["bound", 2], 2)
    high = ["sub", ["mul", ["lit", 5], ["bound", 1]], ["lit", 7]]
    interval = ["interval", nil, high, true, ["neg", ["var"]], ["boolean", true], ["boolean", false]]
    rows = generator.boundaries(2, ["not", interval])
    assert_equal [-1, 0, 1], rows.map { |x,n| -x - 5*n + 7 }.sort
  end

  def test_unobserved_linear_boundary
    src = <<~RUBY
      RSpec::Matchers.define(:scaled_gap) do |n|
        match { |x| x * 2 < n * 5 + 7 }
        match_when_negated { |x| x * 2 > n * 5 + 7 }
      end
    RUBY
    audit = scan(src)
    assert_equal 2, audit.proofs.size
    trees = audit.proofs.map { |row| row[1] }
    refute RailsFormal::GenDecisionPredicate.witness_inputs(2, *trees).any? { |x,n| 2*x == 5*n+7 }
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit, dir)
      pos, neg = audit.proofs.map(&:first)
      assert_equal "unknown", pos.fetch("complement_check")
      witness = pos.fetch("complement_counterexample")
      assert_equal witness, neg.fetch("complement_counterexample")
      x, n = witness.fetch("inputs")
      assert_equal 7, 2*x - 5*n
      assert_equal false, witness.fetch("result")
      assert_includes File.read(File.join(dir, witness.fetch("certificate"))), "theorem matcherCounterexample0 "
      eval(src)
      matcher = Object.new.extend(RSpec::Matchers).scaled_gap(n)
      refute matcher.matches?(x)
      refute matcher.does_not_match?(x)
    end
  end

  def test_counterexample_inputs
    generator = RailsFormal::GenDecisionPredicate
    assert_empty generator.witness_inputs(34, ["lit", 7])
    samples = generator.witness_inputs(2, ["lit", -73])
    assert_includes samples, [-74, 0]
    assert_includes samples, [0, -72]
    assert_includes samples, [-73, -73]
    large = generator.witness_inputs(33, *20.times.map { |n| ["lit", n] })
    assert_equal 256, large.uniq.size
    assert_equal 256, large.size
    assert large.all? { |row| row.size == 33 }
  end

  def test_complement_proof
    src = <<~RUBY
      RSpec::Matchers.define(:paired_good) do |n|
        match { |x| x < n }
        match_when_negated { |y| y >= n }
      end

      RSpec::Matchers.define(:paired_gap) do |n|
        match { |x| x < n }
        match_when_negated { |y| y > n }
      end
    RUBY

    audit = scan(src)
    assert_equal 4, audit.proofs.size

    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit, dir)

      entries = audit.proofs.map { |row| row.first }
      good = entries.select { |entry| entry["name"] == "paired_good" }
      gap = entries.select { |entry| entry["name"] == "paired_gap" }

      assert_equal 2, good.size
      assert_equal 2, gap.size
      assert good.all? { |entry| entry["decision_check"] == "proved" }
      assert gap.all? { |entry| entry["decision_check"] == "proved" }
      assert good.all? { |entry| entry["complement_check"] == "proved" }
      assert gap.all? { |entry| entry["complement_check"] == "unknown" }
      assert gap.all? { |entry| !entry.key?("complement_certificate") }

      assert good.none? { |e| e.key?("complement_counterexample") }
      witness = gap.first.fetch("complement_counterexample")
      assert_equal witness, gap.last.fetch("complement_counterexample")
      assert_equal [0, 0], witness.fetch("inputs")
      assert_equal false, witness.fetch("result")
      proof = File.read(File.join(dir, witness.fetch("certificate")), encoding: "UTF-8")
      assert_includes proof, "theorem matcherCounterexample2 "
      forged = proof.sub(/(theorem matcherCounterexample2 .*?\.inl )false/m, '\1true')
      refute_equal proof, forged
      assert_equal "unknown", RailsFormal::GenAudit.verify(dir, "bad_witness.lean", forged)["status"]

      eval(src)
      context = Object.new.extend(RSpec::Matchers)
      (-2..2).each do |n|
        good_matcher = context.paired_good(n)
        gap_matcher = context.paired_gap(n)
        (-3..3).each do |x|
          expected_match = x < n
          expected_negated = x >= n
          assert_equal expected_match, good_matcher.matches?(x)
          assert_equal expected_negated, good_matcher.does_not_match?(x)
          assert_equal(x > n, gap_matcher.does_not_match?(x))
          assert_equal(expected_match, gap_matcher.matches?(x))
          if x == n
            assert_equal false, gap_matcher.does_not_match?(x)
            assert_equal true, good_matcher.does_not_match?(x)
          end
        end
      end

      certificate_path = File.join(dir, good.first.fetch("complement_certificate"))
      original = File.read(certificate_path, encoding: "UTF-8")
      tampered = original.sub(
        "Option.map GenBranch.rubyNot",
        "Option.map id"
      )
      refute_equal original, tampered
      assert_equal "unknown", RailsFormal::GenAudit.verify(dir, "forged_pair.lean", tampered)["status"]
    end
  end

  def test_many_decisions
    src = (0...17).map do |t|
      <<~RUBY
        RSpec::Matchers.define(:batch_band_#{t}) do
          match { |x| x < #{t} ? x.odd? : false }
        end
      RUBY
    end.join("\n")

    audit = scan(src)
    assert_equal 17, audit.proofs.size
    assert audit.proofs.all? { |row| row.first["dispatch"] == "unknown" }

    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit, dir)
      assert audit.proofs.all? { |row| row.first["status"] == "proved" }
      assert audit.proofs.all? { |row| row.first["decision_check"] == "proved" }

      entries = audit.proofs.map { |row| row.first }
      certificate_paths = entries.map { |entry| File.join(dir, entry.fetch("decision_certificate")) }
      assert_equal 2, certificate_paths.uniq.size

      entries.each_with_index do |entry, index|
        theorem = "decisionPredicate#{entry.fetch("proof_index")}"
        certificate = File.read(certificate_paths.fetch(index), encoding: "UTF-8")
        assert_match(/\b#{Regexp.escape(theorem)}\b/, certificate)

        other = (certificate_paths.uniq - [certificate_paths.fetch(index)]).fetch(0)
        other_certificate = File.read(other, encoding: "UTF-8")
        refute_match(/\b#{Regexp.escape(theorem)}\b/, other_certificate)
      end

      eval(src)
      context = Object.new.extend(RSpec::Matchers)
      (0...17).each do |t|
        matcher = context.public_send("batch_band_#{t}")
        (-1..17).each do |x|
          expected = t > x && x % 2 == 1
          assert_equal expected, matcher.matches?(x)
          if expected
            assert_raises(RSpec::Expectations::ExpectationNotMetError) { context.expect(x).not_to matcher }
          else
            assert context.expect(x).not_to(matcher)
          end
        end
      end
    end
  end

  def test_in_band_decision
    src = <<~RUBY
      RSpec::Matchers.define(:in_band) do |lo, hi|
        match { |x| (lo...hi).cover?(x) ? x.odd? : false }
        match_when_negated { |x| !x.between?(lo, hi) }
      end
    RUBY

    audit = scan(src)
    assert_equal 2, audit.proofs.size
    assert audit.proofs.all? { |row| row.first["dispatch"] == "unknown" }

    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit, dir)
      assert_equal %w[proved proved], audit.proofs.map { |row| row.first["status"] }

      eval(src)
      context = Object.new.extend(RSpec::Matchers)
      (-3..3).each do |lo|
        (-3..3).each do |hi|
          matcher = context.in_band(lo, hi)
          (-4..4).each do |x|
            assert_equal(lo <= x && x < hi && x % 2 == 1, matcher.matches?(x))
            assert_equal(x < lo || x > hi, matcher.does_not_match?(x))
          end
        end
      end

      entry = audit.proofs.fetch(0).first
      assert_equal "proved", entry.fetch("decision_check")
      assert_equal "proved", audit.proofs.fetch(1).first.fetch("decision_check")
      predicate = entry.fetch("decision_predicate")
      assert_includes predicate, "GenBranch.covers"
      forged = predicate.sub("true x", "false x")
      refute_equal predicate, forged
      certificate_path = File.join(dir, entry.fetch("decision_certificate"))
      original = File.read(certificate_path, encoding: "UTF-8")
      tampered = original.sub(predicate, forged)
      refute_equal original, tampered
      assert_equal "unknown", RailsFormal::GenAudit.verify(dir, "tampered.lean", tampered)["status"]
    end
  end

  def test_combined_decision
    src = <<~RUBY
      RSpec::Matchers.define(:within_odd) do |t|
        match { |a| a.abs < t && a.odd? }
        match_when_negated { |a| a < t ? a.odd? : a.even? }
      end
    RUBY

    audit = scan(src)
    assert_equal 2, audit.proofs.size
    assert audit.proofs.all? { |row| row.first["dispatch"] == "unknown" }

    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit, dir)
      assert_equal %w[proved proved], audit.proofs.map { |row| row.first["status"] }
      audit.proofs.each do |row, _theorem, _code|
        assert_equal "proved", row["decision_check"]
        assert_includes row.fetch("decision_predicate"), "%"
      end

      eval(src)
      context = Object.new.extend(RSpec::Matchers)
      matcher = context.within_odd(3)
      (-4..4).each do |x|
        assert_equal(x.abs < 3 && x.odd?, matcher.matches?(x))
        assert_equal(x < 3 ? x.odd? : x.even?, matcher.does_not_match?(x))
      end

      entry = audit.proofs.fetch(0).first
      certificate_path = File.join(dir, entry.fetch("decision_certificate"))
      original = File.read(certificate_path, encoding: "UTF-8")
      forged = original.sub("% (2 : Int)", "% (3 : Int)")
      refute_equal original, forged
      assert_equal "unknown", RailsFormal::GenAudit.verify(dir, "forged.lean", forged)["status"]
    end
  end

  def test_direct_blocks
    src = <<~RUBY
      RSpec::Matchers.define(:near_target) { |e, delta| match { |a| (a-e).abs <= delta } }
      RSpec::Matchers.define(:is_odd_number) { match { |a| a.odd? } }
    RUBY
    audit = scan(src)
    assert_equal 2, audit.proofs.size
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal %w[proved proved],audit.proofs.map { |row| row.first["status"] }
    end
    eval(src)
    context = Object.new.extend(RSpec::Matchers)
    (-4..4).each do |x|
      assert_equal (1..3).cover?(x),context.near_target(2,1).matches?(x)
      assert_equal x % 2 == 1,context.is_odd_number.matches?(x)
    end
  end

  def test_swapped_capture_fails_lean
    audit = scan("RSpec::Matchers.define(:inside) { |lo, hi| match { |x| x > lo } }")
    entry, _, code = audit.proofs.fetch(0)
    assert_equal "unknown",entry["dispatch"]
    assert_equal ["bound",1],code[1].last
    code[1][-1] = ["bound",2]
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal "unknown",entry["status"]
    end
  end

  def test_uncertain_capture_and_redefinition
    ["|x| match { |x| x > 1 }", "match { |a| a > free }",
     "match { |a| a > 1 }; match { |a| a < 1 }",
     "|x=1| match { |a| a > x }", "match { |a| a.abs.digits == [1] }"].each do |body|
      audit = scan("RSpec::Matchers.define(:example) { #{body} }")
      assert_empty audit.proofs
      assert_equal "unknown",audit.units.first["methods"].first.fetch("status")
    end
  end
end
