require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/yarv_source_bridge"

class YarvCompoundLocalsTest < Minitest::Test
  B = RailsFormal::YarvSourceBridge
  VALUES = [-2**72, -1, 0, 1, 2, 3, 2**72]

  def test_compound_local_assignments_and_final_return
    examples = {
      "a += a*b; b -= a; a *= b" => ->(a, b) { a * (1+b) * (b - a * (1+b)) },
      "if a < b then a -= b else b -= a end" => ->(a, b) { -(a-b).abs },
      "a += a * b; a" => ->(a, b) { a + a * b },
      "a += a * b; a -= b" => ->(a, b) { a + a * b - b },
      "a -= b" => ->(a, b) { a - b },
      "x = a + b; x *= a - b; x" => ->(a, b) { (a + b) * (a - b) },
      "x = a + b; y = a - b; x *= y; y *= x; x + y" =>
        ->(a, b) { x = (a + b) * (a - b); y = (a - b) * x; x + y },
      "a *= b; x = a + b; b *= x; a + b" =>
        ->(a, b) { a1 = a * b; b1 = b * (a1 + b); a1 + b1 }
    }

    Dir.mktmpdir do |dir|
      examples.each do |body, oracle|
        result = B.analyze(params: %w[a b], body: body, dir: dir)
        assert_equal "proved", result["status"], result.dig("certificate", "diagnostic") || body
        proof = File.read(File.join(dir, "source_yarv.lean"))
        assert_includes proof, "theorem rawSourceReturns"
        if result["instructions"].any? { |op| op["op"] == "setlocal" && op["idx"] >= 2 }
          assert_includes proof, "else YarvVal.nilVal"
        end
        assert_match(/\.setlocal_WC_0 \d+/, proof)

        fn = RubyVM::InstructionSequence.compile(
          "proc { |a,b| #{body} }", peephole_optimization: false
        ).eval
        VALUES.repeated_permutation(2) do |a, b|
          assert_equal oracle.call(a, b), fn.call(a, b), "#{body} at #{[a, b].inspect}"
        end
      end
    end
  end

  def test_compound_assignment_rejects_uninitialized_and_unsupported_cases
    Dir.mktmpdir do |dir|
      ["x *= a + b; x", "a *= b.to_s; a", "a /= b", "a += false", "x = a < b; x -= a", "a ||= b"].each do |body|
        assert_equal "unknown", B.analyze(params: %w[a b], body: body, dir: dir)["status"], body
      end
      assert_empty Dir.children(dir)
    end
  end

  def test_malformed_compound_assignment_setlocal_slot
    Dir.mktmpdir do |dir|
      result = B.analyze(params: %w[a b], body: "a *= b", dir: dir)
      assert_equal "proved", result["status"], result.dig("certificate", "diagnostic")
      proof = File.read(File.join(dir, "source_yarv.lean"))
      missing = proof.sub(/^def rawBlock .*$/) { |line| line.sub(".dup", ".nop") }
      refute_equal proof, missing
      assert_equal "unknown", RailsFormal::GenAudit.verify(dir, "missing_dup.lean", missing)["status"]
      pattern = /\.setlocal_WC_0 \d+/
      [0, 3].each do |slot|
        altered = proof.sub(/^def rawBlock .*$/) { |line| line.sub(pattern, ".setlocal_WC_0 #{slot}") }
        refute_equal proof, altered
        assert_equal "unknown", RailsFormal::GenAudit.verify(dir, "bad_compound_slot#{slot}.lean", altered)["status"]
      end
    end
  end
end
