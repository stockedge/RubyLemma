# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "json"
require "open3"
require_relative "../tools/rails_formal"

class Rf36ItfTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  MODEL = File.join(ROOT, "test/fixtures/quint/counterexample_minimizer.qnt")

  def test_real_quint_transition_mutation_emits_detectable_violation_itf
    quint = ENV.fetch("QUINT_BIN", File.join(ROOT, "tools/quint/node_modules/.bin/quint"))
    version_status = system(quint, "--version", out: File::NULL, err: File::NULL)
    skip "Quint package is not installed" unless version_status

    source = File.read(MODEL, encoding: Encoding::UTF_8)
    original_transition = "action increment = counter' = counter + 1"
    mutant_transition = "action increment = counter' = counter + 3"
    assert_equal 1, source.scan(original_transition).length, "mutation target must be unique"

    Dir.mktmpdir("rf36-quint-transition-mutation-") do |directory|
      mutant_model = File.join(directory, "counterexample_minimizer_mutant.qnt")
      itf_pattern = File.join(directory, "mutant-{seq}.itf.json")
      File.write(mutant_model, source.sub(original_transition, mutant_transition), encoding: Encoding::UTF_8)

      original_out, original_err, original_status = RailsFormalCLI.capture(
        [quint, "run", MODEL, "--backend=typescript", "--invariant", "below_three",
         "--max-steps", "1", "--max-samples", "20", "--seed", "1"],
        chdir: ROOT, timeout: 30
      )
      assert_equal 0, original_status, "#{original_out} #{original_err}"

      stdout, stderr, status = RailsFormalCLI.capture(
        [quint, "run", mutant_model, "--backend=typescript", "--invariant", "below_three",
         "--max-steps", "1", "--max-samples", "20", "--seed", "1", "--out-itf", itf_pattern],
        chdir: ROOT, timeout: 30
      )

      assert_equal 1, status, "mutated transition should violate below_three: #{stdout}\n#{stderr}"
      assert_match(/invariant violated/i, stdout + stderr)
      itf_paths = Dir.children(directory).grep(/\Amutant-\d+\.itf\.json\z/).map { |name| File.join(directory, name) }
      assert_equal 1, itf_paths.length, "Quint must materialize the violation ITF (stdout=#{stdout.inspect}, stderr=#{stderr.inspect}, files=#{Dir.children(directory).inspect})"

      itf = JSON.parse(File.read(itf_paths.fetch(0), encoding: Encoding::UTF_8))
      assert_equal "violation", itf.dig("#meta", "status")
      assert_equal "counterexample_minimizer_mutant.qnt", File.basename(itf.dig("#meta", "source"))
      assert_equal 2, itf.fetch("states").length
      observed = itf.fetch("states").map { |state| Integer(state.fetch("counter").fetch("#bigint")) }
      assert_equal [0, 3], observed
      assert_operator observed.last, :>=, 3
    end
  end
end
