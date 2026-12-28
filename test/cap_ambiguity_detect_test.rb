# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/cap_ambiguity_detect"

class CapAmbiguityDetectTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  ALWAYS_UNKNOWN_KEYS = %w[
    unbounded_candidate_space_completeness
    arbitrary_predicate_ambiguity_decidability
  ].freeze

  def ruby_discount_a(price, rate)
    price * (100 - rate) / 100
  end

  def ruby_discount_b(price, rate)
    price - price * rate / 100
  end

  def assert_always_unknown(document)
    ALWAYS_UNKNOWN_KEYS.each do |key|
      assert_equal "unknown", document.fetch(key), "missing/incorrect #{key}: #{document.inspect}"
    end
  end

  def assert_proved_certificate(result, expected_theorem_substring)
    certificate = result.fetch("certificate")
    assert_equal "proved", certificate.fetch("status"), certificate.inspect
    assert_equal "proved", result.dig("certificate", "status")
    assert_equal "verified", result.dig("ruby_execution", "status")
    assert_equal "ruby", result.dig("ruby_execution", "engine")
    assert_equal "3.4.13", result.dig("ruby_execution", "ruby_version")
    filename = certificate.fetch("file")
    base_dir = result["output_dir"] || certificate["output_dir"]
    assert File.file?(File.join(base_dir, filename)), "missing certificate #{filename}"
    source = File.read(File.join(base_dir, filename), encoding: "UTF-8")
    assert_includes source, "namespace CapAmbiguityDetect"
    assert_includes source, expected_theorem_substring
    assert_includes source, "#print axioms"
    refute_includes source, "sorry"
    refute_includes source, "native_decide"
    refute_includes source, "admit"
  end

  def clone_spec(spec)
    JSON.parse(JSON.generate(spec))
  end

  def test_readme_discount_rounding_agreement_and_101_10_disagreement
    assert_equal "ruby", RUBY_ENGINE
    assert_equal "3.4.13", RUBY_VERSION

    readme_expectations = [
      [1000, 10, 900],
      [2000, 20, 1600],
      [5000, 50, 2500],
      [1000, 0, 1000]
    ]
    readme_expectations.each do |price, rate, expected|
      assert_equal expected, ruby_discount_a(price, rate)
      assert_equal expected, ruby_discount_b(price, rate)
      assert_equal ruby_discount_a(price, rate), ruby_discount_b(price, rate)
    end
    assert_equal 90, ruby_discount_a(101, 10)
    assert_equal 91, ruby_discount_b(101, 10)
    refute_equal ruby_discount_a(101, 10), ruby_discount_b(101, 10)

    spec = {
      "kind" => "discount_rounding",
      "left" => { "candidate_id" => "spec_A", "variant" => "A" },
      "right" => { "candidate_id" => "spec_B", "variant" => "B" },
      "agreement_inputs" => readme_expectations.map { |price, rate, _| [price, rate] }
    }
    Dir.mktmpdir("cap_w176_discount_") do |dir|
      result = RailsFormal::CapAmbiguityDetect.analyze(spec, dir)

      assert_equal "ambiguous", result.fetch("status"), result.inspect
      assert_always_unknown(result)
      assert_equal "ambiguous", result.fetch("pairs").first.fetch("status")
      assert_equal [101, 10], result.dig("pairs", 0, "witness", "input")
      assert_equal 90, result.dig("pairs", 0, "witness", "left_output")
      assert_equal 91, result.dig("pairs", 0, "witness", "right_output")
      assert_equal true, result.dig("pairs", 0, "witness", "different")
      assert_equal true, result.dig("pairs", 0, "ruby_execution", "witness", "different")
      assert_proved_certificate(result.fetch("pairs").first, "discountA 101 10")

      agreement = result.dig("pairs", 0, "agreement_checks")
      assert_equal 4, agreement.length
      agreement.each do |check|
        assert_equal true, check.fetch("agreed")
        assert_equal check.fetch("left_output"), check.fetch("right_output")
      end
      assert_equal readme_expectations.map { |price, rate, _| [price, rate] },
                   agreement.map { |check| check.fetch("input") }

      domain_spec = clone_spec(spec).merge(
        "domain" => { "price_multiple_of" => 100, "rate_min" => 0, "rate_max" => 100 }
      )
      domain_result = RailsFormal::CapAmbiguityDetect.analyze(domain_spec, File.join(dir, "domain"))
      assert_equal "equivalent", domain_result.fetch("status"), domain_result.inspect
      assert_always_unknown(domain_result)
      assert_proved_certificate(
        domain_result.fetch("pairs").first,
        "discount_rounding_agree_on_multiples_of_100"
      )
    end
  end

  def test_multivar_linear_equivalence_and_distinguishing_witnesses
    equivalent = {
      "kind" => "multivar_linear",
      "left" => { "candidate_id" => "linear_a", "coefficients" => [2, -3, 5] },
      "right" => { "candidate_id" => "linear_b", "a" => 2, "b" => -3, "c" => 5 }
    }
    Dir.mktmpdir("cap_w176_linear_") do |dir|
      result = RailsFormal::CapAmbiguityDetect.analyze(equivalent, dir)
      assert_equal "equivalent", result.fetch("status"), result.inspect
      assert_always_unknown(result)
      pair = result.fetch("pairs").first
      assert_equal "equivalent", pair.fetch("status")
      assert_equal 2, pair.dig("left", "a")
      assert_equal(-3, pair.dig("left", "b"))
      assert_equal 5, pair.dig("left", "c")
      assert_proved_certificate(pair, "multivar_linear_witness_sound")
      checks = pair.dig("ruby_execution", "checks")
      assert checks.length >= 3
      assert checks.all? { |row| row.fetch("agreed") }
      checks.each do |row|
        x, y = row.fetch("input")
        assert_equal 2 * x + (-3) * y + 5, row.fetch("left_output")
        assert_equal row.fetch("left_output"), row.fetch("right_output")
      end

      witness_spec = {
        "kind" => "multivar_linear",
        "left" => { "a" => 2, "b" => -3, "c" => 5 },
        "right" => { "a" => 2, "b" => 4, "c" => 5 }
      }
      witness_result = RailsFormal::CapAmbiguityDetect.analyze(witness_spec, File.join(dir, "witness"))
      assert_equal "ambiguous", witness_result.fetch("status"), witness_result.inspect
      assert_always_unknown(witness_result)
      witness_pair = witness_result.fetch("pairs").first
      assert_equal [0, 1], witness_pair.dig("witness", "input")
      assert_equal 2, witness_pair.dig("witness", "left_output")
      assert_equal 9, witness_pair.dig("witness", "right_output")
      assert_proved_certificate(witness_pair, "multivar_linear_witness_sound")
      # The witness certificate uses base linear2 semantics plus decide.
      refute_nil witness_pair.dig("certificate", "theorem_names")
    end
  end

  def test_piecewise_threshold_equivalence_and_witnesses
    specs = [
      [
        "same_threshold_values",
        { "kind" => "piecewise_threshold", "left" => { "t" => 10, "a" => 100, "b" => 200 },
          "right" => { "t" => 10, "a" => 100, "b" => 200 } },
        "equivalent"
      ],
      [
        "constant_different_thresholds",
        { "kind" => "piecewise_threshold", "left" => { "t" => 5, "a" => 7, "b" => 7 },
          "right" => { "t" => 9, "a" => 7, "b" => 7 } },
        "equivalent"
      ],
      [
        "different_right_branch",
        { "kind" => "piecewise_threshold", "left" => { "t" => 10, "a" => 1, "b" => 2 },
          "right" => { "t" => 10, "a" => 1, "b" => 3 } },
        "ambiguous"
      ],
      [
        "different_threshold",
        { "kind" => "piecewise_threshold", "left" => { "t" => 10, "a" => 1, "b" => 2 },
          "right" => { "t" => 5, "a" => 1, "b" => 2 } },
        "ambiguous"
      ]
    ]

    Dir.mktmpdir("cap_w176_piecewise_") do |dir|
      specs.each do |name, spec, expected_status|
        result = RailsFormal::CapAmbiguityDetect.analyze(spec, File.join(dir, name))
        assert_equal expected_status, result.fetch("status"), "#{name}: #{result.inspect}"
        assert_always_unknown(result)
        pair = result.fetch("pairs").first
        if expected_status == "equivalent"
          assert_proved_certificate(pair, "piecewise_equiv_iff_pointwise_all_int")
          assert_nil pair.fetch("witness")
          checks = pair.dig("ruby_execution", "checks")
          assert checks.any? { |row| row.fetch("agreed") }
        else
          assert_proved_certificate(pair, "unfold piecewise")
          witness = pair.fetch("witness")
          x = witness.fetch("input")
          assert_equal true, witness.fetch("different")
          assert_equal x <= pair.dig("left", "t") ? pair.dig("left", "a") : pair.dig("left", "b"),
                       witness.fetch("left_output")
          assert_equal x <= pair.dig("right", "t") ? pair.dig("right", "a") : pair.dig("right", "b"),
                       witness.fetch("right_output")
          refute_equal witness.fetch("left_output"), witness.fetch("right_output")
        end
      end
    end
  end

  def test_boolean_cnf_equivalence_and_witnesses
    equivalence_specs = [
      {
        "kind" => "boolean_cnf",
        "left" => { "clauses" => [["x"], ["~y", "z"]] },
        "right" => { "clauses" => [["~y", "z"], ["x"]] }
      },
      {
        "kind" => "boolean_cnf",
        "left" => { "clauses" => [["x", "y"], ["x", "~y"]] },
        "right" => { "clauses" => [["x"]] }
      }
    ]
    Dir.mktmpdir("cap_w176_cnf_") do |dir|
      equivalence_specs.each_with_index do |spec, index|
        result = RailsFormal::CapAmbiguityDetect.analyze(spec, File.join(dir, "eq_#{index}"))
        assert_equal "equivalent", result.fetch("status"), result.inspect
        assert_always_unknown(result)
        pair = result.fetch("pairs").first
        assert_proved_certificate(pair, "boolean_cnf_ambiguity_decidable")
        assert_equal 8, pair.dig("ruby_execution", "checked_assignments")
        assert_equal 8, pair.dig("ruby_execution", "checks").length
        assert pair.dig("ruby_execution", "checks").all? { |row| row.fetch("agreed") }
      end

      witness_spec = {
        "kind" => "boolean_cnf",
        "left" => { "clauses" => [["x", "y"]] },
        "right" => { "clauses" => [["x"]] }
      }
      witness_result = RailsFormal::CapAmbiguityDetect.analyze(witness_spec, File.join(dir, "witness"))
      assert_equal "ambiguous", witness_result.fetch("status"), witness_result.inspect
      assert_always_unknown(witness_result)
      witness_pair = witness_result.fetch("pairs").first
      assert_proved_certificate(witness_pair, "boolean_cnf_ambiguity_decidable")
      witness = witness_pair.fetch("witness")
      assignment = witness.fetch("assignment")
      assert_equal [false, true, false], assignment.values_at("x", "y", "z")
      assert_equal true, witness.fetch("left_output")
      assert_equal false, witness.fetch("right_output")
      assert_equal true, witness.fetch("different")
      assert_equal witness_pair.fetch("left").fetch("clauses"),
                   witness_pair.fetch("left").fetch("clauses")
    end
  end

  def test_unsupported_non_linear_and_opaque_predicates_fail_closed_as_unknown
    unsupported_specs = [
      {
        "kind" => "multivar_linear",
        "left" => { "expression" => "x * y + 1" },
        "right" => { "expression" => "x * y + 2" }
      },
      {
        "kind" => "nonlinear_arithmetic",
        "left" => { "expression" => "x * x" },
        "right" => { "expression" => "x * x" }
      },
      {
        "kind" => "piecewise_threshold",
        "left" => { "expression" => "opaque_predicate(x)" },
        "right" => { "t" => 1, "a" => 0, "b" => 1 }
      },
      {
        "kind" => "boolean_cnf",
        "left" => { "clauses" => [["w"]] },
        "right" => { "clauses" => [["x"]] }
      },
      {
        "kind" => "discount_rounding",
        "left" => { "variant" => "proc { |p, r| p / 3 }" },
        "right" => { "variant" => "B" }
      }
    ]

    Dir.mktmpdir("cap_w176_unknown_") do |dir|
      unsupported_specs.each_with_index do |spec, index|
        result = RailsFormal::CapAmbiguityDetect.analyze(spec, File.join(dir, "unknown_#{index}"))
        assert_equal "unknown", result.fetch("status"), spec.inspect
        assert_always_unknown(result)
        if result.fetch("pairs").any?
          pair = result.fetch("pairs").first
          assert_equal "unknown", pair.fetch("status")
          assert_always_unknown(pair)
          refute_equal "proved", pair.dig("certificate", "status")
        end
      end
    end
  end

  def test_tampered_certificate_is_rejected
    spec = {
      "kind" => "multivar_linear",
      "left" => { "a" => 2, "b" => -3, "c" => 5 },
      "right" => { "a" => 2, "b" => -3, "c" => 5 }
    }
    Dir.mktmpdir("cap_w176_tamper_") do |dir|
      result = RailsFormal::CapAmbiguityDetect.analyze(spec, dir)
      pair = result.fetch("pairs").first
      assert_proved_certificate(pair, "multivar_linear_witness_sound")
      certificate_path = File.join(dir, pair.dig("certificate", "file"))
      original = File.read(certificate_path, encoding: "UTF-8")
      theorem_names = pair.dig("certificate", "theorem_names")

      valid = RailsFormal::CapAmbiguityDetect.verify_certificate(
        dir, "rechecked.lean", original, expected_theorems: theorem_names
      )
      assert_equal "proved", valid.fetch("status"), valid.inspect

      tampered_statement = original.sub(
        /(linear2 2 \(-3\) 5 p\.1 p\.2\s*=\s*linear2 2 \(-3\)) 5 p\.1 p\.2/,
        '\1 6 p.1 p.2'
      )
      refute_equal original, tampered_statement
      rejected = RailsFormal::CapAmbiguityDetect.verify_certificate(
        dir, "tampered_claim.lean", tampered_statement, expected_theorems: theorem_names
      )
      assert_equal "unknown", rejected.fetch("status"), rejected.inspect
      direct = RailsFormal::GenAudit.verify(dir, "tampered_direct.lean", tampered_statement)
      assert_equal "unknown", direct.fetch("status"), direct.inspect

      sorry_source = original.sub(/theorem cap_pair_0_equivalent/, "theorem cap_pair_0_equivalent")
      sorry_source = sorry_source.sub("exact And.intro rfl (And.intro rfl rfl)", "sorry")
      rejected_sorry = RailsFormal::CapAmbiguityDetect.verify_certificate(
        dir, "sorry_certificate.lean", sorry_source, expected_theorems: theorem_names
      )
      assert_equal "unknown", rejected_sorry.fetch("status"), rejected_sorry.inspect
      assert_equal "forbidden_proof_token", rejected_sorry.fetch("reason")
    end
  end

  def test_cli_exit_codes_and_result_artifacts
    Dir.mktmpdir("cap_w176_cli_") do |dir|
      equivalent_spec = {
        "kind" => "multivar_linear",
        "left" => { "a" => 1, "b" => 2, "c" => 3 },
        "right" => { "a" => 1, "b" => 2, "c" => 3 }
      }
      equivalent_spec_path = File.join(dir, "equivalent.json")
      File.write(equivalent_spec_path, JSON.generate(equivalent_spec))
      equivalent_out = File.join(dir, "equivalent_out")
      stdout, stderr, status = run_cli(equivalent_spec_path, equivalent_out)
      assert_equal 0, status.exitstatus, "stdout=#{stdout}\nstderr=#{stderr}"
      document = JSON.parse(stdout)
      assert_equal "equivalent", document.fetch("status")
      assert_always_unknown(document)
      assert File.file?(File.join(equivalent_out, "cap_ambiguity_result.json"))
      assert File.file?(File.join(equivalent_out, "result.json"))
      assert_equal "equivalent",
                   JSON.parse(File.read(File.join(equivalent_out, "cap_ambiguity_result.json"))).fetch("status")

      ambiguous_spec = {
        "kind" => "piecewise_threshold",
        "left" => { "t" => 3, "a" => 10, "b" => 20 },
        "right" => { "t" => 3, "a" => 10, "b" => 21 }
      }
      ambiguous_spec_path = File.join(dir, "ambiguous.json")
      File.write(ambiguous_spec_path, JSON.generate(ambiguous_spec))
      ambiguous_out = File.join(dir, "ambiguous_out")
      stdout, stderr, status = run_cli(ambiguous_spec_path, ambiguous_out)
      assert_equal 0, status.exitstatus, "stdout=#{stdout}\nstderr=#{stderr}"
      ambiguous_document = JSON.parse(stdout)
      assert_equal "ambiguous", ambiguous_document.fetch("status")
      assert_always_unknown(ambiguous_document)

      unknown_spec = {
        "kind" => "opaque_arbitrary_predicate",
        "left" => { "expression" => "f(x)" },
        "right" => { "expression" => "g(x)" }
      }
      unknown_spec_path = File.join(dir, "unknown.json")
      File.write(unknown_spec_path, JSON.generate(unknown_spec))
      unknown_out = File.join(dir, "unknown_out")
      stdout, stderr, status = run_cli(unknown_spec_path, unknown_out)
      assert_equal 1, status.exitstatus, "stdout=#{stdout}\nstderr=#{stderr}"
      unknown_document = JSON.parse(stdout)
      assert_equal "unknown", unknown_document.fetch("status")
      assert_always_unknown(unknown_document)

      _stdout, _stderr, bad_args = Open3.capture3(
        RbConfig.ruby, File.join(REPO_ROOT, "tools", "cap_ambiguity_detect.rb"),
        chdir: REPO_ROOT
      )
      assert_equal 2, bad_args.exitstatus

      _stdout, _stderr, missing_arg = Open3.capture3(
        RbConfig.ruby, File.join(REPO_ROOT, "tools", "cap_ambiguity_detect.rb"),
        equivalent_spec_path, chdir: REPO_ROOT
      )
      assert_equal 2, missing_arg.exitstatus

      _stdout, _stderr, missing_file = run_cli(File.join(dir, "does_not_exist.json"), File.join(dir, "x"))
      assert_equal 2, missing_file.exitstatus

      malformed_path = File.join(dir, "malformed.json")
      File.write(malformed_path, "{not json")
      _stdout, _stderr, malformed = run_cli(malformed_path, File.join(dir, "malformed_out"))
      assert_equal 2, malformed.exitstatus
    end
  end

  def run_cli(spec_path, output_dir)
    Open3.capture3(
      RbConfig.ruby, File.join(REPO_ROOT, "tools", "cap_ambiguity_detect.rb"),
      spec_path, output_dir, chdir: REPO_ROOT
    )
  end
end
