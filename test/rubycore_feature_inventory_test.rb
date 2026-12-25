# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require_relative "../lib/rails_formal/rubycore_feature_inventory"

class RubyCoreFeatureInventoryTest < Minitest::Test
  I = RailsFormal::RubyCoreFeatureInventory
  ROOT = File.expand_path("..", __dir__)
  RUBY4 = ENV["RUBY4_BIN"] ||
          (File.file?("C:/Ruby40-x64/bin/ruby.exe") ? "C:/Ruby40-x64/bin/ruby.exe" : RbConfig.ruby)

  def inventory
    I.load(root: ROOT)
  end

  def test_inventory_has_explicit_axes_and_denominators
    report = I.validate(inventory, root: ROOT)
    assert_equal "valid", report.fetch("status"), report.fetch("errors").join("\n")
    assert_equal 27, report.fetch("feature_count")
    assert_equal 108, report.fetch("axis_count")
    assert_equal 10, report.fetch("unsupported_boundary_count")
    assert_equal 37, report.fetch("candidate_feature_count")
    assert_equal 27, report.dig("denominator", "feature_count")
    assert_equal 4, report.dig("denominator", "axes_per_feature")
    assert_equal({ "grammar" => 27, "semantics" => 27, "proof" => 27, "measured" => 27 }, report.fetch("axis_counts"))
    assert_equal 27, report.fetch("proof_counts").values.sum
    assert_equal 27, report.fetch("measured_counts").values.sum
    assert_equal "linked", report.dig("semantics", "status")
    assert_empty report.dig("semantics", "missing")

    features = inventory.fetch("features")
    assert(features.all? { |feature| feature.fetch("proof") == "unproved_against_mri" })
    assert(features.all? { |feature| feature.fetch("measured") == "fixture_present" })
    assert(inventory.fetch("unsupported_boundaries").all? { |boundary| boundary.fetch("expected_cruby") == "accepted" })
  end

  def test_denominator_must_count_features_and_boundaries
    document = deep_copy(inventory)
    document["denominator"]["candidate_feature_count"] = 99
    report = I.validate(document, root: ROOT)
    assert_equal "invalid", report.fetch("status")
    assert(report.fetch("errors").any? { |error| error.include?("candidate_feature_count") })
  end

  def test_grammar_axis_must_match_the_fixture_nodes
    document = minimal_inventory
    document["features"].first["grammar"] = ["NoSuchNode"]
    runner = success_runner
    report = I.run_matrix(document, ruby_bin: "ruby", root: ROOT, cruby_runner: runner,
                          rubycore_runner: fake_rubycore(expected: "12\n"), ruby4_check: -> { true })
    assert_equal "incomplete", report.fetch("status")
    assert_equal 1, report.dig("counts", "mismatched")
    positive = report.fetch("features").first.fetch("positive").first
    assert_equal "missing", positive.dig("grammar", "status")
    assert_equal ["NoSuchNode"], positive.dig("grammar", "missing")
  end

  def test_matrix_matches_cruby_and_rubycore_with_injected_runners
    report = I.run_matrix(minimal_inventory, ruby_bin: "ruby", root: ROOT, cruby_runner: success_runner,
                          rubycore_runner: fake_rubycore(expected: "12\n"), ruby4_check: -> { true })
    assert_equal "measured", report.fetch("status"), report.inspect
    assert_equal 2, report.dig("counts", "matched")
    assert_equal 2, report.dig("counts", "supported_denominator")
    assert_equal 1, report.dig("counts", "unsupported_boundaries")
    assert_equal 1, report.dig("counts", "fail_closed_boundaries")
    assert_equal 3, report.dig("counts", "candidate_denominator")
    assert_equal 3, report.dig("denominator", "candidates")
    assert_equal 3, report.dig("counts", "candidate_denominator")
    assert(report.fetch("features").all? { |feature| feature.fetch("measured") == "matched" })
    assert(report.fetch("features").all? { |feature| feature.fetch("negative").all? { |item| item.fetch("status") == "fail_closed" } })
    assert_equal "fail_closed", report.fetch("unsupported_boundaries").first.fetch("status")
  end

  def test_observable_stdout_is_not_coerced_to_a_json_value
    refute_equal I.normalize_result("12\n"), I.normalize_result("12.0\n")
    refute_equal I.normalize_result("12\n"), I.normalize_result("12")
    assert_equal I.normalize_result("12\n"), I.normalize_result("12\r\n")
  end

  def test_matrix_reports_a_mismatch_instead_of_claiming_coverage
    runner = fake_rubycore(expected: "12\n")
    mismatched = lambda do |path, ruby|
      if File.basename(path) == "conditionals.rb"
        [JSON.generate({ "exception" => nil, "timed_out" => false, "stdout" => "99\n" }),
         "", Struct.new(:success?).new(true)]
      else
        runner.call(path, ruby)
      end
    end

    report = I.run_matrix(minimal_inventory, ruby_bin: "ruby", root: ROOT, cruby_runner: success_runner,
                          rubycore_runner: mismatched, ruby4_check: -> { true })
    assert_equal "incomplete", report.fetch("status")
    assert_equal 1, report.dig("counts", "mismatched")
    assert_equal 1, report.dig("counts", "matched")
  end

  def test_timed_out_or_fuel_exhausted_fixtures_are_blocked_not_matched
    timed_out = lambda do |path, _ruby|
      if File.basename(path) == "conditionals.rb"
        [JSON.generate({ "exception" => nil, "timed_out" => true, "stdout" => "" }),
         "", Struct.new(:success?).new(true)]
      else
        fake_rubycore(expected: "12\n").call(path, _ruby)
      end
    end

    report = I.run_matrix(minimal_inventory, ruby_bin: "ruby", root: ROOT, cruby_runner: success_runner,
                          rubycore_runner: timed_out, ruby4_check: -> { true })
    assert_equal "incomplete", report.fetch("status")
    assert_equal 1, report.dig("counts", "blocked")
    conditionals = report.fetch("features").find { |feature| feature.fetch("id") == "conditionals_and_booleans" }
    assert_equal "blocked", conditionals.fetch("measured")
    assert_match(/timed out/, conditionals.fetch("positive").first.fetch("reason"))

    out_of_fuel = lambda do |path, _ruby|
      if File.basename(path) == "local_variables.rb"
        ["", "out of fuel", Struct.new(:success?).new(false)]
      else
        fake_rubycore(expected: "12\n").call(path, _ruby)
      end
    end
    report = I.run_matrix(minimal_inventory, ruby_bin: "ruby", root: ROOT, cruby_runner: success_runner,
                          rubycore_runner: out_of_fuel, ruby4_check: -> { true })
    assert_equal "incomplete", report.fetch("status")
    assert_equal 1, report.dig("counts", "blocked")
    local = report.fetch("features").find { |feature| feature.fetch("id") == "local_variables_and_assignment" }
    assert_match(/out of fuel/, local.fetch("positive").first.fetch("reason"))
  end

  def test_negative_fixture_that_rubycore_accepts_is_not_fail_closed
    accepts = lambda do |path, ruby|
      if negative_fixture?(path)
        [JSON.generate({ "exception" => nil, "timed_out" => false, "stdout" => "1\n" }),
         "", Struct.new(:success?).new(true)]
      else
        fake_rubycore(expected: "12\n").call(path, ruby)
      end
    end

    report = I.run_matrix(minimal_inventory, ruby_bin: "ruby", root: ROOT, cruby_runner: success_runner,
                          rubycore_runner: accepts, ruby4_check: -> { true })
    assert_equal "incomplete", report.fetch("status")
    assert_equal 2, report.dig("counts", "mismatched")
  end

  def test_negative_fixture_must_exercise_the_reported_grammar
    document = minimal_inventory
    document["features"].first["negative_fixtures"] = ["test/fixtures/rubycore/features/negative_dispatch.rb"]
    report = I.run_matrix(document, root: ROOT, cruby_runner: success_runner,
                          rubycore_runner: fake_rubycore(expected: "12\n"), ruby4_check: -> { true })
    assert_equal "incomplete", report.fetch("status")
    assert_equal "invalid_fixture", report.dig("features", 0, "negative", 0, "status")
    assert_includes report.dig("features", 0, "negative", 0, "grammar", "missing"), "LocalVariableWriteNode"
  end

  def test_negative_resources_crashes_and_invalid_output_do_not_count_as_rejections
    [
      ["", "timeout after 5s", 1],
      ["", "out of fuel", 3],
      ["", "Error: cannot start RubyCore", 3],
      ["not JSON", "", 0],
      ["{}", "", 0],
      ["null", "", 0],
      ["", "Error: unmodeled constant Thread", 3]
    ].each do |out, err, code|
      runner = lambda do |path, ruby|
        next fake_rubycore(expected: "12\n").call(path, ruby) unless negative_fixture?(path)

        [out, err, Struct.new(:success?, :exitstatus).new(code.zero?, code)]
      end
      report = I.run_matrix(minimal_inventory, root: ROOT, cruby_runner: success_runner,
                            rubycore_runner: runner, ruby4_check: -> { true })
      assert_equal "incomplete", report.fetch("status"), err
      assert_equal 0, report.dig("counts", "fail_closed_boundaries")
      assert_equal 0, report.dig("counts", "matched")
    end
  end

  def test_unsupported_boundary_that_rubycore_accepts_blocks_the_matrix
    accepts = lambda do |path, ruby|
      if path.end_with?("eval_of_string.rb")
        [JSON.generate({ "exception" => nil, "timed_out" => false, "stdout" => "2\n" }),
         "", Struct.new(:success?).new(true)]
      else
        fake_rubycore(expected: "12\n").call(path, ruby)
      end
    end

    report = I.run_matrix(minimal_inventory, ruby_bin: "ruby", root: ROOT, cruby_runner: success_runner,
                          rubycore_runner: accepts, ruby4_check: -> { true })
    assert_equal "incomplete", report.fetch("status")
    assert_equal 1, report.dig("counts", "unexpected_accepts")
  end

  def test_axis_entries_must_be_nonempty
    document = minimal_inventory
    document["features"].first["grammar"] = []
    report = I.validate(document, root: ROOT)
    assert_equal "invalid", report.fetch("status")
    assert(report.fetch("errors").any? { |error| error.include?("grammar must list") })
  end

  def test_semantics_module_must_be_vendored
    document = minimal_inventory
    document["features"].first["semantics"] = ["RubyCore.NotARealModule"]
    report = I.validate(document, root: ROOT)
    assert_equal "invalid", report.fetch("status")
    assert(report.fetch("errors").any? { |error| error.include?("RubyCore.NotARealModule") })
  end

  def test_matrix_is_blocked_without_ruby4
    report = I.run_matrix(minimal_inventory, ruby_bin: "ruby", root: ROOT, ruby4_check: -> { false })
    assert_equal "blocked", report.fetch("status")
    assert_match(/Ruby >= 4\.0/, report.fetch("reason"))
    assert_empty report.fetch("features")
  end

  # Real CRuby 4 vs RubyCore differential over representative features and one
  # fail-closed boundary. The full 27-feature matrix runs in CI and via
  # `tools/rubycore_feature_matrix.rb matrix`; this subset keeps the unit suite
  # honest without hiding the full denominator.
  def test_real_cruby4_rubycore_differential_for_representative_features
    skip "Ruby 4 interpreter is unavailable at #{RUBY4}" unless File.file?(RUBY4) && I.ruby4?(RUBY4)
    skip "lake is not on PATH" unless system("lake", "--version", out: File::NULL, err: File::NULL)
    rubycore = File.join(ROOT, "vendor/ruby-lean/ruby-lean/.lake/build/bin/rubycore")
    rubycore = "#{rubycore}.exe" if !File.file?(rubycore) && File.file?("#{rubycore}.exe")
    skip "rubycore is not built; run `lake build rubycore` under vendor/ruby-lean/ruby-lean" unless File.file?(rubycore)

    document = deep_copy(inventory)
    keep = %w[local_variables_and_assignment blocks dynamic_dispatch_and_send integer_division_and_modulo exception_ensure_and_retry]
    document["features"] = document.fetch("features").select { |feature| keep.include?(feature.fetch("id")) }
    document["unsupported_boundaries"] = document.fetch("unsupported_boundaries").select { |boundary| %w[eval_of_string threads].include?(boundary.fetch("id")) }
    document["denominator"]["feature_count"] = document["features"].length
    document["denominator"]["unsupported_boundary_count"] = document["unsupported_boundaries"].length
    document["denominator"]["candidate_feature_count"] = document["features"].length + document["unsupported_boundaries"].length

    report = I.run_matrix(document, ruby_bin: RUBY4, root: ROOT)
    assert_equal "measured", report.fetch("status"), JSON.pretty_generate(report.fetch("features").map { |f| [f["id"], f["positive"].map { |p| p["reason"] }] })
    assert_equal keep.length, report.dig("counts", "matched")
    assert_equal 2, report.dig("counts", "fail_closed_boundaries")
    assert_match(/\A4\./, report.dig("environment", "ruby_version"))
    report.fetch("features").each do |feature|
      assert(feature.fetch("positive").all? { |item| item.dig("grammar", "status") == "matched" }, feature.fetch("id"))
    end
  end

  private

  def deep_copy(value)
    JSON.parse(JSON.generate(value))
  end

  def negative_fixture?(path)
    base = File.basename(path)
    base.start_with?("negative_") || base == "unsupported_require.rb" || path.include?("/boundaries/")
  end

  def success_runner
    lambda do |path|
      base = File.basename(path)
      value =
        case base
        when "local_variables.rb" then "12\n"
        when "conditionals.rb" then "12\n"
        when "negative_local_variables.rb", "negative_conditionals.rb", "eval_of_string.rb" then ""
        else "12\n"
        end
      [value, "", Struct.new(:success?).new(true)]
    end
  end

  def fake_rubycore(expected:)
    lambda do |path, _ruby|
      if negative_fixture?(path)
        error = path.end_with?("eval_of_string.rb") ? "eval of string (out of scope)" : "require of an unmodeled library: socket"
        ["", "Error: #{error}", Struct.new(:success?, :exitstatus).new(false, 3)]
      else
        [JSON.generate({ "exception" => nil, "timed_out" => false, "stdout" => expected }),
         "", Struct.new(:success?).new(true)]
      end
    end
  end

  def minimal_inventory
    {
      "schema_version" => 2,
      "axes" => %w[grammar semantics proof measured],
      "resource_limits" => { "timeout_seconds" => 5, "fuel" => 1000 },
      "denominator" => {
        "unit" => "feature",
        "feature_count" => 2,
        "axes_per_feature" => 4,
        "unsupported_boundary_count" => 1,
        "candidate_feature_count" => 3
      },
      "features" => [
        {
          "id" => "local_variables_and_assignment",
          "grammar" => ["LocalVariableWriteNode"],
          "semantics" => %w[RubyCore.Interp.Kont RubyCore.Machine],
          "proof" => "unproved_against_mri",
          "proof_evidence" => [],
          "measured" => "fixture_present",
          "fixtures" => ["test/fixtures/rubycore/features/local_variables.rb"],
          "negative_fixtures" => ["test/fixtures/rubycore/features/negative_local_variables.rb"]
        },
        {
          "id" => "conditionals_and_booleans",
          "grammar" => ["IfNode"],
          "semantics" => %w[RubyCore.Interp.Kont],
          "proof" => "unproved_against_mri",
          "proof_evidence" => [],
          "measured" => "fixture_present",
          "fixtures" => ["test/fixtures/rubycore/features/conditionals.rb"],
          "negative_fixtures" => ["test/fixtures/rubycore/features/negative_conditionals.rb"]
        }
      ],
      "unsupported_boundaries" => [
        {
          "id" => "eval_of_string",
          "reason" => "RubyCore rejects eval; CRuby accepts it.",
          "fixture" => "test/fixtures/rubycore/boundaries/eval_of_string.rb",
          "expected_cruby" => "accepted"
        }
      ]
    }
  end
end
