# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "timeout"
require "tmpdir"
require_relative "../lib/rails_formal/semantic_diff"
require_relative "../lib/rails_formal/hoare_oracle"

# Regression tests for the strengthened Hoare-obligation conditions in #30.
# Every fixture is neutral and finite. Z3 is a real external solver; if it is
# not installed the oracle comparison is skipped, never treated as passed.
class HoareObligationsR1R5Test < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  H = RailsFormal::HoareObligations
  O = RailsFormal::HoareOracle
  LIMIT_SECONDS = 10

  def fixture(name)
    JSON.parse(File.read(File.join(ROOT, "test/fixtures/spec_views/hoare/#{name}.json")))
  end

  def states(rows)
    rows.map { |row| row.sort.to_h }
  end

  def test_r1_r3_counterexample_a_reachable_set_is_only_the_initial_state
    report = Timeout.timeout(LIMIT_SECONDS) { H.generate(fixture("counterexample_a")) }
    assert_equal "invalid", report.fetch("status")
    assert_equal [{ "x" => 0 }], states(report.fetch("reachable_states"))
    refute(report.fetch("transitions").any? { |row| row["operation"] == "disabled_a" })
    assert_equal "contradictory", report.fetch("obligations").find { |row| row["id"] == "disabled_a/enabledness" }.fetch("status")
    assert_equal "inconclusive", report.fetch("obligations").find { |row| row["id"] == "unreachable_b/reachability" }.fetch("status")
    assert_equal "vacuous", report.fetch("obligations").find { |row| row["id"] == "unreachable_b_ok/post" }.fetch("status")
    assert_equal "vacuous", report.fetch("obligations").find { |row| row["id"] == "unreachable_b/precondition-satisfiability" }.fetch("status")
  end

  def test_r1_r3_counterexample_c_source_state_is_unreachable_and_non_vacuity_fails
    report = Timeout.timeout(LIMIT_SECONDS) { H.generate(fixture("counterexample_c")) }
    assert_equal "invalid", report.fetch("status")
    assert_equal [{ "x" => 0 }], states(report.fetch("reachable_states"))
    assert(report.fetch("problems").any? { |problem| problem.include?("no reachable source state") })
    post = report.fetch("obligations").find { |row| row["id"] == "unreachable_c_ok/post" }
    refute_equal "passed", post.fetch("status")
    assert_equal 0, post.fetch("reachable_enabled_states")
  end

  def test_r2_r3_counterexample_b_reports_out_of_domain_update_without_looping
    report = Timeout.timeout(LIMIT_SECONDS) { H.generate(fixture("counterexample_b")) }
    assert_equal "invalid", report.fetch("status")
    assert_equal [{ "x" => 0 }, { "x" => 1 }], states(report.fetch("reachable_states")).sort_by { |state| state.fetch("x") }
    assert(report.fetch("problems").any? { |problem| problem.include?("invalid update outside the declared domain") })
    post = report.fetch("obligations").find { |row| row["id"] == "increment_ok/post" }
    assert_equal "failed", post.fetch("status")
    assert_equal "out_of_domain_update", post.fetch("witness").fetch("kind")
    assert_equal({ "x" => 1 }, post.fetch("witness").fetch("environment"))
    assert(post.fetch("out_of_domain").any?)
    refute(report.fetch("reachable_states").include?({ "x" => 2 }))
  end

  def test_r2_search_limit_stops_as_incomplete_not_passed
    model = fixture("counterexample_b")
    model["limits"] = { "max_states" => 1, "max_transitions" => 10, "max_steps" => 10 }
    report = H.generate(model)
    assert_equal "invalid", report.fetch("status")
    refute(report.fetch("complete"))
    assert_equal "incomplete", report.fetch("search").fetch("status")
    assert(report.fetch("problems").any? { |problem| problem.include?("exceeds max_states") })
    assert(report.fetch("obligations").empty?)
  end

  def test_r3_nondeterministic_single_outcome_violation_is_failed_with_witness
    report = Timeout.timeout(LIMIT_SECONDS) { H.generate(fixture("nondeterministic_violation")) }
    assert_equal "invalid", report.fetch("status")
    flip = report.fetch("obligations").find { |row| row["id"] == "flip/post" }
    assert_equal "failed", flip.fetch("status")
    assert_equal "post_violation", flip.fetch("witness").fetch("kind")
    assert_equal({ "x" => 0 }, flip.fetch("witness").fetch("from"))
    assert_equal({ "x" => 1 }, flip.fetch("witness").fetch("to"))
    assert_equal false, RailsFormal::SpecExpression.truthy?(RailsFormal::SpecExpression.evaluate("x == 0", flip.fetch("witness").fetch("to")))
    assert_equal "failed", report.fetch("obligations").find { |row| row["id"] == "nondeterministic/outcome-coverage" }.fetch("status")
  end

  def test_r1_r3_initial_out_of_domain_is_invalid
    report = H.generate(fixture("initial_out_of_domain"))
    assert_equal "invalid", report.fetch("status")
    assert(report.fetch("problems").any? { |problem| problem.include?("outside its domain") })
    assert_empty report.fetch("reachable_states")
    assert_empty report.fetch("obligations")
  end

  def test_r3_unevaluable_guard_is_unsupported_not_false
    report = H.generate(fixture("unevaluable_guard"))
    assert_equal "invalid", report.fetch("status")
    assert(report.fetch("problems").any? { |problem| problem.include?("evaluation failed") && problem.include?("division by zero") })
    post = report.fetch("obligations").find { |row| row["id"] == "divide/post" }
    refute_equal "passed", post.fetch("status")
    assert_includes %w[unsupported failed], post.fetch("status")
    assert(report.fetch("obligations").none? { |row| row["status"] == "passed" && row["kind"] == "postcondition" && row["checked_states"].to_i.zero? })
  end

  def test_r4_independent_fixed_point_and_z3_match_state_sets_transitions_and_witnesses
    normal = JSON.parse(File.read(File.join(ROOT, "test/fixtures/spec_views/hoare_leave.json")))
    { "hoare_leave" => normal, "counterexample_a" => fixture("counterexample_a"),
      "counterexample_b" => fixture("counterexample_b"), "counterexample_c" => fixture("counterexample_c"),
      "nondeterministic_violation" => fixture("nondeterministic_violation") }.each do |name, model|
      report = H.generate(model)
      fixed = O.fixed_point_reachable(model)
      if name == "counterexample_b"
        assert_equal "incomplete", fixed.fetch("status"), name
        assert(fixed.fetch("problems").any? { |problem| problem.include?("out of domain") }, name)
      else
        assert_equal "complete", fixed.fetch("status"), "#{name}: #{fixed.fetch('problems').inspect}"
      end
      assert_equal states(report.fetch("reachable_states")).sort_by(&:to_s),
                   states(fixed.fetch("reachable")).sort_by(&:to_s), name

      z3 = O.reachable_states(model, include_transitions: true)
      if z3.fetch("status") == "unavailable"
        flunk "Z3 is required in CI" if ENV["CI"] == "true"
        skip "Z3_BIN is not available"
      end
      assert_equal "complete", z3.fetch("status"), "#{name}: #{z3.inspect}"
      assert_equal states(report.fetch("reachable_states")).sort_by(&:to_s),
                   states(z3.fetch("reachable")).sort_by(&:to_s), name
      production_pairs = report.fetch("transitions").map { |row| [states([row.fetch("from")]).first, states([row.fetch("to")]).first] }.uniq.sort_by(&:to_s)
      oracle_pairs = z3.fetch("transitions").map { |row| [states([row.fetch("from")]).first, states([row.fetch("to")]).first] }.uniq.sort_by(&:to_s)
      assert_equal production_pairs, oracle_pairs, name
      audit = O.verify_report(model, report)
      assert_equal "passed", audit.fetch("status"), "#{name}: #{audit.fetch('problems').inspect}"
    end
  end

  def test_r4_normal_example_distinguishes_declared_state_checks_from_reachable_guarantees
    model = JSON.parse(File.read(File.join(ROOT, "test/fixtures/spec_views/hoare_leave.json")))
    report = H.generate(model)
    assert_equal "passed", report.fetch("status"), report.fetch("problems").inspect
    assert_operator report.fetch("state_space_size"), :>, report.fetch("reachable_state_count")
    assert_equal "reachable_states_only", report.dig("state_coverage", "guarantee_scope")
    assert_equal 12, report.dig("state_coverage", "declared_states")
    assert_equal 3, report.dig("state_coverage", "reachable_states")
    assert(report.fetch("reachability_witnesses").all? { |witness| witness.fetch("path").all? { |edge| edge["transition_formula"] } })
    assert_equal "passed", O.verify_report(model, report).fetch("status")
  end

  def test_c4_verifies_observation_files_and_rejects_partial_overlap
    model = JSON.parse(File.read(File.join(ROOT, "test/fixtures/spec_views/hoare_leave.json")))
    clean = H.generate(model)
    assert_equal({ "train" => 1, "eval" => 2 }, clean.dig("evidence_audit", "distinct_observations"))
    evaluation = model.fetch("evidence").last
    evaluation["sha256"] = "0" * 64
    assert_equal "invalid", H.generate(model).fetch("status")
    assert_equal "failed", O.verify_report(model, clean).fetch("status")
    evaluation["path"] = "test/fixtures/spec_views/does-not-exist.jsonl"
    assert_equal "invalid", H.generate(model).fetch("status")

    scratch = File.join(ROOT, ".lake")
    FileUtils.mkdir_p(scratch)
    Dir.mktmpdir("hoare-evidence-", scratch) do |dir|
      path = File.join(dir, "eval.jsonl")
      evaluation["path"] = Pathname.new(path).relative_path_from(Pathname.new(ROOT)).to_s
      different = '{"created":true,"used":0,"approvedCount":0}'
      duplicate = '{ "approvedCount":0, "created":false, "used":0 }'
      ["", "false", "{}", "{bad", different.sub('"used":0', '"used":0.0'),
       different.sub('"used":0', '"used":0,"used":0'),
       different.sub('"used":0', '"used":1,"\u0075sed":0'),
       different.sub('"used":0', '"used":1,"used":0'), [different, duplicate].join("\n")].each do |text|
        File.binwrite(path, text)
        evaluation["sha256"] = Digest::SHA256.hexdigest(text)
        report = H.generate(model)
        assert_equal "invalid", report.fetch("status"), text
        assert_equal "failed", O.verify_report(model, clean).fetch("status")
      end
    end
  end

  def test_c4_detects_mixed_argument_cycles_and_rejects_missing_endpoints
    model = JSON.parse(File.read(File.join(ROOT, "test/fixtures/spec_views/hoare_leave.json")))
    graph = model["arguments"]
    graph << { "from" => "source", "to" => "sink" }
    graph << { "claim" => "A", "assumption" => "B" }
    graph << { "from" => " b ", "to" => "C" }
    assert_equal "passed", H.generate(model).fetch("status")
    graph << { "claim" => "c", "assumption" => "a" }
    assert_includes H.generate(model).dig("evidence_audit", "circular_arguments"), %w[a b c a]
    [nil, {}, { "from" => "x" }, { "claim" => "a", "assumption" => " " }].each do |bad|
      model["arguments"] = [bad]
      assert_equal "invalid", H.generate(model).fetch("status")
    end
    chain = 5000.times.map { |i| { "from" => i.to_s, "to" => (i + 1).to_s } }
    assert_empty H.argument_cycles(chain)
    chain << { "from" => "5000", "to" => "4999" }
    assert_equal [%w[4999 5000 4999]], H.argument_cycles(chain)
  end

  def test_r2_rejects_oversized_products_before_enumerating_states
    model = fixture("nondeterministic_violation")
    32.times do |i|
      name = "flag#{i}"
      model["variables"][name] = "bool"
      model["domains"][name] = [true, false]
      model["initial"].first[name] = false
    end
    %i[generate transition_relation].each do |method|
      report = Timeout.timeout(LIMIT_SECONDS) { H.public_send(method, model) }
      assert_equal "invalid", report.fetch("status")
      assert_equal "max_states", report.dig("search", "reason")
      assert_equal 0, report.dig("search", "visited_states")
      assert_equal 2**33, report["state_space_size"]
    end
    assert_equal "unsupported", O.fixed_point_reachable(model)["status"]
  end

  def test_r5_missing_or_substituted_reachability_evidence_is_rejected
    model = JSON.parse(File.read(File.join(ROOT, "test/fixtures/spec_views/hoare_leave.json")))
    original = H.generate(model)
    refute_equal "passed", O.verify_report(model, { "status" => "passed" })["status"]
    mutations = [
      ->(r) { r["reachable_states"].clear; r["reachability_witnesses"].clear; r["reachable_state_count"] = 0 },
      ->(r) { r["reachability_witnesses"][-1] = r["reachability_witnesses"].first },
      ->(r) { r["reachability_witnesses"].first.delete("path") },
      ->(r) { r["reachability_witnesses"].find { |w| w["path"].any? }["path"].first["operation"] = "fake" },
      ->(r) { r["transitions"].pop; r["transition_count"] -= 1 },
      ->(r) { r["transitions"].first["outcome"] = "fake" },
      ->(r) { r["obligations"].pop },
      ->(r) { r["obligations"].first["reachable_enabled_states"] = 99 },
      ->(r) { r["obligations"].find { |row| row["kind"] == "postcondition" }["checked_states"] = "4" }
    ]
    mutations.each_with_index do |mutate, index|
      report = JSON.parse(JSON.generate(original))
      mutate.call(report)
      refute_equal "passed", O.verify_report(model, report)["status"], "mutation #{index}"
    end
  end

  def test_r5_forged_postcondition_cannot_hide_nondeterministic_failure
    model = fixture("nondeterministic_violation")
    report = H.generate(model)
    flip = report["obligations"].find { |row| row["outcome"] == "flip" }
    flip["status"] = "passed"
    flip.delete("witness")
    audit = O.verify_report(model, report)
    assert_equal "failed", audit["status"]
    assert audit["problems"].any? { |message| message.include?("flip/post") }
  end

  def test_r5_cli_rechecks_saved_evidence_against_the_model
    path = File.join(ROOT, "test/fixtures/spec_views/hoare_leave.json")
    report = H.generate(JSON.parse(File.read(path)))
    Dir.mktmpdir do |dir|
      artifact = File.join(dir, "report.json")
      [true, false].each do |valid|
        report["obligations"].clear unless valid
        File.write(artifact, JSON.generate(report))
        out, err, status = Open3.capture3(RbConfig.ruby, File.join(ROOT, "tools/spec_views.rb"),
                                         "hoare", "--model", path, "--verify-report", artifact)
        assert_equal valid, status.success?, err
        assert_equal valid, JSON.parse(out).fetch("report_accepted")
      end
    end
  end

  def test_r1_rejects_source_and_pre_omission_mutation
    assert_mutation_fails("source_pre_omitted", [
                           ["next unless source.fetch(\"value\")", "next unless true"],
                           ["next unless pre.fetch(\"value\")", "next unless true"]
                         ], "counterexample_a")
  end

  def test_r2_rejects_domain_check_omission_mutation
    assert_mutation_fails("domain_check_omitted", [
                           ["unless outside.empty?", "if false && !outside.empty?"]
                         ], "counterexample_b")
  end

  def test_r5_rejects_unknown_guard_coerced_to_false_mutation
    assert_mutation_fails("guard_error_as_false", [
                           [
                             %q{rescue SpecExpression::ParseError, SpecExpression::EvaluationError => error
      { "status" => "unsupported", "error" => "#{error.class}: #{error.message}" }},
                             %q{rescue SpecExpression::ParseError, SpecExpression::EvaluationError
      { "status" => "ok", "value" => false }}
                           ]
                         ], "unevaluable_guard")
  end

  def test_r2_finite_explorer_termination_and_completeness_theorems_are_kernel_verified
    Dir.mktmpdir("finite-explorer-proof-") do |directory|
      out_path = File.join(directory, "theorems.json")
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, "-w", File.join(ROOT, "tools/extract_theorem_evidence.rb"),
        "--theorems", "Rails.FiniteExplorer.explore_sound,Rails.FiniteExplorer.explore_complete,Rails.FiniteExplorer.partial_fuel_incomplete_witness",
        "--output", out_path,
        chdir: ROOT
      )
      assert status.success?, "extract_theorem_evidence failed: #{stdout}\n#{stderr}"
      payload = JSON.parse(File.read(out_path))
      theorems = payload.fetch("theorems")
      assert_equal 3, theorems.length
      theorems.each do |entry|
        assert_equal "Rails.FiniteExplorer", entry.fetch("module")
        assert_empty entry.fetch("axioms") - %w[propext Classical.choice Quot.sound]
        refute_includes entry.fetch("axioms"), "sorryAx"
      end
    end
  end

  private

  def assert_mutation_fails(name, replacements, fixture_name)
    Dir.mktmpdir("hoare-mutation-") do |directory|
      lib = File.join(directory, "lib")
      FileUtils.mkdir_p(lib)
      FileUtils.cp(File.join(ROOT, "lib/rails_formal/semantic_diff.rb"), File.join(lib, "semantic_diff.rb"))
      FileUtils.cp(File.join(ROOT, "lib/rails_formal/policy_expression.rb"), File.join(lib, "policy_expression.rb"))
      mutated = File.join(lib, "semantic_diff.rb")
      source = File.read(mutated)
      replacements.each do |old_text, new_text|
        count = source.scan(old_text).length
        assert_equal 1, count, "mutation #{name} target must occur exactly once: #{old_text.inspect}"
        source = source.sub(old_text, new_text)
      end
      File.write(mutated, source)
      script = File.join(directory, "check.rb")
      File.write(script, <<~'RUBY')
        require "json"
        require ARGV.fetch(2)
        model = JSON.parse(File.read(ARGV.fetch(0)))
        report = RailsFormal::HoareObligations.generate(model)
        case ARGV.fetch(1)
        when "counterexample_a"
          abort "reachable set grew to #{report.fetch("reachable_states").inspect}" unless report.fetch("reachable_states") == [{ "x" => 0 }]
        when "counterexample_b"
          abort "out-of-domain update was silently dropped" unless report.fetch("problems").any? { |problem| problem.include?("outside the declared domain") }
        when "unevaluable_guard"
          abort "guard error was coerced to false" unless report.fetch("problems").any? { |problem| problem.include?("evaluation failed") }
        end
      RUBY
      status = run_fixture(script, fixture_name, File.join(ROOT, "lib/rails_formal/semantic_diff.rb"))
      assert_equal 0, status.exitstatus, "pristine code should satisfy the regression"
      status = run_fixture(script, fixture_name, mutated)
      refute_equal 0, status.exitstatus, "mutation #{name} must fail the regression"
    end
  end

  def run_fixture(script, fixture_name, library)
    _out, _err, status = Open3.capture3(
      RbConfig.ruby, "-w", script,
      File.join(ROOT, "test/fixtures/spec_views/hoare/#{fixture_name}.json"),
      fixture_name,
      library,
      chdir: ROOT
    )
    status
  end
end
