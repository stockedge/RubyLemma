# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../tools/rails_formal"

# G2 old-commit counterexample regressions for #21/#30/#31/#34/#35/#49/#54/
# #60/#62/#63. Each test materializes the audit-base commit (2a7f3fa8) or the
# original review target (a539f5e) in a detached worktree, runs the concrete
# neutral counterexample from the live issue, and then runs the current
# regression that rejects it. A timeout in an old run is recorded as the
# detected non-termination, never as a pass. The current regression is also
# run for the mutation that the issue names, so changing the expectation or
# the ledger alone cannot make this test green.
class GGateOldCommitReproTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  AUDIT_BASE = "2a7f3fa8fa0e6a1c908f02f61f79067e4391de41"
  REVIEW_BASE = "a539f5e651d388d90a5d11a6c7be5c540e52f19a"
  TIMEOUT_SECONDS = 8

  # Minitest itself runs from an at_exit hook. Another hook registered after
  # autorun can fire before any test has created its temporary worktrees.
  def teardown
    failed = (@old_roots || {}).values.reverse.reject do |path|
      system("git", "-C", ROOT, "worktree", "remove", "--force", path,
             out: File::NULL, err: File::NULL)
    end
    raise "temporary worktree cleanup failed: #{failed.join(', ')}" unless failed.empty?
  ensure
    super
  end

  def old_root(commit)
    @old_roots ||= {}
    @old_roots[commit] ||= begin
      directory = Dir.mktmpdir("g-gate-old-#{commit[0, 7]}-")
      output, error, status = Open3.capture3(
        "git", "worktree", "add", "--detach", directory, commit, chdir: ROOT
      )
      raise "cannot create old worktree at #{commit}: #{output}#{error}" unless status.success?

      directory
    end
  end

  def script(name, content, root:)
    raise "probe must run inside a temporary checkout" unless @old_roots.value?(root)

    path = File.join(root, name)
    File.write(path, content)
    path
  end

  def run_command(command, chdir:, timeout: nil)
    if timeout
      Open3.popen3(*command, chdir: chdir) do |stdin, stdout, stderr, wait|
        stdin.close
        out = +""
        err = +""
        readers = [Thread.new { out << stdout.read }, Thread.new { err << stderr.read }]
        unless wait.join(timeout)
          Process.kill("KILL", wait.pid)
          readers.each { |reader| reader.join(1) }
          return [out, err, nil, true]
        end
        readers.each(&:join)
        return [out, err, wait.value, false]
      end
    end
    out, err, status = Open3.capture3(*command, chdir: chdir)
    [out, err, status, false]
  end

  def assert_passed(label, output, status, timed_out = false)
    refute timed_out, "#{label} timed out"
    assert status&.success?, "#{label} failed:\n#{output}"
    assert_match(/\b[1-9]\d* runs, [1-9]\d* assertions, 0 failures, 0 errors, 0 skips\b/, output, label)
  end

  def run_current(path, chdir: ROOT, name: nil, timeout: 300)
    command = [RbConfig.ruby, "-w", path]
    command += ["-n", name] if name
    run_command(command, chdir: chdir, timeout: timeout)
  end

  # #21.G2 / #60.G2: the old test promoted a synthetic fixture with a
  # self-declared executed tool_run to S4. The current negative refuses it.
  def test_issue_21_and_60_synthetic_native_tool_run_cannot_reach_s4
    old = old_root(AUDIT_BASE)
    out, err, status, timed_out = run_command(
      [RbConfig.ruby, "-w", "test/dependency_registry_test.rb",
       "-n", "test_executed_native_evidence_with_a_valid_tool_run_can_reach_s4"],
      chdir: old
    )
    assert_passed("#{AUDIT_BASE} synthetic S4 expectation", out + err, status, timed_out)
    assert_match(/1 runs, 2 assertions, 0 failures, 0 errors, 0 skips/, out)
    assert_match(/S4/, File.read(File.join(old, "test/dependency_registry_test.rb")))

    current, current_err, current_status, current_timeout = run_current(
      "test/dependency_registry_test.rb",
      name: "test_self_declared_executed_flags_without_signed_attestation_cannot_reach_s4"
    )
    assert_passed("current self-declared native evidence rejection", current + current_err,
                  current_status, current_timeout)
    assert_match(/1 runs, \d+ assertions, 0 failures, 0 errors, 0 skips/, current)

    full, full_err, full_status, full_timeout = run_current("test/dependency_registry_test.rb")
    assert_passed("current dependency registry regression", full + full_err, full_status, full_timeout)
  end

  # #60.G2 original review defect: a native_check with issues still yielded S4
  # because only status == proved was inspected.
  def test_issue_60_old_assurance_cap_ignored_native_issues
    old = old_root(REVIEW_BASE)
    probe = script("probe60.rb", <<~RUBY, root: old)
      require "json"
      require_relative "lib/rails_formal/dependency_registry"
      native_check = { "status" => "proved", "issues" => ["certificate missing", "version unpinned"] }
      puts JSON.generate(
        cap: RailsFormal::DependencyRegistry.assurance_cap("pure_return_only", "proved", native_check),
        status: native_check["status"],
        issues: native_check["issues"]
      )
    RUBY
    out, err, status, timed_out = run_command([RbConfig.ruby, probe], chdir: old, timeout: 30)
    refute timed_out
    assert status&.success?, err
    result = JSON.parse(out)
    assert_equal "S4", result.fetch("cap")
    assert_equal "proved", result.fetch("status")
    refute_empty result.fetch("issues")
  end

  # #30.G2: old reachable_states ignored source/pre and the declared domain.
  def test_issue_30_old_reachable_states_ignored_source_pre_and_domain
    old = old_root(AUDIT_BASE)
    probe = script("probe30.rb", <<~RUBY, root: old)
      require "json"
      require_relative "lib/rails_formal/semantic_diff"
      root = ARGV.fetch(0)
      model = JSON.parse(File.read(File.join(root, "test/fixtures/spec_views/hoare/counterexample_a.json")))
      all_states = RailsFormal::SemanticDiff.cartesian(model["variables"].keys.sort, model["domains"])
      reachable = RailsFormal::HoareObligations.reachable_states(
        model["initial"], model["operations"], all_states, model["constants"]
      )
      report = RailsFormal::HoareObligations.generate(model)
      c_model = JSON.parse(File.read(File.join(root, "test/fixtures/spec_views/hoare/counterexample_c.json")))
      c_report = RailsFormal::HoareObligations.generate(c_model)
      c_post = c_report.fetch("obligations").find { |row| row["id"] == "unreachable_c_ok/post" }
      puts JSON.generate(
        reachable: reachable,
        obligations: report.fetch("obligations").map { |row| [row["id"], row["status"], row["enabled_states"]] },
        c_obligations: c_report.fetch("obligations").map { |row| [row["id"], row["status"], row["enabled_states"]] },
        c_post: { status: c_post.fetch("status"), enabled_states: c_post.fetch("enabled_states") }
      )
    RUBY
    out, err, status, timed_out = run_command([RbConfig.ruby, probe, ROOT], chdir: old, timeout: 30)
    refute timed_out
    assert status&.success?, err
    result = JSON.parse(out)
    assert_includes result.fetch("reachable"), { "x" => 1 },
                    "old reachable_states must expose the false x=1 state"
    obligations = result.fetch("obligations").to_h { |id, value, enabled| [id, [value, enabled]] }
    assert_equal "passed", obligations.fetch("unreachable_b/reachability").first
    assert_equal "passed", obligations.fetch("unreachable_b/enabledness").first
    assert_equal "passed", obligations.fetch("unreachable_b_ok/post").first

    assert_equal "passed", result.dig("c_post", "status")
    assert_equal 1, result.dig("c_post", "enabled_states").to_i
    c_obligations = result.fetch("c_obligations").to_h { |id, value, enabled| [id, [value, enabled]] }
    assert_equal "inconclusive", c_obligations.fetch("unreachable_c/reachability").first

    b_probe = script("probe30b.rb", <<~RUBY, root: old)
      require "json"
      require_relative "lib/rails_formal/semantic_diff"
      model = JSON.parse(File.read(File.join(ARGV.fetch(0), "test/fixtures/spec_views/hoare/counterexample_b.json")))
      RailsFormal::HoareObligations.generate(model)
      puts "finished"
    RUBY
    _b_out, _b_err, _b_status, b_timed_out = run_command(
      [RbConfig.ruby, b_probe, ROOT], chdir: old, timeout: TIMEOUT_SECONDS
    )
    assert b_timed_out, "old counterexample B must be detected as non-terminating"

    current, current_err, current_status, current_timeout = run_current("test/hoare_obligations_r1_r5_test.rb")
    assert_passed("current Hoare obligations regression", current + current_err,
                  current_status, current_timeout)
    assert_equal 19, RailsFormalCLI.minitest_counts(current)&.fetch("runs"), current
  end

  # #31.G2: the old structural mapping returned preserved without any initial,
  # transition, or property correspondence, even with a valid reduced proof.
  def test_issue_31_old_structural_mapping_was_preserved
    old = old_root(AUDIT_BASE)
    probe = script("probe31.rb", <<~RUBY, root: old)
      require "json"
      require_relative "lib/rails_formal/domain_synthesis"
      full = {
        "path" => "full.qnt", "sha256" => "a" * 64,
        "state_variables" => ["x"], "actions" => ["tick"], "properties" => ["p"]
      }
      reduced = {
        "path" => "reduced.qnt", "sha256" => "b" * 64,
        "state_variables" => ["x"], "actions" => ["tick"], "properties" => ["p"]
      }
      property = { "id" => "p", "expression" => "x == 0" }
      report = RailsFormal::DomainSynthesis::UpdrSynthesis::ReducedModelPreservation.audit(
        full_model: full, reduced_model: reduced,
        mapping: { "state_variables" => [["x", "x"]], "actions" => [["tick", "tick"]],
                   "properties" => ["p"], "erased" => [], "erased_justification" => [],
                   "erased_actions" => [] },
        property: property
      )
      puts JSON.generate(status: report.fetch("status"), issues: report.fetch("issues"),
                         note: report.fetch("note"))
    RUBY
    out, err, status, timed_out = run_command([RbConfig.ruby, probe], chdir: old, timeout: 30)
    refute timed_out
    assert status&.success?, err
    result = JSON.parse(out)
    assert_equal "preserved", result.fetch("status")
    assert_match(/not a semantic refinement theorem/, result.fetch("note"))

    current, current_err, current_status, current_timeout = run_current("test/updr_preservation_test.rb")
    assert_passed("current preservation regression", current + current_err,
                  current_status, current_timeout)
    assert_equal 18, RailsFormalCLI.minitest_counts(current)&.fetch("runs"), current
  end

  # #34.G2 / #63.G2: the audit-base shrinker cycled 0 -> -1 -> 0 because it had
  # no well-founded decrease condition and no visited set.
  def test_issue_34_and_63_old_shrinker_cycled_between_zero_and_minus_one
    old = old_root(AUDIT_BASE)
    directory = Dir.mktmpdir("g-gate-old-pbt-")
    contract = {
      "property" => "zero_minus_one_cycle",
      "target" => { "require" => "./target", "module" => "PbtTarget", "method" => "check" },
      "seed" => 1, "trials" => 1, "min_tested" => 1,
      "arguments" => [{ "name" => "n", "type" => "integer", "min" => -1, "max" => 1,
                        "boundaries" => [0] }],
      "preconditions" => ["true"], "postconditions" => ["result == :good"]
    }
    generator = script("generate34.rb", <<~RUBY, root: old)
      require "json"
      require "tmpdir"
      require_relative "lib/rails_formal/verification_portfolio"
      contract = JSON.parse(File.read(ARGV.fetch(0)))
      out = ARGV.fetch(1)
      File.write(File.join(out, "target.rb"), "module PbtTarget\\n  module_function\\n  def check(**)\\n    :bad\\n  end\\nend\\n")
      File.write(File.join(out, "generated_test.rb"),
                 RailsFormal::VerificationPortfolio.generate_property_test(contract))
    RUBY
    contract_path = File.join(directory, "contract.json")
    File.write(contract_path, JSON.generate(contract))
    out, err, status, timed_out = run_command(
      [RbConfig.ruby, generator, contract_path, directory], chdir: old, timeout: 30
    )
    refute timed_out
    assert status&.success?, out + err
    assert File.file?(File.join(directory, "generated_test.rb"))

    _run_out, _run_err, _run_status, cycle_timeout = run_command(
      [RbConfig.ruby, "generated_test.rb"], chdir: directory, timeout: TIMEOUT_SECONDS
    )
    assert cycle_timeout, "old 0 <-> -1 shrinker must be detected as non-terminating"

    current, current_err, current_status, current_timeout = run_current(
      "test/pbt_strengthened_test.rb",
      name: "test_zero_and_minus_one_initial_inputs_terminate_and_converge_without_a_cycle"
    )
    assert_passed("current zero/minus-one termination regression", current + current_err,
                  current_status, current_timeout)

    mutation, mutation_err, mutation_status, mutation_timeout = run_current(
      "test/pbt_strengthened_test.rb",
      name: "test_removing_the_strict_measure_gate_changes_the_minimized_witness"
    )
    assert_passed("current measure-gate mutation regression", mutation + mutation_err,
                  mutation_status, mutation_timeout)
  ensure
    FileUtils.rm_rf(directory) if directory
  end

  # #35.G2: the old shrinker returned reduced and accepted a regression artifact
  # when only the final replay agreed (the original failure had disappeared).
  def test_issue_35_old_shrink_reduced_when_final_replay_agreed
    old = old_root(AUDIT_BASE)
    probe = script("probe35.rb", <<~RUBY, root: old)
      require "json"
      require_relative "lib/rails_formal/stateful_harness"

      class FinalAgreeAdapter
        def initialize
          @resets = 0
        end

        def reset
          @resets += 1
          @state = { "used" => 0 }
        end

        def apply(_action)
          { "status" => "ok", "state" => { "used" => @resets >= 2 ? 1 : 0 }, "result" => :ok }
        end
      end

      class AlwaysOneModel
        def reset
          @state = { "used" => 1 }
        end

        def apply(_action)
          { "status" => "ok", "state" => { "used" => 1 }, "result" => :ok }
        end
      end

      report = RailsFormal::StatefulHarness.shrink(
        [{ "type" => "noop" }], adapter: FinalAgreeAdapter.new, model: AlwaysOneModel.new
      )
      artifact = RailsFormal::StatefulHarness.regression_artifact(report)
      puts JSON.generate(status: report["status"], replay_status: report.dig("replay", "status"),
                         regression_kind: artifact["kind"])
    RUBY
    out, err, status, timed_out = run_command([RbConfig.ruby, probe], chdir: old, timeout: 30)
    refute timed_out
    assert status&.success?, err
    result = JSON.parse(out)
    assert_equal "reduced", result.fetch("status")
    assert_equal "agree", result.fetch("replay_status")
    assert_equal "rails_formal_stateful_regression", result.fetch("regression_kind")

    current, current_err, current_status, current_timeout = run_current(
      "test/stateful_harness_test.rb",
      name: "test_final_replay_agree_is_nondeterministic_not_a_reduced_counterexample"
    )
    assert_passed("current final-replay signature regression", current + current_err,
                  current_status, current_timeout)

    mutation, mutation_err, mutation_status, mutation_timeout = run_current(
      "test/stateful_harness_test.rb",
      name: "test_removing_the_final_replay_signature_gate_is_detected_by_the_regression_test"
    )
    assert_passed("current final-signature mutation regression", mutation + mutation_err,
                  mutation_status, mutation_timeout)
  end

  # #49.G2: the checked script reproduces the old fake dual report acceptance
  # and the current rejection without executing either path.
  def test_issue_49_fake_dual_report_was_accepted_at_old_commit
    out, err, status, timed_out = run_command(
      [RbConfig.ruby, "-w", "scripts/issue49_old_commit_counterexample.rb"], chdir: ROOT, timeout: 120
    )
    refute timed_out
    assert status&.success?, out + err
    result = JSON.parse(out)
    assert_equal "2a7f3fa8fa0e6a1c908f02f61f79067e4391de41", result.dig("old", "commit")
    assert_equal "same_spec_verified", result.dig("old", "result", "status")
    assert_equal true, result.dig("old", "result", "accepted")
    assert_equal "rejected_by_regression", result.dig("new", "status")
    assert_equal 0, result.dig("new", "exit_status")
    assert RailsFormalCLI.minitest_complete?(RailsFormalCLI.minitest_counts(result.dig("new", "stdout_tail")), 1)

    current, current_err, current_status, current_timeout = run_current(
      "test/proof_composition_test.rb",
      name: "test_r5_evidence_verification_mutations_and_whole_program_claims_are_rejected"
    )
    assert_passed("current proof-composition mutation regression", current + current_err,
                  current_status, current_timeout)
  end

  # #54.G2: the original review defect returned passed with tested=0; the
  # re-open defect then called zero samples unsatisfiable. Both are reproduced.
  def test_issue_54_all_rejected_passed_and_rare_pre_was_called_unsatisfiable
    original = old_root(REVIEW_BASE)
    directory = Dir.mktmpdir("g-gate-old-pbt54-")
    contract = {
      "property" => "all_rejected",
      "target" => { "require" => "./target", "module" => "PbtTarget", "method" => "check" },
      "seed" => 1, "trials" => 2,
      "arguments" => [{ "name" => "n", "type" => "integer", "min" => 0, "max" => 1 }],
      "preconditions" => ["false"], "postconditions" => ["false"]
    }
    generator = script("generate54.rb", <<~RUBY, root: original)
      require "json"
      require_relative "lib/rails_formal/verification_portfolio"
      contract = JSON.parse(File.read(ARGV.fetch(0)))
      out = ARGV.fetch(1)
      File.write(File.join(out, "target.rb"), "module PbtTarget\\n  module_function\\n  def check(**)\\n    :bad\\n  end\\nend\\n")
      File.write(File.join(out, "generated_test.rb"),
                 RailsFormal::VerificationPortfolio.generate_property_test(contract))
    RUBY
    contract_path = File.join(directory, "contract.json")
    File.write(contract_path, JSON.generate(contract))
    out, err, status, timed_out = run_command(
      [RbConfig.ruby, generator, contract_path, directory], chdir: original, timeout: 30
    )
    refute timed_out
    assert status&.success?, out + err
    run_out, run_err, run_status, run_timeout = run_command(
      [RbConfig.ruby, "generated_test.rb"], chdir: directory, timeout: 60
    )
    refute run_timeout
    assert run_status&.success?, run_err
    report = JSON.parse(run_out.lines.drop_while { |line| !line.start_with?("{") }.join)
    assert_equal "passed", report.fetch("status")
    assert_equal 0, report.fetch("tested")

    audit = old_root(AUDIT_BASE)
    rare_directory = Dir.mktmpdir("g-gate-old-pbt54-rare-")
    rare_contract = {
      "property" => "rare_pre",
      "target" => { "require" => "./target", "module" => "PbtTarget", "method" => "check" },
      "seed" => 7, "trials" => 5, "min_tested" => 1,
      "arguments" => [{ "name" => "x", "type" => "integer", "min" => 0, "max" => 999_999 }],
      "preconditions" => ["x == 543210"], "postconditions" => ["false"]
    }
    rare_path = File.join(rare_directory, "contract.json")
    File.write(rare_path, JSON.generate(rare_contract))
    rare_generator = script("generate54_rare.rb", <<~RUBY, root: audit)
      require "json"
      require_relative "lib/rails_formal/verification_portfolio"
      contract = JSON.parse(File.read(ARGV.fetch(0)))
      out = ARGV.fetch(1)
      File.write(File.join(out, "target.rb"), "module PbtTarget\\n  module_function\\n  def check(**)\\n    :bad\\n  end\\nend\\n")
      File.write(File.join(out, "generated_test.rb"),
                 RailsFormal::VerificationPortfolio.generate_property_test(contract))
    RUBY
    rare_out, rare_err, rare_status, rare_timeout = run_command(
      [RbConfig.ruby, rare_generator, rare_path, rare_directory], chdir: audit, timeout: 30
    )
    refute rare_timeout
    assert rare_status&.success?, rare_out + rare_err
    rare_run_out, _rare_run_err, _rare_run_status, rare_run_timeout = run_command(
      [RbConfig.ruby, "generated_test.rb"], chdir: rare_directory, timeout: 60
    )
    refute rare_run_timeout
    rare_report = JSON.parse(rare_run_out.lines.drop_while { |line| !line.start_with?("{") }.join)
    assert_equal 0, rare_report.fetch("tested")
    assert_equal "unsatisfiable_preconditions", rare_report.fetch("diagnosis")

    current, current_err, current_status, current_timeout = run_current(
      "test/pbt_strengthened_test.rb",
      name: "test_rare_precondition_with_zero_samples_is_not_unsatisfiable"
    )
    assert_passed("current rare-precondition diagnosis regression", current + current_err,
                  current_status, current_timeout)

    mutation, mutation_err, mutation_status, mutation_timeout = run_current(
      "test/pbt_strengthened_test.rb",
      name: "test_zero_tested_only_unsat_mutation_is_killed_by_the_rare_precondition_test"
    )
    assert_passed("current zero-tested-only UNSAT mutation regression", mutation + mutation_err,
                  mutation_status, mutation_timeout)
  ensure
    FileUtils.rm_rf(directory) if directory
    FileUtils.rm_rf(rare_directory) if rare_directory
  end

  # #62.G2: the old evaluator accepted unknown/failed methods and arbitrary
  # self-declared defect strings as valid because it only summed unknown counts.
  def test_issue_62_old_evaluation_matrix_accepted_unknown_and_failed_methods
    old = old_root(REVIEW_BASE)
    probe = script("probe62.rb", <<~RUBY, root: old)
      require "json"
      require_relative "lib/rails_formal/evaluation_matrix"
      document = {
        "seeds" => [1],
        "applications" => [{
          "id" => "neutral-app", "version" => "fixture", "holdout" => true,
          "methods" => {
            "normal" => { "status" => "passed", "defects" => ["invented"],
                          "mutants_killed" => 1, "mutants_total" => 1,
                          "false_positives" => 0, "unknown" => 0 },
            "pbt" => { "status" => "unknown", "defects" => ["arbitrary"],
                       "mutants_killed" => 1, "mutants_total" => 1,
                       "false_positives" => 0, "unknown" => 0 },
            "model" => { "status" => "failed", "defects" => ["failed-method"],
                         "mutants_killed" => 0, "mutants_total" => 1,
                         "false_positives" => 0, "unknown" => 0 },
            "theorem" => {}
          }
        }]
      }
      report = RailsFormal::EvaluationMatrix.evaluate(document)
      puts JSON.generate(
        status: report.fetch("status"),
        application_status: report.dig("applications", 0, "status"),
        incremental: report.dig("applications", 0, "incremental_defects")
      )
    RUBY
    out, err, status, timed_out = run_command([RbConfig.ruby, probe], chdir: old, timeout: 30)
    refute timed_out
    assert status&.success?, err
    result = JSON.parse(out)
    assert_equal "valid", result.fetch("status")
    assert_equal "valid", result.fetch("application_status")
    assert_includes result.fetch("incremental").fetch("pbt"), "arbitrary"
    assert_includes result.fetch("incremental").fetch("model"), "failed-method"

    current, current_err, current_status, current_timeout = run_current("test/evaluation_matrix_r1_r5_test.rb")
    assert_passed("current evaluation matrix regression", current + current_err,
                  current_status, current_timeout)
    assert_equal 10, RailsFormalCLI.minitest_counts(current)&.fetch("runs"), current
  end

  # #63.G2 original review defect: min=10/max=20 shrank to 0 and kept the
  # original result. The re-open cycle is covered with #34 above.
  def test_issue_63_old_shrink_escaped_the_generator_domain
    old = old_root(REVIEW_BASE)
    directory = Dir.mktmpdir("g-gate-old-pbt63-")
    contract = {
      "property" => "min10_max20",
      "target" => { "require" => "./target", "module" => "PbtTarget", "method" => "check" },
      "seed" => 1, "trials" => 1,
      "arguments" => [{ "name" => "n", "type" => "integer", "min" => 10, "max" => 20 }],
      "preconditions" => ["true"], "postconditions" => ["result == :good"]
    }
    generator = script("generate63.rb", <<~RUBY, root: old)
      require "json"
      require_relative "lib/rails_formal/verification_portfolio"
      contract = JSON.parse(File.read(ARGV.fetch(0)))
      out = ARGV.fetch(1)
      File.write(File.join(out, "target.rb"), <<~TARGET)
        module PbtTarget
          module_function
          def check(**args)
            n = args[:n]
            raise "domain escape: " + n.to_s if n < 10 || n > 20
            :bad
          end
        end
      TARGET
      File.write(File.join(out, "generated_test.rb"),
                 RailsFormal::VerificationPortfolio.generate_property_test(contract))
    RUBY
    contract_path = File.join(directory, "contract.json")
    File.write(contract_path, JSON.generate(contract))
    out, err, status, timed_out = run_command(
      [RbConfig.ruby, generator, contract_path, directory], chdir: old, timeout: 30
    )
    refute timed_out
    assert status&.success?, out + err
    run_out, _run_err, _run_status, run_timeout = run_command(
      [RbConfig.ruby, "generated_test.rb"], chdir: directory, timeout: 60
    )
    refute run_timeout
    report = JSON.parse(run_out.lines.drop_while { |line| !line.start_with?("{") }.join)
    failure = report.fetch("failures").first
    assert_equal 0, failure.dig("args", "n"), "old shrink escaped min=10"
    assert_equal "bad", failure.fetch("result"), "old record kept the original result"

    current, current_err, current_status, current_timeout = run_current(
      "test/verification_portfolio_test.rb",
      name: "test_generated_property_test_keeps_shrunk_values_in_domain_and_replays_them"
    )
    assert_passed("current domain-preserving shrink regression", current + current_err,
                  current_status, current_timeout)
  ensure
    FileUtils.rm_rf(directory) if directory
  end
end
