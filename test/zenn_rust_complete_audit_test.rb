# frozen_string_literal: true

require "digest"
require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "rubygems/package"
require "tmpdir"
require_relative "support/local_gem_dependencies"
require_relative "../lib/rails_formal/zenn_rust_complete_audit"

class ZennRustCompleteAuditTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/zenn_rust_complete_audit.rb", __dir__)
  BIN_CLI = File.expand_path("../bin/rubylemma", __dir__)

  def test_full_zenn_rust_complete_audit_verifies_zero_partial_57_files_36_theorems_and_7_probes
    Dir.mktmpdir("w242_audit_") do |dir|
      report = RailsFormal::ZennRustCompleteAudit.run_audit(dir, root: REPO_ROOT, run_runtime: true)

      assert_equal "verified_bounded", report["status"], report.inspect
      assert_equal true, report["account_id_redacted"]
      assert_equal true, report["user_paths_redacted"]
      assert_equal false, report["normative_approved"]
      assert_equal "not_run", report["human_understanding_evaluation"]
      assert_equal "unknown", report["whole_program_unconditional_decision"]

      lean = report.fetch("lean_axiom_audit")
      assert_equal "proved", lean["status"], lean.inspect
      assert_equal 6, lean["module_count"]
      assert_operator lean["leanruby_files_scanned"], :>=, 57
      assert_equal 36, lean["expected_theorems"]
      assert_equal 36, lean["verified_theorems"]
      assert_equal [], lean["forbidden_tokens"]
      assert_equal [], lean["missing_theorems"]
      assert_equal [], lean["nonstandard_axioms"]

      probes = report.fetch("runtime_probes")
      assert_equal 7, probes.size
      %w[
        W236_ogis_llm_subsumption
        W237_rspec_factory_stub_assumptions
        W238_spec_to_pbt_and_stale_sync
        W239_external_oss_ogis_benchmark
        W240_rust_deep_verification
        W241_five_lang_differential
        W242_rubylemma_cli_and_gemspec
      ].each do |key|
        assert_equal "verified", probes.dig(key, "status"), "probe #{key} failed: #{probes[key].inspect}"
      end

      assert_equal 3, probes.dig("W239_external_oss_ogis_benchmark", "external_oss_repos_evaluated")
      assert_equal 54, probes.dig("W239_external_oss_ogis_benchmark", "total_questions")
      assert_equal 0, probes.dig("W239_external_oss_ogis_benchmark", "wrong_asserted")
      assert_equal 0, probes.dig("W241_five_lang_differential", "total_partial_count")
      assert_equal 28, probes.dig("W241_five_lang_differential", "cases_agreed")
      assert_equal "rubylemma", probes.dig("W242_rubylemma_cli_and_gemspec", "gem_name")

      json_path = File.join(dir, "zenn_rust_complete_audit.json")
      assert File.file?(json_path)
      raw = File.binread(json_path)
      assert_equal [], RailsFormal::ZennRustCompleteAudit.scan_pii_leaks(raw)
    end
  end

  def test_tampered_partial_in_rust_target_and_sorry_in_ogis_are_rejected
    Dir.mktmpdir("w242_tamper_") do |dir|
      tampered_rs = File.join(dir, "RustTarget.lean")
      rs_src = File.read(File.join(REPO_ROOT, "LeanRuby/Emit/RustTarget.lean"), encoding: "UTF-8")
      File.write(tampered_rs, "#{rs_src}\npartial def badRs (n : Nat) : Nat := badRs n\n", encoding: "UTF-8")

      report1 = RailsFormal::ZennRustCompleteAudit.run_audit(
        File.join(dir, "out1"),
        root: REPO_ROOT,
        file_overrides: { "LeanRuby/Emit/RustTarget.lean" => tampered_rs },
        run_runtime: false
      )
      assert_equal "rejected", report1["status"], report1.inspect
      assert_includes report1.dig("lean_axiom_audit", "forbidden_tokens"), "LeanRuby/Emit/RustTarget.lean:partial"

      tampered_ogis = File.join(dir, "OgisLlmSubsumption.lean")
      ogis_src = File.read(File.join(REPO_ROOT, "Rails/OgisLlmSubsumption.lean"), encoding: "UTF-8")
      File.write(tampered_ogis, "#{ogis_src}\ntheorem injected_bad : False := by sorry\n", encoding: "UTF-8")

      report2 = RailsFormal::ZennRustCompleteAudit.run_audit(
        File.join(dir, "out2"),
        root: REPO_ROOT,
        file_overrides: { "Rails/OgisLlmSubsumption.lean" => tampered_ogis },
        run_runtime: false
      )
      assert_equal "rejected", report2["status"], report2.inspect
      assert_includes report2.dig("lean_axiom_audit", "forbidden_tokens"), "Rails/OgisLlmSubsumption.lean:sorry"
    end
  end

  def test_bin_rubylemma_cli_and_audit_tool_exit_codes
    _out_bad, _err_bad, st_bad = Open3.capture3(RbConfig.ruby, TOOL)
    assert_equal 2, st_bad.exitstatus

    out_ver, err_ver, st_ver = Open3.capture3(RbConfig.ruby, BIN_CLI, "--version")
    assert_equal 0, st_ver.exitstatus, "stdout=#{out_ver}\nstderr=#{err_ver}"
    assert_match(/\Arubylemma 0\.2\.0\z/, out_ver.strip)

    out_help, err_help, st_help = Open3.capture3(RbConfig.ruby, BIN_CLI, "--help")
    assert_equal 0, st_help.exitstatus, "stdout=#{out_help}\nstderr=#{err_help}"
    assert_includes out_help, "rubylemma discover"

    Dir.mktmpdir("w242_cli_") do |dir|
      disc_out, disc_err, disc_st = Open3.capture3(RbConfig.ruby, BIN_CLI, "discover", File.join(dir, "disc"))
      assert_equal 0, disc_st.exitstatus, "stdout=#{disc_out}\nstderr=#{disc_err}"
      discovered = JSON.parse(disc_out)
      assert_equal "checked", discovered["status"]
      assert_equal "proved", discovered.dig("certificate", "status")
      assert_equal false, discovered["human_signed"]
      assert_equal false, discovered["normative_approved"]
      assert_equal true, discovered.dig("human_disambiguation", "signed")
      assert_equal true, discovered["demo_only"]
      assert_equal "scripted_demo_fixture", discovered["choice_source"]
      assert_equal true, discovered.dig("demo_fixture", "human_signed")
      assert_equal true, discovered.dig("demo_fixture", "normative_approved")
      assert_equal ["concreteZennDiscountFullOgisAndWriteback"],
                   discovered.dig("certificate", "theorem_names")
      assert_equal discovered,
                   JSON.parse(File.binread(File.join(dir, "disc", "ogis_llm_subsumption.json")))

      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, File.join(dir, "audit"))
      assert_equal 0, status.exitstatus, "stdout=#{out}\nstderr=#{err}"
      summary = JSON.parse(out)
      assert_equal "verified_bounded", summary["status"]
      assert_operator summary["leanruby_files_scanned"], :>=, 57
      assert_equal 6, summary["lean_modules"]
      assert_equal 36, summary["lean_theorems"]
      assert_equal 7, summary["areas_verified"]
      assert_equal 7, summary["areas_total"]
    end
  end

  def test_bin_rubylemma_disambiguate_and_negative_cli_arguments
    out_help, err_help, st_help = Open3.capture3(RbConfig.ruby, BIN_CLI, "--help")
    assert_equal 0, st_help.exitstatus, "stdout=#{out_help}\nstderr=#{err_help}"
    assert_includes out_help, "rubylemma disambiguate"

    _out_missing, err_missing, st_missing = Open3.capture3(RbConfig.ruby, BIN_CLI, "disambiguate")
    assert_equal 2, st_missing.exitstatus
    assert_includes err_missing, "usage: rubylemma disambiguate <output_dir>"

    _out_unknown, err_unknown, st_unknown = Open3.capture3(RbConfig.ruby, BIN_CLI, "unknown-command")
    assert_equal 2, st_unknown.exitstatus
    assert_includes err_unknown, "unknown command: unknown-command"

    Dir.mktmpdir("w242_disambiguate_") do |dir|
      out_dir = File.join(dir, "disambiguate")
      out, err, status = Open3.capture3(RbConfig.ruby, BIN_CLI, "disambiguate", out_dir)
      assert_equal 0, status.exitstatus, "stdout=#{out}\nstderr=#{err}"
      result = JSON.parse(out)
      assert_equal "checked", result["status"]
      assert_equal true, result["human_signed"]
      assert_equal true, result["normative_approved"]
      assert_equal true, result["demo_only"]
      assert_equal "scripted_demo_fixture", result["choice_source"]
      assert_equal true, result.dig("demo_fixture", "human_signed")
      assert_equal true, result.dig("demo_fixture", "normative_approved")
      assert_equal "proved", result.dig("certificate", "status")
      assert_equal true, result.dig("human_disambiguation", "signed")
      assert_equal "discount_a_mul_remaining_div_100", result.dig("human_disambiguation", "winning_candidate", "id")
      assert File.file?(File.join(out_dir, "ogis_llm_subsumption.json"))
    end
  end

  def test_gemspec_builds_installable_cli_with_lean_runtime_sources
    spec = Gem::Specification.load(File.join(REPO_ROOT, "rubylemma.gemspec"))
    refute_nil spec
    assert_equal "rubylemma", spec.name
    assert_equal "0.2.0", spec.version.to_s
    assert_includes spec.executables, "rubylemma"
    RailsFormal::ZennRustCompleteAudit::REQUIRED_GEM_FILES.each do |rel|
      assert_includes spec.files, rel, "gemspec missing #{rel}"
    end
    assert_includes spec.files, "lib/rails_formal/zenn_rust_complete_audit.rb"

    Dir.mktmpdir("w242_gem_") do |dir|
      gem_path = File.join(dir, "rubylemma-test.gem")
      built = Gem::Package.build(spec, true, false, gem_path)
      assert_equal File.expand_path(gem_path), File.expand_path(built)
      assert File.file?(built)
      assert_includes Gem::Package.new(built).spec.files, "lib/rails_formal/guard_replay.lean"

      packaged = Gem::Package.new(built).spec.files
      %w[Rails/OgisLlmSubsumption.lean Rails/RspecFactoryStubAssumptions.lean].each do |source|
        assert_includes packaged, source
      end
      refute packaged.any? { |path| path.end_with?(".olean") }
      assert_includes packaged, ".agents/skills/rubylemma-spec-advisor/SKILL.md"
      assert_includes packaged, ".agents/skills/rubylemma-spec-advisor/agents/openai.yaml"
      assert_includes packaged, "test/fixtures/rf36/policy_probe.rb"
      assert_includes packaged, "test/fixtures/rf36/RailsD03.lean"
      assert_includes packaged, "test/fixtures/rf36/database_expectation.json"
      assert_includes packaged, "tools/rf36_quint_evaluator.cjs"
      assert_includes packaged, "lib/rails_formal/spec_review.rb"
      %w[read-only-inventory workflow-manifest evidence].each do |schema|
        assert_includes packaged, "rails_formal/schemas/#{schema}.schema.json"
      end

      gem_home = File.join(dir, "gemhome")
      bin_dir = File.join(dir, "bin")
      env = { "GEM_HOME" => gem_home, "GEM_PATH" => gem_home }
      local_repo = File.join(dir, "local_repo")
      staged = LocalGemDependencies.stage!(package: built, local_repo: local_repo, env: env)
      assert_equal 0, staged.fetch(:status).exitstatus, "stdout=#{staged.fetch(:stdout)}\nstderr=#{staged.fetch(:stderr)}"
      install_out, install_err, install_status = LocalGemDependencies.install!(package: built, gem_home: gem_home,
                                                                              bindir: bin_dir, local_repo: local_repo, env: env)
      assert_equal 0, install_status.exitstatus, "stdout=#{install_out}\nstderr=#{install_err}"
      wrapper = File.join(bin_dir, "rubylemma")
      ver_out, ver_err, ver_status = Open3.capture3(env, RbConfig.ruby, wrapper, "--version")
      assert_equal 0, ver_status.exitstatus, "stdout=#{ver_out}\nstderr=#{ver_err}"
      assert_equal "rubylemma 0.2.0", ver_out.strip

      help_out, help_err, help_status = Open3.capture3(env, RbConfig.ruby, wrapper, "--help")
      assert_equal 0, help_status.exitstatus, "stdout=#{help_out}\nstderr=#{help_err}"
      assert_includes help_out, "rubylemma disambiguate"
      assert_includes help_out, "rubylemma diagnose"

      clean = env.merge("RUBYLIB" => nil, "RUBYOPT" => nil, "BUNDLE_GEMFILE" => nil)
      demo_env = clean.merge("GEM_PATH" => ([gem_home] + Gem.path).uniq.join(File::PATH_SEPARATOR))
      spec_out, spec_err, spec_status = Open3.capture3(
        demo_env, RbConfig.ruby, "-e",
        "puts Gem::Specification.find_by_name('rubylemma', '0.2.0').full_gem_path", chdir: dir
      )
      assert_equal 0, spec_status.exitstatus, "stdout=#{spec_out}\nstderr=#{spec_err}"
      assert_equal File.realpath(File.join(gem_home, "gems", "rubylemma-0.2.0")),
                   File.realpath(spec_out.strip)
      cli = ->(*args) { Open3.capture3(demo_env, RbConfig.ruby, wrapper, *args, chdir: dir) }
      _, missing_discover_err, missing_discover = cli.call("discover")
      assert_equal 2, missing_discover.exitstatus
      assert_includes missing_discover_err, "usage: rubylemma discover <output_dir>"
      _, missing_factory_err, missing_factory = cli.call("factory")
      assert_equal 2, missing_factory.exitstatus
      assert_includes missing_factory_err, "usage: rubylemma factory <output_dir>"

      discover_out, discover_err, discover_status = cli.call("discover", "discover")
      assert_equal 0, discover_status.exitstatus, "stdout=#{discover_out}\nstderr=#{discover_err}"
      discover = JSON.parse(discover_out)
      assert_equal "checked", discover["status"]
      assert_equal "proved", discover.dig("certificate", "status")
      assert_equal false, discover["human_signed"]
      assert_equal false, discover["normative_approved"]
      assert_equal true, discover["demo_only"]
      assert_equal "scripted_demo_fixture", discover["choice_source"]
      assert_equal true, discover.dig("demo_fixture", "human_signed")
      assert_equal true, discover.dig("demo_fixture", "normative_approved")
      assert_equal ["concreteZennDiscountFullOgisAndWriteback"],
                   discover.dig("certificate", "theorem_names")
      assert_equal discover,
                   JSON.parse(File.binread(File.join(dir, "discover", "ogis_llm_subsumption.json")))

      factory_out, factory_err, factory_status = cli.call("factory", "factory")
      assert_equal 0, factory_status.exitstatus, "stdout=#{factory_out}\nstderr=#{factory_err}"
      factory = JSON.parse(factory_out)
      assert_equal "checked", factory["status"]
      assert_equal "proved", factory.dig("certificate", "status")
      assert_equal false, factory["normative_approved"]
      assert_equal ["concreteFactoryTraitsAndLetBangExtraction"],
                   factory.dig("certificate", "theorem_names")
      assert_equal factory,
                   JSON.parse(File.binread(File.join(dir, "factory", "rspec_factory_stub_assumptions_result.json")))

      registry = { "properties" => [{ "id" => "auth", "description" => "auth",
                                      "risks" => { "authorization" => "high" },
                                      "methods" => { "normal_test" => "passed" } }] }
      File.write(File.join(dir, "registry.json"), JSON.generate(registry))
      plan, err, status = cli.call("plan", "registry.json")
      assert_equal 1, status.exitstatus, err
      assert_equal "unverified", JSON.parse(plan).dig("properties", 0, "methods", "normal_test")

      fixture = File.join(REPO_ROOT, "test/fixtures/pbt")
      contract = File.join(fixture, "leave_balance_contract.json")
      target_file = File.join(dir, "leave_balance.rb")
      FileUtils.cp(File.join(fixture, "leave_balance.rb"), target_file)
      _, err, status = cli.call("generate-pbt", contract, "check.rb")
      assert status.success?, err
      run_check = -> { Open3.capture3(clean, RbConfig.ruby, "check.rb", chdir: dir) }
      out, err, status = run_check.call
      assert status.success?, err
      assert_equal "passed", JSON.parse(out).fetch("status")
      original = File.read(target_file)
      _, _, status = cli.call("generate-pbt", contract, "leave_balance.rb")
      assert_equal 2, status.exitstatus
      assert_equal original, File.read(target_file)

      File.write(target_file, original.sub("requested > total - used", "requested > total"))
      out, err, status = run_check.call
      refute status.success?, err
      failure = JSON.parse(out).fetch("failures").first
      assert_equal true, failure.fetch("reproduced")
      File.write(File.join(dir, "failure.json"), out)
      _, err, status = cli.call("generate-regression", contract, "failure.json", "balance_spec.rb")
      assert status.success?, err
      assert_includes File.read(File.join(dir, "balance_spec.rb")), "RSpec.describe"
      replay = lambda do |*args|
        Open3.capture3(clean.merge("PBT_REGRESSION_VERIFY_FIX" => nil), RbConfig.ruby,
                       "balance_spec.rb", *args, chdir: dir)
      end
      _, err, status = replay.call
      assert_equal 1, status.exitstatus, err
      File.write(target_file, original)
      _, err, status = replay.call
      assert_equal 2, status.exitstatus, err
      assert_includes err, "target hash drift"
      _, err, status = replay.call("--verify-fix")
      assert status.success?, err

      bad = JSON.parse(out)
      bad["failures"].first["replay"]["seed"] = -1
      File.write(File.join(dir, "bad.json"), JSON.generate(bad))
      _, _, status = cli.call("generate-regression", contract, "bad.json", "bad_spec.rb")
      assert_equal 2, status.exitstatus
      refute File.exist?(File.join(dir, "bad_spec.rb"))

      recovery = File.join(dir, "app report.json")
      render = lambda do |source|
        File.binwrite(recovery, JSON.generate(source))
        Open3.capture3(env.merge("RUBYLIB" => nil, "RUBYOPT" => nil, "BUNDLE_GEMFILE" => nil),
                       RbConfig.ruby, wrapper, "review-bundle", recovery, chdir: dir)
      end
      item = { "target_id" => "Leave#valid?", "status" => "unknown", "reason" => "ambiguity_or_unknown",
               "normative_approved" => false, "witness_input" => { "days" => 0 } }
      source = { "kind" => "ruby_lemma_app_rule_recovery", "normative_approved" => false,
                 "review_queue" => [item] }
      output, error, result = render.call(source)
      assert_equal 0, result.exitstatus, error
      bundle = JSON.parse(output)
      assert_equal false, bundle.fetch("normative_approved")
      assert_equal true, bundle.fetch("requires_human_signature")
      assert_equal Digest::SHA256.hexdigest(JSON.generate(source)), bundle.fetch("report_sha256")
      assert_equal [item.merge("approval_cli_action" => "requires_explicit_human_ed25519_approval")], bundle.fetch("review_items")
      [{ "kind" => "inventory" }, { "normative_approved" => true },
       { "review_queue" => [item, {}] }, { "review_queue" => [item.merge("normative_approved" => true)] },
       { "review_queue" => [] }].each do |change|
        output, _, result = render.call(source.merge(change))
        refute result.success?
        assert_empty output
      end

      # Exercise the installed wrapper outside the source checkout. The target
      # must never be loaded, even when it contains executable top-level code.
      target = File.join(dir, "sample app")
      FileUtils.mkdir_p(File.join(target, "app/models"))
      model = File.join(target, "app/models/leave_request.rb")
      File.write(model, "raise 'target code ran'\nclass LeaveRequest; end\n")
      FileUtils.mkdir_p(File.join(target, "db"))
      File.binwrite(File.join(target, "db/test.sqlite3"), "opaque database bytes")
      assert system("git", "init", "-q", target)
      invoke = lambda do |*args|
        Open3.capture3(env.merge("RUBYLIB" => nil, "RUBYOPT" => nil, "BUNDLE_GEMFILE" => nil),
                       RbConfig.ruby, wrapper, "diagnose", *args, chdir: dir)
      end
      out, err, status = invoke.call(target)
      assert status.success?, err
      report = JSON.parse(out)
      assert_equal "gem", report.fetch("tool_origin")
      assert_equal spec.version.to_s, report.fetch("package_version")
      %w[unchanged git_state_unchanged database_unchanged files_sha256_unchanged].each do |field|
        assert_equal true, report.dig("target", field)
      end
      assert_equal true, report.dig("network", "guard_installed")
      assert_equal 0, report.dig("network", "connections_attempted")
      assert_equal false, report.dig("diagnosis", "safety", "target_ruby_executed")
      assert_equal "opaque database bytes", File.binread(File.join(target, "db/test.sqlite3"))
      reference, err, status = Open3.capture3(RbConfig.ruby, File.join(REPO_ROOT, "tools/gap_212_distribution.rb"),
                                             "diagnose-dev", "--target", target, chdir: dir)
      assert status.success?, err
      assert_equal JSON.parse(reference).dig("diagnosis", "verdict"), report.dig("diagnosis", "verdict")
      text, err, status = invoke.call(target, "--text")
      assert status.success?, err
      assert_includes text, "unchanged=true"
      File.write(model, "class Unfinished\n")
      out, _, status = invoke.call(target)
      assert_equal 1, status.exitstatus
      assert_equal "incomplete", JSON.parse(out).fetch("status")
      assert_equal 1, JSON.parse(out).dig("diagnosis", "denominators", "files", "unparsed")
      empty = File.join(dir, "empty")
      Dir.mkdir(empty)
      out, _, status = invoke.call(empty)
      assert_equal 1, status.exitstatus
      assert_equal "incomplete", JSON.parse(out).fetch("status")
      assert_equal 2, invoke.call(File.join(dir, "absent")).last.exitstatus
      assert_equal 2, invoke.call(target, "--unknown").last.exitstatus

    end
  end
end
