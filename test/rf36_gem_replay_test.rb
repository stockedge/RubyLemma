# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "support/local_gem_dependencies"

class Rf36GemReplayTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  CLI = File.join(ROOT, "bin/rubylemma")
  TARGET = File.join(__dir__, "fixtures/rf36/neutral_policy.rb")
  DATABASE_EXPECTATION_SHA256 = "e6a2b5551aee8b4855587ee6cc96c30d722f31ecbabb76b5e6ff16d321a7fde0".freeze

  def test_installed_wrapper_replays_with_packaged_lean_inputs
    Dir.mktmpdir("rf36-installed") do |dir|
      home = File.join(dir, "gems")
      package = File.join(dir, "rubylemma.gem")
      env = { "RUBYOPT" => nil, "RUBYLIB" => nil, "BUNDLE_GEMFILE" => nil, "RUBYGEMS_GEMDEPS" => nil }
      run = lambda do |cwd, *args|
        log, status = Open3.capture2e(env, RbConfig.ruby, *args, chdir: cwd)
        unless status.success?
          Dir.glob(File.join(dir, "results", "*.log")).each do |file|
            log << "\n#{File.basename(file)}\n" << File.read(file).lines.last(15).join
          end
        end
        assert status.success?, "#{args.inspect} failed:\n#{log}"
      end
      run.call(ROOT, "-S", "gem", "build", "rubylemma.gemspec", "--output", package)
      local_repo = File.join(dir, "local-gems")
      install_env = { "GEM_HOME" => home, "GEM_PATH" => home }
      staged = LocalGemDependencies.stage!(package: package, local_repo: local_repo, env: install_env)
      assert_equal 0, staged.fetch(:status).exitstatus, "#{staged.fetch(:stdout)}#{staged.fetch(:stderr)}"
      install_out, install_err, install_status = LocalGemDependencies.install!(package: package, gem_home: home,
                                                                              bindir: File.join(home, "bin"),
                                                                              local_repo: local_repo, env: install_env)
      assert_equal 0, install_status.exitstatus, "#{install_out}#{install_err}"

      # Keep the installed dependency closure available, and check which gem the wrapper actually activated.
      env["GEM_HOME"] = home
      env["GEM_PATH"] = [home, *Gem.path].join(File::PATH_SEPARATOR)
      env["QUINT_BIN"] = LocalGemDependencies.quint_executable(ROOT)
      File.write(File.join(dir, "record.rb"), <<~'RUBY')
        at_exit { File.write("activated.txt", Gem.loaded_specs.fetch("rubylemma").full_gem_path) }
      RUBY
      FileUtils.cp(TARGET, File.join(dir, "policy.rb"))
      run.call(dir, "-r./record.rb", "-x", File.join(home, "bin/rubylemma"),
               "replay-leave", "--allow-execution", "policy.rb", "results")
      installed = File.realpath(File.read(File.join(dir, "activated.txt")))
      assert_equal File.realpath(File.join(home, "gems")), File.dirname(installed)
      report = JSON.parse(File.read(File.join(dir, "results/report.json")))
      assert_equal Digest::SHA256.file(File.join(installed, "lean-toolchain")).hexdigest,
                   report.fetch("inputs").fetch("lean-toolchain")
      assert_equal 0, report.dig("lean_version", "exit")
      assert_includes report.dig("lean_version", "stdout"), "version 4.36.0"
      assert_equal true, report.fetch("execution_complete")
      assert_equal false, report.fetch("normative_approved")
      %w[NeutralPolicy.lean LeaveEffects.lean RailsD03.lean database_expectation.json].each do |name|
        path = "test/fixtures/rf36/#{name}"
        expected = Digest::SHA256.file(File.join(ROOT, path)).hexdigest
        assert_equal expected, Digest::SHA256.file(File.join(installed, path)).hexdigest
        assert_equal expected, report.fetch("inputs").fetch(path)
      end
      check_installed_database_replay(dir, env, installed)
    end
  end

  def check_installed_database_replay(dir, env, installed)
    service = File.join(dir, "leave_service.rb")
    FileUtils.cp(File.join(File.dirname(TARGET), "leave_service.rb"), service)
    policy = File.join(dir, "policy.rb")
    original = File.binread(policy)
    changed = original.sub("return false unless actor_tenant == request_tenant", "# tenant guard removed")
    refute_equal original, changed
    controls = File.binread(File.join(File.dirname(TARGET), "independent_expectation.json"))
    cases = JSON.parse(controls).fetch("expectation").fetch("policy_cases")
    wrapper = File.join(env.fetch("GEM_HOME"), "bin/rubylemma")
    marker = File.join(dir, "activated.txt")
    [["db-original", original, 0], ["db-changed", changed, 1]].each do |output, bytes, code|
      File.binwrite(policy, bytes)
      File.unlink(marker)
      log, status = Open3.capture2e(env, RbConfig.ruby, "-r./record.rb", "-x", wrapper,
                                    "replay-leave-effects", "--allow-execution", "--service", "leave_service.rb",
                                    "policy.rb", output, chdir: dir)
      detail = if File.file?(File.join(dir, output, "report.json"))
                 log + "\n" + File.binread(File.join(dir, output, "report.json"))
               else
                 log
               end
      assert_equal code, status.exitstatus, detail
      assert_equal installed, File.realpath(File.read(marker))
      report = JSON.parse(File.binread(File.join(dir, output, "report.json")))
      assert_equal Digest::SHA256.hexdigest(bytes), report.fetch("target_sha256")
      assert_equal false, report.fetch("normative_approved")
      assert_empty report.fetch("incomplete")
      db = report.fetch("runs").fetch("database")
      assert_equal Digest::SHA256.file(service).hexdigest, db.fetch("service_sha256")
      db_expectation_path = File.join(ROOT, "test/fixtures/rf36/database_expectation.json")
      db_expectation = JSON.parse(File.binread(db_expectation_path))
      db_expectation_digest = Digest::SHA256.file(db_expectation_path).hexdigest
      assert_equal DATABASE_EXPECTATION_SHA256, db_expectation_digest
      assert_equal db_expectation_digest, db.fetch("database_expectation_sha256")
      assert_equal db_expectation_digest,
                   Digest::SHA256.hexdigest(File.binread(File.join(installed, "test/fixtures/rf36/database_expectation.json")))
      expected_frames = db_expectation.fetch("cases").to_h { |entry| [entry.fetch("frame"), entry] }
      assert_equal expected_frames.keys.sort, db.fetch("frames").keys.sort
      expected_frames.each do |name, expected_frame|
        frame = db.fetch("frames").fetch(name)
        assert_equal expected_frame.fetch_values("request_id", "employee_id"),
                     frame.fetch_values("request_id", "employee_id"), name
        assert_equal expected_frame.fetch("before"), frame.fetch("before"), name
        assert_equal expected_frame.fetch("durable"), frame.fetch("durable"), name
        assert_equal expected_frame.fetch("changes"), frame.fetch("changes"), name
      end
      assert_equal Digest::SHA256.hexdigest(controls), report.fetch("expectation_sha256")
      assert_equal cases.keys.sort, db.fetch("cases").keys.sort
      cases.each do |id, control|
        row = db.fetch("cases").fetch(id)
        assert_equal Digest::SHA256.hexdigest(JSON.generate(control.fetch("call"))), row.fetch("call_sha256"), id
        assert_equal control.fetch("expected"), row.fetch("expected"), id
        next if code == 1 && id == "other_tenant_manager_denied"

        assert_equal control.fetch("expected"), row.fetch("decision"), id
      end
      frame = db.fetch("cases").fetch("other_tenant_manager_denied")
      assert_equal({ "allowed" => false }, frame.fetch("expected"))
      if code.zero?
        assert_equal "matched", db.fetch("status")
        assert_equal "transaction_rollback", frame.fetch("events").last
        assert_equal frame.fetch("before"), frame.fetch("durable")
      else
        assert_equal "mismatch", db.fetch("status")
        assert_equal ["other_tenant_manager_denied"], db.fetch("policy_differences")
        assert_equal({ "allowed" => true }, frame.fetch("decision"))
        assert_equal "transaction_commit", frame.fetch("events").last
        assert_equal [[17, 1]], frame.dig("durable", "audits")
      end
    end
  end

  def test_contradictory_normal_suite_counts_prevent_completion
    Dir.mktmpdir do |dir|
      target = File.join(dir, "policy.rb")
      extra = <<~RUBY
        puts "5 runs, 1 assertions, 1 failures, 0 errors, 0 skips" if File.basename($PROGRAM_NAME) == "neutral_policy_test.rb"
      RUBY
      File.binwrite(target, File.binread(TARGET) + "\n" + extra)
      _, err, status = Open3.capture3(RbConfig.ruby, CLI, "replay-leave", "--allow-execution", target, "result", chdir: dir)
      report = JSON.parse(File.binread(File.join(dir, "result/report.json")))
      normal = report.fetch("runs").find { |run| run.fetch("suite") == "normal" }
      assert_equal 0, normal.fetch("exit"), err
      assert_equal 2, File.binread(File.join(dir, "result/normal.log")).scan(/^5 runs,/).size
      refute normal.fetch("complete"), normal.inspect
      assert_nil normal.fetch("counts")
      refute report.fetch("execution_complete")
      refute status.success?
    end
  end

  def test_trusted_file_and_mutated_boundary
    Dir.mktmpdir do |dir|
      target = File.join(dir, "policy copy.rb")
      FileUtils.cp(TARGET, target)
      git = lambda do |*args|
        out, err, status = Open3.capture3("git", "-c", "core.autocrlf=false", *args, chdir: dir)
        assert status.success?, err
        out.strip
      end
      git.call("init", "-q")
      git.call("add", "--", File.basename(target))
      git.call("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
               "commit", "--no-gpg-sign", "-qm", "baseline")
      command = [RbConfig.ruby, CLI, "replay-leave", "--allow-execution", target]
      _, err, status = Open3.capture3(*command, "baseline", chdir: dir)
      assert status.success?, err
      report = JSON.parse(File.read(File.join(dir, "baseline/report.json")))
      assert_equal git.call("rev-parse", "HEAD"), report.fetch("target_commit")
      effects = "test/fixtures/rf36/LeaveEffects.lean"
      assert_equal Digest::SHA256.file(File.join(ROOT, effects)).hexdigest, report.fetch("inputs").fetch(effects)
      assert_equal [5, 5, 3], report.fetch("runs").map { |row| row.dig("counts", "runs") }
      refute report.key?("pbt_rerun")
      assert_equal "pending", report.fetch("approval")
      assert_equal false, report.fetch("normative_approved")
      assert_equal Digest::SHA256.file(target).hexdigest, report.fetch("target_sha256")
      assert_equal [0, 0, 0], report.fetch("runs").map { |row| row.fetch("exit") }
      review_path = File.join(dir, "baseline/review.json")
      assert_equal Digest::SHA256.file(review_path).hexdigest, report.fetch("review_sha256")
      baseline = JSON.parse(File.read(review_path))
      assert_equal 16, baseline.fetch("controls").length
      assert_empty baseline.fetch("differences")
      assert_equal "inclusive", baseline.dig("balance_review", "recommendation")
      assert_equal "inclusive", baseline.dig("balance_review", "observed_match")
      assert_equal report.fetch("inputs").fetch("test/fixtures/rf36/REQUIREMENTS.md"),
                   baseline.dig("balance_review", "requirements_sha256")
      assert_equal false, baseline.fetch("normative_approved")
      assert_equal "pending", baseline.fetch("approval")
      trace = JSON.parse(File.read(File.join(dir, "baseline/observations.json")))
      assert_equal 4096, trace.dig("pbt", "attempted")
      assert_equal trace.dig("pbt", "tested"), trace.dig("rspec", "example_count")
      assert_equal 0, trace.dig("rspec", "failure_count")
      assert_equal 0, trace.dig("rspec", "pending_count")
      assert_equal trace.fetch("observations").map { |row| row.fetch("result") },
                   trace.fetch("observations").map { |row| row.fetch("rspec") }
      assert_equal report.fetch("target_sha256"), trace.dig("rspec", "target_sha256")
      assert_equal trace.dig("pbt", "tested"), trace.fetch("observations").size
      assert_operator trace.fetch("observations").size, :>=, 1800
      File.write(target, File.read(target).sub("requested <= total", "requested < total"))
      _, _, status = Open3.capture3(*command, "changed", chdir: dir)
      refute status.success?
      changed = JSON.parse(File.read(File.join(dir, "changed/report.json")))
      assert_equal "unknown", changed.fetch("target_commit")
      refute_equal report.fetch("target_sha256"), changed.fetch("target_sha256")
      assert_equal 3, changed.fetch("runs").size
      assert changed.fetch("runs").all? { |row| row.fetch("exit") != 0 }
      evidence = changed.fetch("pbt_rerun")
      assert_equal 1, evidence.fetch("exit")
      changed_dir = File.join(dir, "changed")
      review = JSON.parse(File.read(File.join(changed_dir, "review.json")))
      assert_equal ["manager_same_tenant_exact_balance"], review.fetch("differences")
      assert_equal "inclusive", review.dig("balance_review", "recommendation")
      assert_equal "strict", review.dig("balance_review", "observed_match")
      exact = review.fetch("controls").fetch("manager_same_tenant_exact_balance")
      assert_equal({ "allowed" => true }, exact.fetch("proposed"))
      assert_equal({ "allowed" => false }, exact.fetch("observed"))
      assert_equal 6, exact.dig("input", "requested")
      assert_includes exact.fetch("basis"), "exact balance boundary"
      assert_equal changed.fetch("target_sha256"), review.fetch("target_sha256")
      assert_equal evidence.dig("files", "minimum.json"), review.fetch("minimum_sha256")
      refute File.exist?(File.join(changed_dir, "neutral_policy.rb"))
      %w[pbt.json leave_spec.rb minimum.json].each do |file|
        assert_equal Digest::SHA256.file(File.join(changed_dir, file)).hexdigest, evidence.fetch("files").fetch(file)
      end
      minimum = JSON.parse(File.read(File.join(changed_dir, "minimum.json")))
      assert_equal changed.fetch("target_sha256"), minimum.fetch("target_sha256")
      assert_equal "postcondition:0", minimum.fetch("violation")
      assert_equal false, minimum.fetch("result")
      rspec = evidence.fetch("minimum_rspec")
      assert_equal "mismatch", rspec.fetch("status")
      assert_equal [false], rspec.fetch("decisions")
      assert_equal [0], rspec.fetch("failed_indices")
      assert_equal [1, 1, 0, 1], rspec.fetch_values("example_count", "failure_count", "pending_count", "exit")
      assert_equal changed.fetch("target_sha256"), rspec.fetch("target_sha256")
      assert_equal Digest::SHA256.hexdigest(JSON.generate([minimum.fetch("args")])), rspec.fetch("input_sha256")
      assert_equal evidence.dig("files", "minimum.json"), rspec.fetch("minimum_sha256")
      assert_equal Digest::SHA256.file(File.join(changed_dir, "minimum-rspec.log")).hexdigest, rspec.fetch("log_sha256")
      models = evidence.fetch("minimum_models")
      assert_equal changed.dig("inputs", "lean-toolchain"), models.dig("lean", "toolchain_sha256")
      assert_equal 0, models.dig("lean", "lean_version", "exit")
      assert_equal changed.dig("lean_version", "stdout"), models.dig("lean", "lean_version", "stdout")
      assert_equal evidence.dig("files", "minimum.json"), models.fetch("minimum_sha256")
      %w[lean quint].each do |name|
        row = models.fetch(name)
        assert_equal "disagree", row.fetch("comparison")
        assert_equal "allow", row.fetch("decision")
        assert_equal 0, row.fetch("exit")
        row.fetch("files").each do |path, sha|
          assert_equal sha, Digest::SHA256.file(File.join(changed_dir, path)).hexdigest
        end
      end
      assert_equal 1321, minimum.fetch("visited")
      assert_equal 671, minimum.fetch("tested")
      assert_equal 650, minimum.fetch("discarded")
      assert_equal true, minimum.fetch("reproduced")
      assert_equal({ "role" => "manager", "actor_tenant" => "tenant-a", "request_tenant" => "tenant-a",
                     "actor_id" => 1, "requester_id" => 2, "total" => 1, "used" => 0, "requested" => 1 },
                   minimum.fetch("args"))
      failures = JSON.parse(File.read(File.join(changed_dir, "pbt.json"))).fetch("failures")
      refute_empty failures
      failures.each do |failure|
        assert_equal changed.fetch("target_sha256"), failure.dig("replay", "target_sha256")
        args = failure.fetch("args")
        assert_equal args.fetch("total") - args.fetch("used"), args.fetch("requested")
      end
      FileUtils.cp(target, File.join(changed_dir, "neutral_policy.rb"))
      _, err, status = Open3.capture3(RbConfig.ruby, "leave_spec.rb", chdir: changed_dir)
      assert_equal 1, status.exitstatus
      assert_includes err, "counterexample 1"
      FileUtils.cp(TARGET, File.join(changed_dir, "neutral_policy.rb"))
      _, _, status = Open3.capture3(RbConfig.ruby, "leave_spec.rb", chdir: changed_dir)
      assert_equal 2, status.exitstatus
      _, err, status = Open3.capture3(RbConfig.ruby, "leave_spec.rb", "--verify-fix", chdir: changed_dir)
      assert status.success?, err
      assert_includes File.read(File.join(dir, "changed/normal.log")), "exact_is_allowed"
    end
  end

  def test_boundary_advice_distinguishes_rules_and_withholds_on_conflict
    require_relative "../lib/rails_formal/leave_review"
    Dir.mktmpdir do |dir|
      files = %w[REQUIREMENTS.md independent_expectation.json policy_probe.rb]
      files.each { |file| FileUtils.cp(File.join(File.dirname(TARGET), file), dir) }
      path = File.join(dir, "neutral_policy.rb")
      File.binwrite(path, File.binread(TARGET).sub("requested <= total", "requested < total"))
      expectation = File.join(dir, "independent_expectation.json")
      snapshot = lambda do
        files.to_h { |file| ["test/fixtures/rf36/#{file}", Digest::SHA256.file(File.join(dir, file)).hexdigest] }
      end
      collect = lambda do |inputs = snapshot.call|
        report = { approval: "pending", target_commit: "unknown", inputs: inputs,
                   target_sha256: Digest::SHA256.file(path).hexdigest }
        RailsFormal::LeaveReview.collect(dir, report)
      end
      review = collect.call
      advice = review.fetch("balance_review")
      assert_equal "inclusive", advice.fetch("recommendation")
      assert_equal "strict", advice.fetch("observed_match")
      assert_equal ["manager_same_tenant_exact_balance"], advice.fetch("reference_conflicts")
      assert_empty advice.fetch("unexplained_controls")
      assert_equal [5, 6, 7], advice.fetch("examples").map { |row| row.fetch("requested") }
      assert_equal [true, true, false], advice.fetch("examples").map { |row| row.fetch("inclusive") }
      assert_equal [true, false, false], advice.fetch("examples").map { |row| row.fetch("strict") }
      assert_equal "manager_same_tenant_exact_balance", advice.fetch("distinguishing_control")
      refute review.fetch("normative_approved")
      strict = File.binread(path)
      File.binwrite(path, strict.sub("requested < total - used", "requested >= total - used"))
      unexplained = collect.call.fetch("balance_review")
      assert_equal "neither", unexplained.fetch("observed_match")
      assert_equal "withhold", unexplained.fetch("recommendation")
      assert_equal "inclusive", unexplained.fetch("referenced_boundary")
      assert_equal %w[manager_same_tenant_within_balance manager_same_tenant_over_balance],
                   unexplained.fetch("unexplained_controls")
      refute unexplained.key?("question")
      File.binwrite(path, strict)
      stale = snapshot.call
      stale["test/fixtures/rf36/independent_expectation.json"] = "0" * 64
      assert_equal "withhold", collect.call(stale).dig("balance_review", "recommendation")
      source = File.join(dir, "REQUIREMENTS.md")
      original = File.binread(source)
      File.binwrite(source, original.sub("no greater than", "strictly less than"))
      assert_equal "missing or stale boundary reference", collect.call.dig("balance_review", "reason")
      File.binwrite(source, original)
      data = JSON.parse(File.binread(expectation))
      cases = data.fetch("expectation").fetch("policy_cases")
      exact = cases.fetch(advice.fetch("distinguishing_control"))
      exact["expected"]["allowed"] = false
      File.binwrite(expectation, JSON.generate(data))
      conflict = collect.call
      assert_empty conflict.fetch("differences")
      assert_equal "withhold", conflict.dig("balance_review", "recommendation")
      exact["expected"]["allowed"] = true
      exact["call"]["actor_id"] = 99
      File.binwrite(expectation, JSON.generate(data))
      assert_equal "withhold", collect.call.dig("balance_review", "recommendation")
    end
  end

  def test_review_exposes_changed_effect_order_exceptions_and_argument_positions
    require_relative "../lib/rails_formal/leave_review"
    Dir.mktmpdir do |dir|
      %w[REQUIREMENTS.md independent_expectation.json policy_probe.rb].each do |file|
        FileUtils.cp(File.join(File.dirname(TARGET), file), dir)
      end
      source = File.read(TARGET).sub('"request_read", "employee_read"', '"employee_read", "request_read"')
                               .sub("actor: actor_id, request: request_id", "actor: request_id, request: actor_id")
                               .sub('raise ArgumentError, "requested must be positive"', "return false")
      File.binwrite(File.join(dir, "neutral_policy.rb"), source)
      report = { approval: "pending", target_commit: "unknown", target_sha256: Digest::SHA256.hexdigest(source) }
      review = RailsFormal::LeaveReview.collect(dir, report)
      assert_equal %w[nonpositive_requested_raises effects_approved effects_rejected converter], review.fetch("differences")
      assert_equal "ArgumentError", review.dig("controls", "nonpositive_requested_raises", "proposed", "error_class")
      assert_equal false, review.dig("controls", "nonpositive_requested_raises", "observed", "allowed")
      assert_equal "employee_read", review.dig("controls", "effects_approved", "observed", 0)
      assert_equal 7, review.dig("controls", "converter", "observed", "actor")
      refute review.fetch("normative_approved")
      FileUtils.cp(TARGET, dir)
      drift = RailsFormal::LeaveReview.collect(dir, report)
      assert_equal "incomplete", drift.fetch("status")
      refute drift.key?("differences")
    end
  end

  def test_minimum_is_replayed_against_actual_model_bytes
    require_relative "../lib/rails_formal/leave_model_replay"
    args = { "role" => "manager", "actor_tenant" => "a", "request_tenant" => "a",
             "actor_id" => 2, "requester_id" => 1, "total" => 1, "used" => 0, "requested" => 1 }
    witness = JSON.generate("args" => args, "result" => true)
    Dir.mktmpdir do |dir|
      model = File.read(File.join(File.dirname(TARGET), "leave_policy.qnt"))
      File.write(File.join(dir, "leave_policy.qnt"), model.sub("requested <= total", "requested < total"))
      File.write(File.join(dir, "NeutralPolicy.lean"), "def invalid : Nat := false")
      result = RailsFormal::LeaveModelReplay.observe(dir, dir, witness)
      assert_equal "deny", result.dig("quint", "decision")
      assert_equal "disagree", result.dig("quint", "comparison")
      assert_equal "execution_error", result.dig("lean", "comparison")
      refute result.fetch("lean").key?("decision")
    end
  end

  def test_missing_quint_does_not_suppress_the_lean_observation
    require_relative "../lib/rails_formal/leave_model_replay"
    fixture = File.dirname(TARGET)
    controls = JSON.parse(File.read(File.join(fixture, "independent_expectation.json")))
    args = controls.fetch("expectation").fetch("policy_cases").fetch("manager_same_tenant_exact_balance").fetch("call")
    witness = JSON.generate("args" => args, "result" => true)
    previous = ENV["QUINT_BIN"]
    Dir.mktmpdir do |dir|
      ENV["QUINT_BIN"] = File.join(dir, "no-quint")
      result = RailsFormal::LeaveModelReplay.observe(fixture, dir, witness)
      assert_equal "incomplete", result.dig("quint", "comparison")
      refute result.fetch("quint").key?("decision")
      assert_equal "allow", result.dig("lean", "decision")
      assert_equal "agree", result.dig("lean", "comparison")
      require_relative "../lib/rails_formal/leave_replay"
      path = File.join(dir, "minimum.json")
      File.binwrite(path, witness)
      rerun = { files: { "minimum.json" => Digest::SHA256.hexdigest(witness) }, minimum_models: result }
      replay = -> { RailsFormal::LeaveReplay.minimum_rspec(dir, File.binread(TARGET), rerun) }
      assert_equal "incomplete", replay.call.fetch("status")
      result["quint"] = { "decision" => "deny" }
      assert_equal "no common model decision", replay.call.fetch("error")
      result["quint"] = { "decision" => "allow" }
      File.binwrite(path, witness + " ")
      assert_equal "minimum changed", replay.call.fetch("error")
      refute File.exist?(File.join(dir, "minimum-rspec.log"))
    end
  ensure
    ENV["QUINT_BIN"] = previous
  end

  def test_sequence_dependent_failure_is_not_an_isolated_minimum
    require_relative "../lib/rails_formal/leave_replay"
    require_relative "../lib/rails_formal/verification_portfolio"
    fixture = File.dirname(TARGET)
    contract = JSON.parse(File.read(File.join(fixture, "pbt_contract.json")))
    Dir.mktmpdir do |dir|
      FileUtils.cp(File.join(fixture, "find_minimum.rb"), dir)
      source = File.read(TARGET).sub("return false unless role", <<~RUBY.chomp)
        @calls = (@calls || 0) + 1
        return true if @calls == 2
        return false unless role
      RUBY
      File.binwrite(File.join(dir, "neutral_policy.rb"), source)
      failure = { "violation" => "postcondition:0" }
      error = assert_raises(ArgumentError) do
        RailsFormal::LeaveReplay.minimum(dir, contract, failure, Digest::SHA256.hexdigest(source))
      end
      assert_includes error.message, "minimum replay incomplete"
      assert_includes error.message, "violation not reproduced"
    end
  end

  def test_missing_model_checker_is_not_a_policy_counterexample
    Dir.mktmpdir do |dir|
      env = { "QUINT_BIN" => File.join(dir, "missing-quint") }
      _, _, status = Open3.capture3(env, RbConfig.ruby, CLI, "replay-leave", "--allow-execution",
                                    TARGET, "partial", chdir: dir)
      assert_equal 1, status.exitstatus
      report = JSON.parse(File.read(File.join(dir, "partial/report.json")))
      assert_equal false, report.fetch("execution_complete")
      assert_equal 0, report.dig("pbt_rerun", "exit")
      assert_equal "passed", JSON.parse(File.read(File.join(dir, "partial/pbt.json"))).fetch("status")
      refute File.exist?(File.join(dir, "partial/leave_spec.rb"))
      refute File.exist?(File.join(dir, "partial/minimum.json"))
    end
  end

  def test_no_implicit_execution_or_overwrite
    Dir.mktmpdir do |dir|
      target = File.join(dir, "must_not_run.rb")
      File.write(target, 'File.write("executed", "yes")')
      [[target, "new"], ["--allow-execution", target, "."]].each do |args|
        _, _, status = Open3.capture3(RbConfig.ruby, CLI, "replay-leave", *args, chdir: dir)
        assert_equal 2, status.exitstatus
      end
      refute File.exist?(File.join(dir, "new"))
      refute File.exist?(File.join(dir, "executed"))
    end
  end
end
