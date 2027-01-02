# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"

class GemSpecReviewTest < Minitest::Test
  CLI = ENV.fetch("RF33_TEST_CLI", File.expand_path("../bin/rubylemma", __dir__))
  SAMPLE = File.expand_path("fixtures/rails_demo/neutral_rails_consumer", __dir__)

  def test_japanese_and_acronym_risks_and_rails_names_reach_the_cli_plan
    Dir.mktmpdir do |dir|
      app = File.join(dir, "consumer")
      FileUtils.cp_r(SAMPLE, app)
      File.binwrite(File.join(app, "test/local_test.rb"), <<~RUBY)
        class LocalTest < Minitest::Test
          def test_rules
            assert_equal true, account.別テナントの承認権限あり?
            assert_equal 0, account.支払後の残高
            assert_equal false, account.再試行時の競合
            assert_equal true, DBTransaction.valid?
            assert_equal true, APIClient.ready?
            assert_equal true, clock.ready?
            assert_equal true, actor.authorized?
            assert_equal true, job.idempotent?
            assert_equal 0, account.balances.sum
            assert_equal true, row.foreign_key?
            assert_equal ActiveRecord::RecordNotUnique, failure.class
            assert_equal ActiveRecord::StaleObjectError, stale.class
            assert_equal true, clock.staleness_key?
            assert_equal true, account.unauthorized?
            assert_equal true, items.unique_index?
            assert_equal true, order.state_machine.ready?
            assert_equal true, device.foreign_keyboard?
            assert_equal true, unique.index?
            assert_equal true, items.stale_object_errors?
          end
        end
      RUBY
      _, err, status = Open3.capture3(RbConfig.ruby, CLI, "inspect-specs", app, "review", chdir: dir)
      assert_equal 1, status.exitstatus, err
      registry = JSON.parse(File.binread(File.join(dir, "review/registry.json")))
      plan = JSON.parse(File.binread(File.join(dir, "review/stages/verification-plan.json")))
      rows = registry.fetch("properties").select { |r| r.dig("source", "path") == "test/local_test.rb" }
      assert_equal 19, rows.size
      {
        "権限" => [%w[approval authorization isolation], %w[model_check normal_test pbt theorem]],
        "残高" => [%w[computation], %w[normal_test pbt theorem]],
        "再試行" => [%w[concurrency synchronization], %w[model_check normal_test]],
        "DBTransaction" => [%w[crud isolation], %w[differential model_check normal_test]],
        "APIClient" => [%w[dependency_boundary], %w[contract_test differential normal_test]],
        "clock.ready" => [[], %w[normal_test]],
        "actor.authorized" => [%w[authorization], %w[model_check normal_test pbt theorem]],
        "job.idempotent" => [%w[synchronization], %w[model_check normal_test]],
        "balances" => [%w[computation], %w[normal_test pbt theorem]],
        "foreign_key" => [%w[crud], %w[differential normal_test]],
        "RecordNotUnique" => [%w[crud], %w[differential normal_test]],
        "StaleObjectError" => [%w[concurrency], %w[model_check normal_test]],
        "staleness_key" => [[], %w[normal_test]],
        "unauthorized" => [%w[authorization], %w[model_check normal_test pbt theorem]],
        "unique_index" => [%w[crud], %w[differential normal_test]],
        "state_machine" => [%w[approval], %w[model_check normal_test pbt]],
        "foreign_keyboard" => [[], %w[normal_test]],
        "unique.index" => [[], %w[normal_test]],
        "stale_object_errors" => [[], %w[normal_test]]
      }.each do |term, (dimensions, methods)|
        row = rows.find { |r| r.fetch("description").include?(term) }
        assert_equal dimensions, row.fetch("risk_terms").keys.sort, term
        dimensions.each { |key| assert_equal "high", row.fetch("risks").fetch(key) }
        assert_includes row.fetch("risk_terms").values.flatten, term if term.match?(/\p{Han}/)
        assert_equal "pending", row.fetch("risk_review")
        assert_equal ["not_run"], row.fetch("methods").values.uniq
        property = plan.dig("plan", "properties").find { |r| r.fetch("id") == row.fetch("id") }
        assert_equal methods, property.fetch("required_methods").sort, term
      end

      registry.fetch("properties").each do |row|
        row["risk_reason"] = "Reviewed local rules"
        row["risk_assumptions"] = []
      end
      rows.find { |r| r.fetch("description").include?("残高") }["risks"]["computation"] = "low"
      baseline = File.join(dir, "lowered.json")
      File.binwrite(baseline, JSON.generate(registry))
      _, err, status = Open3.capture3(RbConfig.ruby, CLI, "inspect-specs", app, "lowered",
                                      "--risk-baseline", baseline, Digest::SHA256.file(baseline).hexdigest, chdir: dir)
      assert_equal 2, status.exitstatus, err
      assert_includes err, "lowered computation risk"
      refute File.exist?(File.join(dir, "lowered/registry.json"))
    end
  end

  def test_review_rejects_duplicate_or_unmatched_property_links
    require File.expand_path("../lib/rails_formal/spec_review", File.dirname(CLI))

    rows = [{ "id" => "first" }, { "id" => "second" }]
    valid = { "properties" => rows }
    [[rows.first, rows.first], rows.reverse + [rows.first], [rows.first], rows + [{ "id" => "extra" }]].each do |items|
      invalid = { "properties" => items }
      [[invalid, valid], [valid, invalid]].each do |registry, plan|
        assert_raises(RailsFormal::Workflow::ManifestError) do
          RailsFormal::SpecReview.review_expectations(rows, registry, { "plan" => plan })
        end
      end
    end
  end

  def test_rule_risk_baseline_cannot_lower_or_claim_execution
    Dir.mktmpdir do |dir|
      app = File.join(dir, "consumer")
      FileUtils.cp_r(SAMPLE, app)
      service = File.join(app, "app/services/review_service.rb")
      FileUtils.mkdir_p(File.dirname(service))
      File.write(service, <<~RUBY)
        class ReviewService
          def neutral_value
            1
          end

          def calculate(amount)
            # #{"padding " * 50}
            tenant.balance + amount
          end
        end
      RUBY
      inspect = lambda do |*args|
        Open3.capture3(RbConfig.ruby, CLI, "inspect-rules", app, *args, chdir: dir)
      end
      out, err, code = inspect.call
      assert_equal 1, code.exitstatus, err
      report = JSON.parse(out)
      registry = report.fetch("rule_risks")
      properties = registry.fetch("properties")
      assert_equal report.dig("extraction", "extracted_rules").map { |r| r["id"] }, properties.map { |r| r["id"] }
      neutral = properties.find { |r| r["description"].include?("ReviewService neutral_value") }
      assert_equal "unknown", neutral.fetch("risk_review")
      assert_equal ["normal_test"], neutral.fetch("required_methods")
      assert_equal "unknown", neutral.dig("supplemental_review", "selection")
      assert_empty neutral.fetch("supplemental_review").fetch("recommendations")
      fee = properties.find { |r| r["description"].include?("ReviewService calculate") }
      assert_equal "high", fee.dig("risks", "isolation")
      assert_equal "high", fee.dig("risks", "computation")
      assert_includes fee.fetch("required_methods"), "theorem"
      refute_empty fee.fetch("rationale")
      advice = fee.fetch("supplemental_review").fetch("recommendations")
      assert_includes advice.fetch("abstract_interpretation").fetch("triggers"), "computation"
      assert_includes advice.fetch("symbolic_execution").fetch("triggers"), "isolation"
      assert_includes advice.fetch("external_certificate").fetch("triggers"), "theorem"
      assert_equal [176, 177, 180], fee.dig("supplemental_review", "related_issues")
      assert advice.values.all? { |item| !item.fetch("independent_check").empty? }
      properties.each do |row|
        row["supplemental_review"] = { "selection" => "passed", "recommendations" => {} }
        row["risk_reason"] = "External ledger"
        row["risk_assumptions"] = ["Remote write"]
        row["risks"]["dependency_boundary"] = "high"
        row["methods"] = { "normal_test" => "passed" }
      end
      path = File.join(dir, "reviewed.json")
      replay = lambda do
        File.write(path, JSON.generate(registry))
        inspect.call("--risk-baseline", path, Digest::SHA256.file(path).hexdigest)
      end
      out, err, code = replay.call
      assert_equal 1, code.exitstatus, err
      reviewed = JSON.parse(out).dig("rule_risks", "properties")
      assert reviewed.all? { |row| row["required_methods"].include?("contract_test") }
      assert reviewed.all? { |row| row["methods"].values.uniq == ["not_run"] }
      reviewed.each do |row|
        review = row.fetch("supplemental_review")
        assert_equal "proposed", review.fetch("selection")
        assert_includes review.dig("recommendations", "fuzzing", "triggers"), "dependency_boundary"
        assert review.fetch("recommendations").values.all? { |item| item.fetch("execution") == "not_run" }
      end
      fee["risks"]["isolation"] = "low"
      _, err, code = replay.call
      assert_equal 2, code.exitstatus
      assert_includes err, "lowered isolation"
      fee["risks"]["isolation"] = "high"
      _, _, invalid = inspect.call("--risk-baselin", path, Digest::SHA256.file(path).hexdigest)
      assert_equal 2, invalid.exitstatus
      properties.pop
      _, err, code = replay.call
      assert_equal 2, code.exitstatus
      assert_includes err, "missing risk baseline property"
    end
  end

  def test_inspect_rules_keeps_static_edges_and_locked_gems_separate
    Dir.mktmpdir do |dir|
      app = File.join(dir, "consumer")
      FileUtils.cp_r(SAMPLE, app)
      File.write(File.join(app, "app/models/sentinel.rb"), "raise 'do not run the target'\n")
      before = snapshot(app)
      inspect = lambda do
        out, err, status = Open3.capture3(RbConfig.ruby, CLI, "inspect-rules", app, chdir: dir)
        assert_equal 1, status.exitstatus, err
        JSON.parse(out)
      end
      report = inspect.call
      assert_equal "not_run", report.fetch("execution")
      assert_equal false, report.fetch("normative_approved")
      assert_equal "pending_review", report.fetch("status")
      assert_empty report.fetch("diagnostics")
      extraction = report.fetch("extraction")
      assert_equal "complete_with_unconfirmed", extraction.dig("reuse", "business_rule_inventory", "status")
      assert extraction.fetch("extracted_rules").any? { |rule| rule["id"] && rule.dig("source", "line") }
      graph = extraction.fetch("dependency_graph")
      assert graph.fetch("edges").any? { |edge| edge["kind"] == "policy_delegation" }
      assert graph.key?("unresolved_edges")
      lock = report.fetch("lockfiles").fetch(0)
      assert_equal "Gemfile.lock", lock.fetch("path")
      assert_equal Digest::SHA256.file(File.join(app, "Gemfile.lock")).hexdigest, lock.fetch("sha256")
      assert_includes lock.fetch("gems"), { "name" => "actioncable", "version" => "8.0.5.2", "line" => 4 }
      refute lock.fetch("gems").any? { |gem| gem["version"].start_with?("=") }
      assert_equal before, snapshot(app)
      File.write(File.join(app, "Gemfile.lock"), "GEM\n  specs:\n    ok (1.2.3)\n    broken (\n")
      broken = inspect.call
      assert_equal "unresolved", broken.fetch("lockfiles").first.fetch("status")
      assert_equal "incomplete", broken.fetch("status")
      assert_includes broken.fetch("diagnostics"), {
        "code" => "lockfile_unresolved", "path" => "Gemfile.lock",
        "reason" => "malformed_lockfile_specs",
        "message" => "Lockfile candidates could not be resolved from static input."
      }
      assert_empty broken.fetch("lockfiles").first.fetch("gems")
      File.unlink(File.join(app, "Gemfile.lock"))
      missing = inspect.call
      assert_empty missing.fetch("lockfiles")
      assert_equal "incomplete", missing.fetch("status")
      assert_includes missing.fetch("diagnostics").map { |item| item.fetch("code") }, "lockfile_missing"
    end
  end

  def test_rule_review_diagnostics_distinguish_extraction_inventory_and_lock_failures
    require_relative "../lib/rails_formal/rule_review"
    extraction = {
      "status" => "incomplete",
      "reason" => "static extraction is incomplete: unparsed_regions_present",
      "gaps" => ["unparsed_regions_present"],
      "extracted_rules" => [{ "id" => "rule-1" }],
      "reuse" => {
        "business_rule_inventory" => {
          "status" => "unavailable", "error" => "Timeout::Error: business inventory timed out"
        }
      }
    }
    locks = [{ "path" => "Gemfile.lock", "status" => "unresolved", "reason" => "malformed_lockfile_specs" }]
    diagnostics = RailsFormal::RuleReview.incomplete_diagnostics(extraction, locks)
    assert_equal %w[extraction_incomplete business_inventory_unavailable lockfile_unresolved],
                 diagnostics.map { |entry| entry.fetch("code") }
    assert_includes diagnostics.first.fetch("gaps"), "unparsed_regions_present"
    assert_includes diagnostics[1].fetch("message"), "Timeout::Error"
    assert_equal "Gemfile.lock", diagnostics.last.fetch("path")
    assert_equal "malformed_lockfile_specs", diagnostics.last.fetch("reason")
  end

  def test_gap198_full_extraction_timeout_reports_no_partial_result
    require_relative "../lib/rails_formal/gap_198_rule_completeness"
    gap198 = RailsFormal::Gap198RuleCompleteness
    original_timeout = Timeout.method(:timeout)
    fake_extractor = Object.new

    Dir.mktmpdir do |root|
      with_replaced_singleton_method(RailsFormal::ReadOnlyInventory, :scan, ->(**_options) { {} }) do
        with_replaced_singleton_method(RailsFormal::Validation, :read_only_inventory!, ->(_document) { true }) do
          with_replaced_singleton_method(RailsFormal::BusinessRuleInventory, :scan, ->(**_options) { {} }) do
            with_replaced_singleton_method(RailsFormal::Validation, :business_rule_inventory!, ->(_document) { true }) do
              with_replaced_singleton_method(gap198::Extractor, :new, ->(**_options) { fake_extractor }) do
                with_replaced_singleton_method(Timeout, :timeout, lambda { |seconds, &block|
                  raise Timeout::Error if seconds == 65

                  original_timeout.call(seconds, &block)
                }) do
                  error = assert_raises(gap198::InvalidInput) { gap198.extract(root: root) }
                  assert_equal "GAP.198 extraction timed out; no partial result accepted", error.message
                end
              end
            end
          end
        end
      end
    end
  end

  def test_review_external_app_without_execution
    Dir.mktmpdir do |dir|
      app = File.join(dir, "sample app")
      FileUtils.cp_r(SAMPLE, app)
      assert system("git", "init", "-q", app)
      File.write(File.join(app, "app/models/sentinel.rb"), "raise 'never load this model'\n")
      assert system("git", "add", ".", chdir: app, err: File::NULL)
      assert system("git", "-c", "user.name=Fixture", "-c", "user.email=test@example.invalid",
                    "commit", "--no-gpg-sign", "-qm", "fixture", chdir: app)
      before = snapshot(app)
      out, err, status = Open3.capture3(RbConfig.ruby, CLI, "inspect-specs", app, "review", chdir: dir)
      assert_equal 1, status.exitstatus, err
      summary = JSON.parse(out)
      assert_equal "pending_review", summary.fetch("status")
      review = JSON.parse(File.read(File.join(dir, "review/review.json")))
      assert_equal false, review.fetch("normative_approved")
      assert_equal "not_run", review.fetch("execution")
      assert_equal 14, review.fetch("expectations").size
      assert_equal 4, review.fetch("expectations").count { |r| r["semantic_status"] == "unsupported" }
      row = review.fetch("expectations").find { |r| r["actual"] == "ApprovalPolicy.can_approve?(manager, pending)" }
      assert_equal "true", row.fetch("expected")
      assert_equal "test/approval_test.rb", row.dig("source", "path")
      assert_equal ["app/policies/approval_policy.rb"], row.fetch("possible_definitions").map { |s| s["path"] }
      assert_equal Digest::SHA256.file(File.join(dir, "review/review.json")).hexdigest, summary.fetch("review_sha256")
      assert_equal "gaps", summary.fetch("plan_status")
      assert_equal 1, summary.fetch("strict_exit_code")
      workspace = File.join(dir, "review")
      registry_path = File.join(workspace, "registry.json")
      registry = JSON.parse(File.read(registry_path))
      plan = JSON.parse(File.read(File.join(workspace, "stages/verification-plan.json")))
      manifest = JSON.parse(File.read(File.join(workspace, "manifest.json")))
      workflow_workspace = File.join(dir, "workflow")
      workflow_out, workflow_err, workflow_status = Open3.capture3(
        RbConfig.ruby, CLI, "workflow", "run", "--root", app, "--workspace", workflow_workspace,
        "--through", "verification-plan", "--property-registry", registry_path, chdir: dir
      )
      assert_equal 3, workflow_status.exitstatus, workflow_err
      integrated = JSON.parse(File.read(File.join(workflow_workspace, "stages/verification-plan.json")))
      assert_equal "complete", integrated.fetch("status")
      assert_equal registry.fetch("properties").map { |entry| entry.fetch("id") },
                   integrated.dig("plan", "properties").map { |entry| entry.fetch("id") }

      tampered_registry = JSON.parse(JSON.generate(registry))
      tampered_registry.fetch("properties").first.fetch("source")["sha256"] = "0" * 64
      tampered_registry_path = File.join(dir, "tampered-registry.json")
      File.write(tampered_registry_path, JSON.generate(tampered_registry))
      tampered_out, tampered_err, tampered_status = Open3.capture3(
        RbConfig.ruby, CLI, "workflow", "run", "--root", app,
        "--workspace", File.join(dir, "tampered-workflow"), "--through", "verification-plan",
        "--property-registry", tampered_registry_path, chdir: dir
      )
      assert_equal 2, tampered_status.exitstatus, "#{tampered_err} #{tampered_out[0, 300]}"
      assert_includes tampered_err, "does not match extracted expectation"

      assert_equal manifest.fetch("manifest_checksum"), review.fetch("manifest_checksum")
      assert_equal "pending_approval", plan.fetch("approval_status")
      assert_empty plan.fetch("proved_specifications")
      assert_equal Digest::SHA256.file(registry_path).hexdigest, plan.fetch("registry_sha256")
      assert_equal manifest.dig("stages", "evidence", "output_sha256"), plan.fetch("evidence_sha256")
      assert_equal review.fetch("expectations").map { |e| e.fetch("id") },
                   registry.fetch("properties").map { |e| e.fetch("id") }
      assert_equal 4, registry.fetch("properties").count { |e| e["semantic_status"] == "unsupported" }
      property = plan.dig("plan", "properties").find { |e| e["id"] == row["id"] }
      review.fetch("expectations").each do |expectation|
        item = expectation.fetch("verification")
        planned = plan.dig("plan", "properties").find { |entry| entry["id"] == expectation["id"] }
        %w[required_methods missing_or_incomplete missing_required_risk_dimensions risks out_of_scope].each do |key|
          assert_equal planned.fetch(key), item.fetch(key)
        end
        assert_equal "pending", item.fetch("risk_review")
        assert_equal planned.fetch("required_methods").sort, item.fetch("method_reasons").keys.sort
        assert_equal ["always_required"], item.dig("method_reasons", "normal_test")
        refute item.key?("risk_reason")
      end
      review_advice = row.fetch("verification").fetch("supplemental_review")
      assert_equal "proposed", review_advice.fetch("selection")
      advice = review_advice.fetch("recommendations")
      assert_includes advice.fetch("symbolic_execution").fetch("triggers"), "authorization"
      assert_equal ["theorem"], advice.fetch("external_certificate").fetch("triggers")
      advice.each_value do |entry|
        assert_equal "not_run", entry.fetch("execution")
        refute_empty entry.fetch("independent_check")
      end
      assert_includes row.dig("verification", "method_reasons", "theorem"), "authorization"
      refute_includes row.dig("verification", "method_reasons", "theorem"), "approval"
      assert_equal "high", property.dig("risks", "authorization")
      assert_includes property.fetch("required_methods"), "theorem"
      assert_includes property.fetch("required_methods"), "model_check"
      assert_equal ["not_run"], property.fetch("methods").values.uniq
      assert_equal 1, plan.dig("plan", "ci", "strict_exit_code")
      output, error, planned = Open3.capture3(RbConfig.ruby, CLI, "plan", registry_path, chdir: app)
      assert_equal 1, planned.exitstatus, error
      assert_equal plan.dig("plan", "method_totals"), JSON.parse(output).fetch("method_totals")
      assert_equal before, snapshot(app)
      _, _, again = Open3.capture3(RbConfig.ruby, CLI, "inspect-specs", app, "review", chdir: dir)
      assert_equal 2, again.exitstatus
      _, _, inside = Open3.capture3(RbConfig.ruby, CLI, "inspect-specs", app, File.join(app, "out"), chdir: dir)
      assert_equal 3, inside.exitstatus
      assert_equal before, snapshot(app)
    end
  end

  def test_no_expectations_and_unborn_git_history_do_not_become_success
    Dir.mktmpdir do |dir|
      app = File.join(dir, "empty")
      FileUtils.mkdir_p(File.join(app, "app/models"))
      File.write(File.join(app, "app/models/minimal.rb"), "class Minimal; end\n")
      assert system("git", "init", "-q", app)
      _, err, status = Open3.capture3(RbConfig.ruby, CLI, "inspect-specs", app, "unborn", chdir: dir)
      assert_equal 2, status.exitstatus
      assert_includes err, "HEAD"
      refute File.exist?(File.join(dir, "unborn"))
      assert system("git", "-c", "user.name=Fixture", "-c", "user.email=test@example.invalid",
                    "commit", "--allow-empty", "--no-gpg-sign", "-qm", "fixture", chdir: app)
      out, err, status = Open3.capture3(RbConfig.ruby, CLI, "inspect-specs", app, "review", chdir: dir)
      assert_equal 1, status.exitstatus, err
      assert_equal "incomplete", JSON.parse(out).fetch("status")
      assert_equal 0, JSON.parse(out).fetch("expectations")
      plan = JSON.parse(File.read(File.join(dir, "review/stages/verification-plan.json")))
      assert_equal "blocked", plan.fetch("status")
      assert_equal "blocked", JSON.parse(out).fetch("plan_status")
      assert_nil plan.fetch("plan")
    end
  end

  def test_pinned_risk_baseline_adds_obligations_without_importing_success
    Dir.mktmpdir do |dir|
      app = File.join(dir, "app")
      FileUtils.cp_r(SAMPLE, app)
      _, error, code = Open3.capture3(RbConfig.ruby, CLI, "inspect-specs", app, "first", chdir: dir)
      assert_equal 1, code.exitstatus, error
      baseline = JSON.parse(File.read(File.join(dir, "first/registry.json")))
      baseline.fetch("properties").each do |row|
        row["risk_reason"] = "Operations may touch an external ledger"
        row["risk_assumptions"] = ["The ledger runs outside the transaction"]
        row["risks"]["dependency_boundary"] = "high"
        row["methods"].transform_values! { "passed" }
        row["candidate_status"] = "approved"
        row["supplemental_review"] = { "selection" => "passed", "recommendations" => {} }
      end
      path = File.join(dir, "baseline.json")
      File.write(path, JSON.generate(baseline))
      digest = Digest::SHA256.file(path).hexdigest
      run = lambda do |output, baseline_path = path, baseline_digest = digest|
        Open3.capture3(RbConfig.ruby, CLI, "inspect-specs", app, output,
                       "--risk-baseline", baseline_path, baseline_digest, chdir: dir)
      end
      out, error, code = run.call("second")
      assert_equal 1, code.exitstatus, error
      assert_equal digest, JSON.parse(out).fetch("risk_baseline_sha256")
      registry = JSON.parse(File.read(File.join(dir, "second/registry.json")))
      assert_equal digest, registry.fetch("risk_baseline_sha256")
      row = registry.fetch("properties").first
      assert_equal "descriptive_unapproved", row.fetch("candidate_status")
      assert_equal ["not_run"], row.fetch("methods").values.uniq
      assert_equal "pending", row.fetch("risk_review")
      assert_equal baseline["properties"][0]["risk_reason"], row.fetch("risk_reason")
      plan = JSON.parse(File.read(File.join(dir, "second/stages/verification-plan.json")))
      assert_equal "pending_approval", plan.fetch("approval_status")
      assert_equal 1, plan.dig("plan", "ci", "strict_exit_code")
      assert plan.dig("plan", "properties").all? { |p| p.fetch("required_methods").include?("contract_test") }
      review = JSON.parse(File.binread(File.join(dir, "second/review.json")))
      assert_equal digest, review.fetch("risk_baseline_sha256")
      item = review.fetch("expectations").find { |entry| entry["id"] == row["id"] }.fetch("verification")
      assert_equal row.fetch("risk_assumptions"), item.fetch("risk_assumptions")
      assert_equal row.fetch("risk_reason"), item.fetch("risk_reason")
      supplemental = item.fetch("supplemental_review")
      assert_equal "proposed", supplemental.fetch("selection")
      fuzzing = supplemental.fetch("recommendations").fetch("fuzzing")
      assert_includes fuzzing.fetch("triggers"), "dependency_boundary"
      assert_equal "not_run", fuzzing.fetch("execution")
      assert_equal ["dependency_boundary"], item.fetch("method_reasons").fetch("contract_test")
      assert_includes item.fetch("missing_or_incomplete"), "contract_test"
      assert_equal "pending", item.fetch("risk_review")

      workflow_workspace = File.join(dir, "baseline-workflow")
      workflow_args = [RbConfig.ruby, CLI, "workflow", "run", "--root", app,
                       "--workspace", workflow_workspace, "--through", "verification-plan",
                       "--property-registry", File.join(dir, "second/registry.json")]
      _, no_registry_error, no_registry_status = Open3.capture3(
        RbConfig.ruby, CLI, "workflow", "run", "--root", app,
        "--workspace", File.join(dir, "no-registry-workflow"), "--through", "verification-plan",
        "--risk-baseline", path, "--risk-baseline-sha256", digest, chdir: dir
      )
      assert_equal 2, no_registry_status.exitstatus, no_registry_error
      assert_includes no_registry_error, "requires --property-registry"

      workflow_out, workflow_err, workflow_status = Open3.capture3(
        *workflow_args, "--risk-baseline", path, "--risk-baseline-sha256", digest, chdir: dir
      )
      assert_equal 3, workflow_status.exitstatus, "#{workflow_err} #{workflow_out[0, 300]}"
      workflow_plan = JSON.parse(File.read(File.join(workflow_workspace, "stages/verification-plan.json")))
      workflow_property = workflow_plan.dig("plan", "properties").find { |entry| entry["id"] == row["id"] }
      assert_includes workflow_property.fetch("required_methods"), "contract_test"

      # A resumed workflow must not reuse the completed plan after its pinned
      # input files change, even when the resume command omits those options.
      original_registry_bytes = File.binread(File.join(dir, "second/registry.json"))
      changed_registry = JSON.parse(original_registry_bytes)
      changed_registry.fetch("properties").find { |entry| entry["id"] == row["id"] }
                      .fetch("risks")["dependency_boundary"] = "low"
      File.write(File.join(dir, "second/registry.json"), JSON.generate(changed_registry))
      _, changed_registry_resume_error, changed_registry_resume_status = Open3.capture3(
        RbConfig.ruby, CLI, "workflow", "run", "--root", app,
        "--workspace", workflow_workspace, "--through", "verification-plan", chdir: dir
      )
      assert_equal 2, changed_registry_resume_status.exitstatus, changed_registry_resume_error
      assert_includes changed_registry_resume_error, "property registry"
      File.binwrite(File.join(dir, "second/registry.json"), original_registry_bytes)

      original_baseline_bytes = File.binread(path)
      File.binwrite(path, original_baseline_bytes + " ")
      _, changed_baseline_resume_error, changed_baseline_resume_status = Open3.capture3(
        RbConfig.ruby, CLI, "workflow", "run", "--root", app,
        "--workspace", workflow_workspace, "--through", "verification-plan", chdir: dir
      )
      assert_equal 2, changed_baseline_resume_status.exitstatus, changed_baseline_resume_error
      assert_includes changed_baseline_resume_error, "risk baseline"
      File.binwrite(path, original_baseline_bytes)

      unchanged_resume_out, unchanged_resume_error, unchanged_resume_status = Open3.capture3(
        RbConfig.ruby, CLI, "workflow", "run", "--root", app,
        "--workspace", workflow_workspace, "--through", "verification-plan", chdir: dir
      )
      assert_equal 3, unchanged_resume_status.exitstatus,
                   "#{unchanged_resume_error} #{unchanged_resume_out[0, 300]}"
      assert_empty unchanged_resume_error

      _, missing_baseline_error, missing_baseline_status = Open3.capture3(*workflow_args, chdir: dir)
      assert_equal 2, missing_baseline_status.exitstatus, missing_baseline_error
      assert_includes missing_baseline_error, "requires --risk-baseline"

      mutated_registry = JSON.parse(JSON.generate(registry))
      mutated_registry.fetch("properties").find { |entry| entry["id"] == row["id"] }
                      .fetch("risks")["dependency_boundary"] = "low"
      mutated_registry_path = File.join(dir, "mutated-baseline-registry.json")
      File.write(mutated_registry_path, JSON.generate(mutated_registry))
      mutated_args = workflow_args.dup
      mutated_args[-1] = mutated_registry_path
      _, changed_risk_error, changed_risk_status = Open3.capture3(
        *mutated_args, "--risk-baseline", path, "--risk-baseline-sha256", digest, chdir: dir
      )
      assert_equal 2, changed_risk_status.exitstatus, changed_risk_error
      assert_includes changed_risk_error, "changed risk baseline obligations"

      unbound_registry = JSON.parse(JSON.generate(registry))
      unbound_registry.delete("risk_baseline_sha256")
      unbound_registry_path = File.join(dir, "unbound-baseline-registry.json")
      File.write(unbound_registry_path, JSON.generate(unbound_registry))
      unbound_args = workflow_args.dup
      unbound_args[-1] = unbound_registry_path
      _, unbound_error, unbound_status = Open3.capture3(
        *unbound_args, "--risk-baseline", path, "--risk-baseline-sha256", digest, chdir: dir
      )
      assert_equal 2, unbound_status.exitstatus, unbound_error
      assert_includes unbound_error, "requires a property registry with risk_baseline_sha256"

      altered = JSON.parse(JSON.generate(baseline))
      altered.fetch("properties").first["id"] = "invented-expectation"
      altered_path = File.join(dir, "altered.json")
      File.write(altered_path, JSON.generate(altered))
      _, altered_error, altered_status = run.call("altered", altered_path, Digest::SHA256.file(altered_path).hexdigest)
      assert_equal 2, altered_status.exitstatus, altered_error
      assert_includes altered_error, "missing risk baseline property"

      File.write(path, JSON.generate(baseline) + "\n")
      _, error, code = run.call("stale")
      assert_equal 2, code.exitstatus
      assert_includes error, "digest"
      refute File.exist?(File.join(dir, "stale"))
    end
  end

  def test_expectation_registry_scope_rejects_approved_candidates_and_empty_expectations
    require_relative "../lib/rails_formal/workflow"
    runner = RailsFormal::Workflow::Runner.allocate
    registry = { "properties" => [] }
    descriptive = { "candidates" => [] }
    approved = [{ "candidate_status" => "approved_normative" }]
    error = assert_raises(RailsFormal::Workflow::InvalidInput) do
      runner.send(:check_expectation_risk_registry!, registry, descriptive, approved)
    end
    assert_includes error.message, "cannot replace approved workflow candidates"

    error = assert_raises(RailsFormal::Workflow::InvalidInput) do
      runner.send(:check_expectation_risk_registry!, registry, descriptive, [])
    end
    assert_includes error.message, "requires extracted test expectations"

    evidence = { "evidence" => [{ "id" => "known-expectation", "class" => "test_expectation" }] }
    runner.define_singleton_method(:evidence_document) { evidence }
    registry = { "properties" => [{ "id" => "invented-expectation" }] }
    error = assert_raises(RailsFormal::Workflow::InvalidInput) do
      runner.send(:check_expectation_risk_registry!, registry, descriptive, [])
    end
    assert_includes error.message, "unknown expectation ids"

    error = assert_raises(RailsFormal::Workflow::InvalidInput) do
      runner.send(:check_risk_baseline_scope!, { "kind" => "rails_formal_property_registry" },
                  { path: "baseline.json", digest: "a" * 64 })
    end
    assert_includes error.message, "only applies to extracted_test_expectations"
  end

  def test_expectation_registry_rejects_source_without_content_digest
    require_relative "../lib/rails_formal/workflow"
    source = { "path" => "test/gem_spec_review_test.rb" }
    row = { "id" => "known-expectation", "class" => "test_expectation", "kind" => "test_expectation",
            "source" => source, "statement" => "a neutral assertion", "data" => {} }
    runner = RailsFormal::Workflow::Runner.allocate
    runner.instance_variable_set(:@root, File.expand_path("..", __dir__))
    runner.define_singleton_method(:evidence_document) { { "evidence" => [row] } }
    property = { "id" => row.fetch("id"), "source" => source, "description" => row.fetch("statement"),
                 "semantic_status" => "unknown", "scenario_ids" => [], "risk_terms" => {},
                 "candidate_status" => "descriptive_unapproved", "risks" => { "crud" => "low" } }
    error = assert_raises(RailsFormal::Workflow::InvalidInput) do
      runner.send(:check_expectation_risk_registry!, { "properties" => [property] }, { "candidates" => [] }, [])
    end
    assert_includes error.message, "source is missing, stale, or unbound"
  end

  def test_same_commit_implementation_changes_invalidate_review_even_outside_extracted_categories
    Dir.mktmpdir do |dir|
      app = File.join(dir, "consumer")
      FileUtils.cp_r(SAMPLE, app)
      assert system("git", "init", "-q", app)
      assert system("git", "add", ".", chdir: app, err: File::NULL)
      assert system("git", "-c", "user.name=Fixture", "-c", "user.email=test@example.invalid",
                    "commit", "--no-gpg-sign", "-qm", "original", chdir: app)
      _, err, status = Open3.capture3(RbConfig.ruby, CLI, "inspect-specs", app, "initial", chdir: dir)
      assert_equal 1, status.exitstatus, err
      baseline = JSON.parse(File.read(File.join(dir, "initial/registry.json")))
      baseline.fetch("properties").each do |row|
        row["risk_reason"] = "Review tenant access"
        row["risk_assumptions"] = []
      end
      reviewed = File.join(dir, "reviewed.json")
      File.binwrite(reviewed, JSON.generate(baseline))
      digest = Digest::SHA256.file(reviewed).hexdigest
      failures = []
      %w[app/policies/approval_policy.rb app/verified/approval_authorization.rb].each_with_index do |path, i|
        file = File.join(app, path)
        original = File.binread(file)
        changed = original.sub("actor.tenant_key == request.tenant_key", "actor.tenant_key != request.tenant_key")
        refute_equal original, changed
        File.binwrite(file, changed)
        _, err, status = Open3.capture3(RbConfig.ruby, CLI, "inspect-specs", app, "changed#{i}",
                                        "--risk-baseline", reviewed, digest, chdir: dir)
        File.binwrite(file, original)
        failures << [path, status.exitstatus, err] unless status.exitstatus == 2 && err.include?("risk baseline inputs")
      end
      assert_empty failures
      2.times { |i| refute File.exist?(File.join(dir, "changed#{i}", "registry.json")) }
    end
  end

  def test_missing_lowered_unknown_or_stale_risk_declarations_are_rejected
    require File.expand_path("../lib/rails_formal/spec_review", File.dirname(CLI))
    review = RailsFormal::SpecReview
    row = { "id" => "test", "source" => { "path" => "test/retry_test.rb", "sha256" => "a" * 64 },
            "statement" => "assert_equal balance, TenantPolicy.transition(transaction)",
            "semantic_status" => "unknown" }
    registry = review.registry([row], { "candidates" => [], "commit" => "v1", "evidence_sha256" => "b" * 64 })
    registry["risk_inputs_sha256"] = "d" * 64
    expected = %w[approval authorization computation crud isolation synchronization]
    assert_equal expected, registry.dig("properties", 0, "risks").keys.sort
    mutations = [
      ->(doc, _) { doc["commit"] = "other" },
      ->(doc, _) { doc.delete("risk_inputs_sha256") },
      ->(doc, _) { doc["evidence_sha256"] = "e" * 64 },
      ->(doc, _) { doc["properties"].clear },
      ->(doc, prop) { doc["properties"] << prop.dup },
      ->(doc, prop) { doc["properties"] << prop.merge("id" => "other") },
      ->(_, prop) { prop["source"]["sha256"] = "c" * 64 },
      ->(_, prop) { prop["description"] = "other" },
      ->(_, prop) { prop["risks"].delete("isolation") },
      ->(_, prop) { prop["risks"]["authorization"] = "low" },
      ->(_, prop) { prop["risks"]["crud"] = "unknown" },
      ->(_, prop) { prop["risks"]["unrecognized"] = "high" },
      ->(_, prop) { prop["risk_reason"] = " " },
      ->(_, prop) { prop.delete("risk_assumptions") }
    ]
    mutations.each_with_index do |mutate, index|
      doc = JSON.parse(JSON.generate(registry))
      prop = doc.fetch("properties").first
      prop.merge!("risk_reason" => "Tenant authorization", "risk_assumptions" => [])
      mutate.call(doc, prop)
      assert_raises(ArgumentError, "mutation #{index}") do
        review.apply_baseline(JSON.parse(JSON.generate(registry)), doc, "f" * 64)
      end
    end
    Dir.mktmpdir do |dir|
      file = File.join(dir, "duplicate.json")
      raw = JSON.generate(registry).sub('"crud":"high"', '"crud":"low","crud":"high"')
      assert_includes raw, '"crud":"low","crud":"high"'
      File.binwrite(file, raw)
      assert_raises(ArgumentError, JSON::ParserError) { review.load_baseline(file, Digest::SHA256.hexdigest(raw)) }
    end
  end

  def snapshot(root)
    Dir.glob("**/*", base: root).sort.filter_map do |path|
      file = File.join(root, path)
      [path, Digest::SHA256.file(file).hexdigest] if File.file?(file)
    end
  end

  private

  def with_replaced_singleton_method(receiver, name, implementation)
    original = receiver.method(name)
    receiver.define_singleton_method(name, implementation)
    yield
  ensure
    receiver.define_singleton_method(name, original)
  end
end
