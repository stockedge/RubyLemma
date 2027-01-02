# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/neutral_rails_demo"
require_relative "../lib/rails_formal/validation"

class NeutralRailsDemoTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  TOOL = File.join(ROOT, "tools", "rails_demo.rb")
  PARENT_TOOL = File.join(ROOT, "tools", "rails_formal.rb")
  CONSUMER = File.join(ROOT, "test", "fixtures", "rails_demo", "neutral_rails_consumer")
  EXPECTATIONS = File.join(ROOT, "rails_formal", "assurance", "neutral_rails_demo_expectations.json")
  SCHEMA = File.join(ROOT, "rails_formal", "schemas", "neutral-rails-demo.schema.json")
  D = RailsFormal::NeutralRailsDemo

  def setup
    @temp_dirs = []
  end

  def teardown
    @temp_dirs.reverse_each do |dir|
      FileUtils.rm_rf(dir) if File.exist?(dir)
    end
  end

  def with_temp_dir(prefix = "rf01-demo")
    dir = Dir.mktmpdir(prefix)
    @temp_dirs << dir
    yield dir
  end

  def copy_consumer(parent)
    destination = File.join(parent, "consumer")
    FileUtils.cp_r(CONSUMER, destination)
    destination
  end

  def run_cli(*args, tool: TOOL)
    Open3.capture3(RbConfig.ruby, tool, *args, chdir: ROOT)
  end

  def write(path, content)
    FileUtils.mkdir_p(File.dirname(path))
    File.write(path, content)
    path
  end

  def json(path)
    JSON.parse(File.binread(path))
  end

  def assert_digest(artifact, base)
    path = File.join(base, artifact.fetch("path"))
    assert File.file?(path), "missing artifact #{artifact['path']}"
    assert_equal artifact.fetch("sha256"), Digest::SHA256.file(path).hexdigest, artifact.fetch("path")
  end

  def test_help_forbidden_options_invalid_inputs_and_workspace_boundary
    stdout, stderr, status = run_cli("--help")
    assert_equal 0, status.exitstatus, stderr
    assert_includes stdout, "Issue #198 W-RF01.3, RF01.C2"
    assert_includes stdout, "--allow-execution"
    assert_includes stdout, "network denied by default"
    assert_includes stdout, "1 failed/counterexample"
    assert_includes stdout, "3 policy/blocked"
    assert_includes stdout, "124 timeout"

    stdout, stderr, status = run_cli("demo", "--help", tool: PARENT_TOOL)
    assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
    assert_includes stdout, "Neutral Rails demonstration"

    with_temp_dir do |parent|
      consumer = copy_consumer(parent)
      workspace = File.join(parent, "workspace")
      %w[--llm --send-to-llm --provider --model --production --connect --database-url --execute].each do |flag|
        args = ["--workspace", workspace, flag]
        args << "openai" if %w[--provider --model].include?(flag)
        args << "http://127.0.0.1:9" if %w[--connect --database-url].include?(flag)
        stdout, stderr, status = run_cli(*args, "--consumer", consumer)
        assert_equal 3, status.exitstatus, "#{flag}: #{stderr}"
        assert_empty stdout
        assert_includes stderr, "rejected"
        assert_includes stderr, "forbidden_option"
        refute File.exist?(File.join(workspace, "runs")), "#{flag} must not execute target code"
      end

      _out, stderr, status = run_cli("--allow-execution")
      assert_equal 2, status.exitstatus
      assert_includes stderr, "--workspace DIR is required"

      stdout, stderr, status = run_cli("--workspace", workspace, "--consumer", consumer, "--timeout", "0")
      assert_equal 2, status.exitstatus
      assert_includes stderr, "timeout must be a positive integer"
      assert_empty stdout

      stdout, stderr, status = run_cli("--workspace", workspace, "--consumer", consumer, "--format", "xml")
      assert_equal 2, status.exitstatus
      assert_includes stderr, "unknown format"
      assert_empty stdout

      _out, stderr, status = run_cli("--workspace", workspace, "--consumer", consumer, "--allow-execution",
                                     "--select", "no-such-path")
      assert_equal 2, status.exitstatus
      assert_includes stderr, "unknown --select"
      refute File.exist?(File.join(workspace, "runs"))

      inside = File.join(consumer, "workflow-workspace")
      stdout, stderr, status = run_cli("--workspace", inside, "--consumer", consumer, "--allow-execution")
      assert_equal 3, status.exitstatus, "#{stdout}\n#{stderr}"
      assert_includes stderr, "workspace must be outside every scanned checkout"
      refute File.exist?(File.join(inside, "report.json"))
    end
  end

  def test_workspace_alias_cannot_create_nested_directories_in_a_target
    with_temp_dir do |dir|
      consumer = copy_consumer(dir)
      link = File.join(dir, "alias")
      if Gem.win_platform?
        # A junction exercises realpath resolution without the symlink privilege.
        env = { "RF_ALIAS" => link, "RF_TARGET" => consumer }
        command = "New-Item -ItemType Junction -Path $env:RF_ALIAS -Target $env:RF_TARGET -ErrorAction Stop"
        _, stderr, status = Open3.capture3(env, "powershell.exe", "-NoProfile", "-NonInteractive", "-Command", command)
        assert status.success?, stderr
      else
        File.symlink(consumer, link)
      end
      assert File.identical?(link, consumer)
      assert_raises(D::PolicyViolation) do
        D::Runner.new(roots: { "neutral_consumer" => consumer }, workspace: File.join(link, "new", "run"))
      end
      refute File.exist?(File.join(consumer, "new"))
    end
  end

  def test_neutral_rails_demo_runs_both_targets_with_spec_map_spans_and_artifacts
    schema = json(SCHEMA)
    assert_equal 1, schema.dig("properties", "schema_version", "const")
    assert_equal D::KIND, schema.dig("properties", "kind", "const")
    assert_equal "not_proved", schema.dig("properties", "proof_status", "const")

    expectations = json(EXPECTATIONS)
    assert_equal 1, expectations.fetch("schema_version")
    assert_operator expectations.dig("targets", "rails_example", "paths").length, :>=, 6
    assert_operator expectations.dig("targets", "neutral_consumer", "paths").length, :>=, 6

    rails_before = D.tree_state(File.join(ROOT, "rails_example"))
    consumer_before = D.tree_state(CONSUMER)

    with_temp_dir do |workspace|
      stdout, stderr, status = run_cli("--workspace", workspace, "--allow-execution",
                                       "--format", "json", "--timeout", "60")
      assert_equal 0, status.exitstatus, "#{stdout[0, 2000]}\n#{stderr}"
      report = JSON.parse(stdout)
      report_file = json(File.join(workspace, "report.json"))
      assert_equal report, report_file
      RailsFormal::Validation.neutral_rails_demo!(report)

      assert_equal "passed", report.fetch("status")
      assert_equal "not_proved", report.fetch("proof_status")
      assert_equal [], report.fetch("proved_specifications")
      assert_equal true, report.fetch("explicit_execution_allow")
      assert_equal "#198", report.fetch("issue")
      assert_equal "W-RF01.3", report.fetch("task")
      assert_equal "RF01.C2", report.fetch("feature")
      assert_equal Digest::SHA256.file(EXPECTATIONS).hexdigest, report.dig("expectations", "sha256")
      assert_equal %w[rails_example neutral_consumer].sort, report.fetch("targets").keys.sort

      expected_roots = { "rails_example" => File.join(ROOT, "rails_example"), "neutral_consumer" => CONSUMER }
      report.fetch("targets").each do |kind, target|
        expected_paths = expectations.dig("targets", kind, "paths")
        assert_operator target.fetch("path_count"), :>=, 6, kind
        assert_equal expected_paths.length, target.fetch("path_count"), kind
        assert_equal target.fetch("path_count"), target.fetch("matched_path_count"), kind
        assert_equal "passed", target.fetch("status"), kind
        assert_equal "passed", target.dig("execution", "status"), kind
        assert_equal true, target.dig("execution", "explicit_execution_allow"), kind

        isolation = target.dig("execution", "isolation")
        assert_equal "temporary_checkout_copy", isolation.fetch("mode")
        assert_equal true, isolation.fetch("isolated_copy")
        assert_equal true, isolation.fetch("target_checkout_read_only")
        assert_equal false, isolation.fetch("original_checkout_modified")
        assert_equal "denied_by_default", isolation.fetch("network")
        assert_equal true, isolation.dig("network_probe", "blocked")
        assert_equal false, isolation.fetch("inherited_secret_environment")
        database_path = File.join(workspace, isolation.fetch("database_path"))
        assert File.file?(database_path), "#{kind}: isolated database file missing"

        assert_digest(target.dig("artifacts", "observations"), workspace)
        assert_equal target.fetch("path_count"), target.fetch("paths").length
        categories = target.fetch("paths").map { |path| path.fetch("category") }.uniq.sort
        assert_equal %w[allow deny exception side_effect], categories, kind

        target.fetch("paths").each do |path|
          assert_equal true, path.fetch("matches_expected"), "#{kind}/#{path['id']}: #{path['mismatches']}"
          assert_empty path.fetch("mismatches")
          assert_nil path["counterexample"]
          assert_kind_of Hash, path.fetch("expected")
          assert_kind_of Hash, path.fetch("observed")
          assert_equal false, path.dig("observed", "network_attempted"), path.fetch("id")
          refute_empty path.fetch("source_spans")
          approval_conditions = {
            "consumer_cross_tenant_approve_deny" => "actor.tenant_key == request.tenant_key",
            "consumer_self_approve_deny" => 'actor.role == "manager"'
          }
          if (condition = approval_conditions[path.fetch("id")])
            assert path.fetch("source_spans").any? { |span|
              span.fetch("path") == "app/verified/approval_authorization.rb" &&
                span.fetch("line_text").include?(condition)
            }, "approval evidence must point to the approval predicate for #{path.fetch('id')}"
          end
          path.fetch("source_spans").each do |span|
            assert_equal "resolved", span.fetch("status"), "#{kind}/#{path['id']}/#{span['symbol']}"
            file = File.join(expected_roots.fetch(kind), span.fetch("path"))
            assert File.file?(file), "#{kind}: missing span file #{span['path']}"
            assert_equal Digest::SHA256.file(file).hexdigest, span.fetch("sha256")
            lines = File.binread(file).force_encoding("UTF-8").lines
            assert_operator span.fetch("start_line"), :>=, 1
            assert_operator span.fetch("end_line"), :>=, span.fetch("start_line")
            assert_equal lines.fetch(span.fetch("start_line") - 1).chomp.strip, span.fetch("line_text")
          end
          assert_equal report.dig("spec_map", "unverified_requirements"),
                       path.dig("spec_map_binding", "unverified_requirements")
          assert_equal "not_proved", path.dig("spec_map_binding", "proof_status")
        end
      end

      rails_paths = report.dig("targets", "rails_example", "paths").to_h { |path| [path["id"], path] }
      consumer_paths = report.dig("targets", "neutral_consumer", "paths").to_h { |path| [path["id"], path] }

      assert_equal 200, rails_paths.dig("rails_example_balance_authorized", "observed", "http_status")
      assert_equal 5, rails_paths.dig("rails_example_balance_authorized", "observed", "body", "remaining_days")
      assert_equal 201, rails_paths.dig("rails_example_create_pending_side_effect", "observed", "http_status")
      assert_equal 1, rails_paths.dig("rails_example_create_pending_side_effect", "observed", "db_delta", "leave_requests", "inserted")
      assert_equal 15, rails_paths.dig("rails_example_create_pending_side_effect", "observed", "state", "employees")
                           .find { |row| row["id"] == 2 }.fetch("leave_used")
      assert_equal "ApplicationController::BadInputError",
                   rails_paths.dig("rails_example_invalid_days_exception", "observed", "rescued_exception_class")
      assert_equal 400, rails_paths.dig("rails_example_invalid_days_exception", "observed", "http_status")
      assert_equal 404, rails_paths.dig("rails_example_approve_cross_department_denied", "observed", "http_status")
      assert_equal 18, rails_paths.dig("rails_example_approve_side_effect", "observed", "state", "employees")
                           .find { |row| row["id"] == 2 }.fetch("leave_used")

      assert_equal 201, consumer_paths.dig("consumer_create_allow", "observed", "http_status")
      assert_equal ["transaction_begin", "insert:approval_requests", "insert:audit_events", "transaction_commit"],
                   consumer_paths.dig("consumer_create_allow", "observed", "effects")
      assert_equal 403, consumer_paths.dig("consumer_cross_tenant_approve_deny", "observed", "http_status")
      assert_equal 403, consumer_paths.dig("consumer_self_approve_deny", "observed", "http_status")
      assert_equal 200, consumer_paths.dig("consumer_approve_side_effect", "observed", "http_status")
      assert_equal 1, consumer_paths.dig("consumer_approve_side_effect", "observed", "db_delta", "approval_requests", "updated")
      assert_equal true, consumer_paths.dig("consumer_approve_replay_no_duplicate", "observed", "body", "replayed")
      assert_equal({}, consumer_paths.dig("consumer_approve_replay_no_duplicate", "observed", "db_delta"))
      assert_equal 1, consumer_paths.dig("consumer_sync_side_effect", "observed", "db_delta", "sync_records", "inserted")
      assert_includes consumer_paths.dig("consumer_sync_side_effect", "observed", "effects"), "insert:sync_records"
      assert_equal true, consumer_paths.dig("consumer_sync_replay_no_duplicate", "observed", "body", "replayed")
      assert_equal 409, consumer_paths.dig("consumer_sync_unapproved_exception", "observed", "http_status")
      assert_equal "SyncService::NotApprovedError",
                   consumer_paths.dig("consumer_sync_unapproved_exception", "observed", "rescued_exception_class")
      assert_equal 400, consumer_paths.dig("consumer_invalid_amount_exception", "observed", "http_status")
      assert_equal "ArgumentError",
                   consumer_paths.dig("consumer_invalid_amount_exception", "observed", "rescued_exception_class")
      assert_equal "tenant_b", consumer_paths.dig("consumer_tenant_b_create_allow", "observed", "body", "tenant_key")

      spec_map = report.fetch("spec_map")
      assert_equal "complete", spec_map.fetch("status")
      assert_equal "rails_formal_specification_map", spec_map.dig("map", "kind")
      assert_includes spec_map.fetch("unverified_requirements"), "invariant:within_balance"
      assert_operator spec_map.fetch("unverified_count"), :>, 0
      assert_equal spec_map.fetch("unverified_count"), spec_map.fetch("unverified_requirements").length
      refute_empty spec_map.fetch("unknowns")
      assert_includes spec_map.fetch("unknowns").map { |row| row["id"] }, "boundary:reference_spec_map_only"
      assert_equal Digest::SHA256.file(File.join(workspace, "spec_map.json")).hexdigest,
                   spec_map.fetch("map_sha256")
      assert_digest(spec_map.fetch("markdown_artifact"), workspace)
      refute_empty report.fetch("unknowns")
      assert_operator report.fetch("unknowns").length, :>=, spec_map.fetch("unknowns").length

      assert_equal [], report.fetch("counterexamples")
      counterexamples_path = File.join(workspace, "counterexamples.json")
      assert_equal [], json(counterexamples_path)
      manifest = json(File.join(workspace, "manifest.json"))
      assert_equal D::MANIFEST_KIND, manifest.fetch("kind")
      assert_equal report.dig("expectations", "sha256"), manifest.fetch("expectations_sha256")
      assert_equal Digest::SHA256.file(File.join(workspace, "report.json")).hexdigest,
                   manifest.dig("report", "sha256")
      assert_equal spec_map.fetch("map_sha256"), manifest.dig("spec_map", "sha256")
      assert_equal manifest.fetch("unknown_count"), report.fetch("unknowns").length

      serialized = JSON.generate(report)
      refute_includes serialized, ROOT
      refute_includes serialized, workspace
    end

    assert_equal rails_before, D.tree_state(File.join(ROOT, "rails_example"))
    assert_equal consumer_before, D.tree_state(CONSUMER)
  end

  def test_text_format_displays_expected_observed_and_source_spans
    with_temp_dir do |workspace|
      stdout, stderr, status = run_cli("--workspace", workspace, "--allow-execution",
                                       "--format", "text", "--timeout", "60")
      assert_equal 0, status.exitstatus, "#{stdout[0, 2000]}\n#{stderr}"
      assert_includes stdout, "status: passed"
      assert_includes stdout, "proof_status: not_proved"
      assert_includes stdout, "path: consumer_create_allow category=allow expected="
      assert_includes stdout, "observed={"
      assert_includes stdout, "source_span:"
      assert_includes stdout, "unverified_requirement:"
      assert_includes stdout, "unverified_requirements=13"
      assert_includes stdout, "counterexamples: 0"
      assert_equal 21, stdout.scan(/^  path: /).length
      assert_operator stdout.scan(/^    source_span: /).length, :>=, 21
    end
  end

  def test_explicit_consent_required_insufficient_selection_and_no_target_execution
    with_temp_dir do |parent|
      consumer = copy_consumer(parent)
      trap_marker = File.join(consumer, "executed.marker")
      controller = File.join(consumer, "app/controllers/requests_controller.rb")
      source = File.read(controller)
      File.write(controller, source.sub("class RequestsController < ApplicationController\n",
                                        "class RequestsController < ApplicationController\n  File.write(File.expand_path('executed.marker', Dir.pwd), 'executed')\n"))
      before = D.tree_state(consumer)

      workspace = File.join(parent, "workspace")
      stdout, stderr, status = run_cli("--workspace", workspace, "--consumer", consumer, "--format", "json")
      assert_equal 3, status.exitstatus, stderr
      report = JSON.parse(stdout)
      assert_equal "blocked", report.fetch("status")
      assert_equal "explicit_execution_allow_required", report.fetch("reason")
      assert_equal false, report.fetch("explicit_execution_allow")
      assert_equal "not_proved", report.fetch("proof_status")
      report.fetch("targets").each_value do |target|
        assert_equal "blocked", target.fetch("execution").fetch("status")
        assert_equal false, target.dig("execution", "explicit_execution_allow")
        assert_equal false, target.dig("execution", "target_ruby_executed")
        assert_equal [], target.fetch("paths")
      end
      assert_equal report, json(File.join(workspace, "report.json"))
      assert_equal before, D.tree_state(consumer)
      refute File.exist?(trap_marker)
      assert_empty Dir.glob(File.join(workspace, "runs", "**", "executed.marker"))

      selected_workspace = File.join(parent, "selected-workspace")
      stdout, stderr, status = run_cli("--workspace", selected_workspace, "--consumer", consumer,
                                       "--allow-execution", "--select", "consumer_create_allow")
      assert_equal 3, status.exitstatus, stderr
      selected = JSON.parse(stdout)
      assert_equal "blocked", selected.fetch("status")
      assert_equal "insufficient_selected_paths", selected.fetch("reason")
      assert_equal false, selected.fetch("explicit_execution_allow")
      assert_equal before, D.tree_state(consumer)
      refute File.exist?(trap_marker)
      assert_empty Dir.glob(File.join(selected_workspace, "runs", "**", "executed.marker"))
    end
  end

  def test_installed_neutral_demo_uses_real_rails_and_detects_tenant_drift
    cli = ENV.fetch("RF198_TEST_CLI", File.join(ROOT, "bin/rubylemma"))
    with_temp_dir do |parent|
      run = lambda do |*args|
        Open3.capture3(RbConfig.ruby, cli, "neutral-demo", *args, chdir: parent)
      end
      _, _, refused = run.call("--workspace", "refused")
      assert_equal 3, refused.exitstatus
      consumer = copy_consumer(parent)
      policy = File.join(consumer, "app/verified/approval_authorization.rb")
      File.write(policy, File.read(policy).sub("actor.tenant_key == request.tenant_key", "true"))
      [[], ["--consumer", consumer]].each_with_index do |args, index|
        out, err, status = run.call("--allow-execution", "--workspace", "demo#{index}", *args)
        assert_equal index, status.exitstatus, "#{err} #{out[0, 400]}"
        report = JSON.parse(out)
        target = report.fetch("targets").fetch("neutral_consumer")
        assert_equal "isolated_sqlite", target.dig("execution", "runtime", "database_engine")
        assert target.dig("execution", "runtime", "network_probe", "blocked")
        assert_equal 11, target.fetch("paths").size
        assert_equal "complete", report.dig("spec_map", "status")
        target.fetch("paths").each do |path|
          assert_equal "not_proved", path.dig("spec_map_binding", "proof_status")
          refute_empty path.dig("spec_map_binding", "unresolved_unknown_ids")
          assert path.fetch("source_spans").all? { |span| span["status"] == "resolved" } if index.zero?
        end
        denial = target.fetch("paths").find { |p| p["id"] == "consumer_cross_tenant_approve_deny" }
        assert_equal 403, denial.dig("expected", "http_status")
        assert_equal [403, 200][index], denial.dig("observed", "http_status")
        if index.zero?
          assert_equal({}, denial.fetch("observed").fetch("db_delta"))
        else
          assert_equal 1, denial.dig("observed", "db_delta", "audit_events", "inserted")
        end
      end
    end
  end

  def test_real_rails_links_sqlite_observations_to_map_and_detects_cross_tenant_write
    with_temp_dir do |parent|
      consumer = copy_consumer(parent)
      policy = File.join(consumer, "app/verified/approval_authorization.rb")
      %w[original mutated].each do |variant|
        if variant == "mutated"
          File.write(policy, File.read(policy).sub("actor.tenant_key == request.tenant_key", "true"))
        end
        before = D.tree_state(consumer)
        workspace = File.join(parent, variant)
        stdout, stderr, status = run_cli("--workspace", workspace, "--consumer", consumer,
                                         "--allow-execution", "--real-rails")
        assert_equal variant == "original" ? 0 : 1, status.exitstatus, "#{stderr} #{stdout[0, 500]}"
        assert_equal before, D.tree_state(consumer)
        report = JSON.parse(stdout)
        target = report.fetch("targets").fetch("neutral_consumer")
        runtime = target.dig("execution", "runtime")
        assert_equal "isolated_sqlite", runtime.fetch("database_engine")
        assert_match(/\A8\./, runtime.fetch("rails_version"))
        assert runtime.dig("network_probe", "blocked")
        assert_equal 0, runtime.fetch("network_attempts_after_probe")
        artifact = target.dig("artifacts", "observations")
        file = File.join(workspace, artifact.fetch("path"))
        assert_equal Digest::SHA256.file(file).hexdigest, artifact.fetch("sha256")
        observations = json(file).fetch("paths").to_h { |row| [row.fetch("path_id"), row] }
        assert_equal 11, target.fetch("paths").length
        target.fetch("paths").each do |path|
          assert_equal observations.fetch(path.fetch("id")), path.fetch("observed")
          assert_equal report.dig("spec_map", "map_sha256"), path.dig("spec_map_binding", "spec_map_sha256")
          assert_equal "not_proved", path.dig("spec_map_binding", "proof_status")
          refute_empty path.dig("spec_map_binding", "unresolved_unknown_ids")
          missing = path.fetch("source_spans").reject { |span| span["status"] == "resolved" }
          if variant == "mutated" && path["id"] == "consumer_cross_tenant_approve_deny"
            assert_equal [["tenant isolation condition", "pattern_not_found"]],
                         missing.map { |span| span.values_at("symbol", "reason") }
          else
            assert_empty missing
          end
        end
        if variant == "original"
          assert_equal "passed", report.fetch("status")
          assert_empty report.fetch("counterexamples")
        else
          assert_equal "counterexample_found", report.fetch("status")
          row = target.fetch("paths").find { |path| path["id"] == "consumer_cross_tenant_approve_deny" }
          assert_equal 403, row.dig("expected", "http_status")
          assert_equal 200, row.dig("observed", "http_status")
          assert_equal 1, row.dig("observed", "db_delta", "audit_events", "inserted")
          assert_includes row.fetch("source_spans").map { |span| span["sha256"] }, Digest::SHA256.file(policy).hexdigest
          assert_equal report.fetch("counterexamples"), json(File.join(workspace, "counterexamples.json"))
          assert_includes report.fetch("counterexamples").map { |item| item["path_id"] }, row.fetch("id")
        end
      end
    end
  end

  def test_mutated_consumer_yields_counterexample_and_does_not_modify_checkout
    with_temp_dir do |parent|
      consumer = copy_consumer(parent)
      policy = File.join(consumer, "app/verified/approval_authorization.rb")
      source = File.read(policy)
      mutated = source.sub('actor.tenant_key == request.tenant_key', "true")
      refute_equal source, mutated, "mutation fixture did not apply"
      File.write(policy, mutated)
      before = D.tree_state(consumer)

      workspace = File.join(parent, "workspace")
      stdout, stderr, status = run_cli("--workspace", workspace, "--consumer", consumer,
                                       "--allow-execution", "--format", "json", "--timeout", "60")
      assert_equal 1, status.exitstatus, "#{stdout[0, 2000]}\n#{stderr}"
      report = JSON.parse(stdout)
      assert_equal "counterexample_found", report.fetch("status")
      assert_equal "not_proved", report.fetch("proof_status")
      assert_equal [], report.fetch("proved_specifications")
      assert_equal "passed", report.dig("targets", "rails_example", "execution", "status")

      target = report.dig("targets", "neutral_consumer")
      assert_equal "passed", target.dig("execution", "status")
      assert_equal false, target.dig("execution", "isolation", "original_checkout_modified")
      bad_path = target.fetch("paths").find { |path| path["id"] == "consumer_cross_tenant_approve_deny" }
      refute_nil bad_path
      assert_equal false, bad_path.fetch("matches_expected")
      assert_equal 200, bad_path.dig("observed", "http_status")
      assert_equal 403, bad_path.dig("expected", "http_status")
      refute_empty bad_path.fetch("mismatches")
      counterexample = bad_path.fetch("counterexample")
      assert_equal "expectation_mismatch", counterexample.fetch("classification")
      assert_equal "consumer_cross_tenant_approve_deny", counterexample.fetch("path_id")
      assert_equal "reproducible", counterexample.dig("replay", "status")
      assert_equal "not_proved", counterexample.fetch("spec_map_proof_status")
      assert_operator counterexample.fetch("mismatches").length, :>=, 1

      refute_empty report.fetch("counterexamples")
      assert_equal report.fetch("counterexamples"), json(File.join(workspace, "counterexamples.json"))
      refute_empty target.dig("paths").find { |path| path["id"] == "consumer_cross_tenant_approve_deny" }
                       .dig("spec_map_binding", "unverified_requirements")
      assert_equal before, D.tree_state(consumer)
    end
  end

  def test_timeout_is_recorded_as_timeout_not_success
    with_temp_dir do |parent|
      consumer = copy_consumer(parent)
      controller = File.join(consumer, "app/controllers/application_controller.rb")
      source = File.read(controller)
      File.write(controller, source.sub("class ApplicationController < ActionController::API\n",
                                        "class ApplicationController < ActionController::API\n  sleep 10\n"))
      before = D.tree_state(consumer)

      workspace = File.join(parent, "workspace")
      stdout, stderr, status = run_cli("--workspace", workspace, "--consumer", consumer,
                                       "--allow-execution", "--format", "json", "--timeout", "2")
      assert_equal 124, status.exitstatus, "#{stdout[0, 2000]}\n#{stderr}"
      report = JSON.parse(stdout)
      assert_equal "timeout", report.fetch("status")
      assert_equal "not_proved", report.fetch("proof_status")
      assert_equal [], report.fetch("proved_specifications")
      target = report.dig("targets", "neutral_consumer")
      assert_equal "timeout", target.fetch("status")
      assert_equal "timeout", target.dig("execution", "status")
      assert_equal true, target.dig("execution", "timed_out")
      assert_equal 124, target.dig("execution", "exit_status")
      assert_equal "execution_timeout", target.dig("execution", "reason")
      assert_equal 0, target.fetch("matched_path_count")
      assert target.fetch("paths").all? { |path| path["matches_expected"] == false }
      refute_empty report.fetch("counterexamples")
      assert_equal before, D.tree_state(consumer)
    end
  end
end
