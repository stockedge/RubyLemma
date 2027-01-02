# frozen_string_literal: true

require "fileutils"
require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "../lib/rails_formal/active_record_rule_replay"
require_relative "../lib/rails_formal/runtime_source_manifest"

class ActiveRecordRuleReplayTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  CLI = File.join(ROOT, "tools", "replay_model_rules.rb")
  EXAMPLE = File.join(ROOT, "rails_example")

  def test_controller_scan_failure_cannot_be_reported_as_complete_coverage
    rails = Module.new
    rails.define_singleton_method(:application) { raise IOError, "route table unavailable" }
    Object.const_set(:Rails, rails)

    result = RailsFormal::ActiveRecordRuleReplay.unrouted_controller_actions

    assert_equal ["<scan_failed:IOError>"], result
    refute_empty result
  ensure
    Object.send(:remove_const, :Rails) if Object.const_defined?(:Rails, false)
  end

  def test_application_callback_coverage_gate_rejects_bounded_or_missing_raw_domains
    gate = RailsFormal::ActiveRecordRuleReplay.method(:callback_probe_domains_exhaustive?)
    transform = { "attribute" => "enabled", "kind" => "default_if_falsey", "value" => true }
    assert gate.call("kind" => "active_record_application_replay", "models" => [{ "callback_transforms" => [] }])
    refute gate.call("callback_transforms" => [transform])
    refute gate.call("callback_transforms" => [transform], "callback_probe_coverage" => [
      { "attribute" => "enabled", "raw_input_domain_exhaustive" => false }
    ])
    assert gate.call(
      "callback_transforms" => [transform],
      "callback_probe_coverage" => [{
        "attribute" => "enabled", "kind" => "default_if_falsey", "raw_input_domain_exhaustive" => false,
        "typed_state_domain_exhaustive" => true, "typed_state_domain" => %w[false true],
        "typed_state_values_observed" => %w[false true]
      }],
      "callback_probes" => [
        { "attribute" => "enabled", "input" => nil, "saved" => true, "rolled_back" => true,
          "callback_transforms_match" => true, "callback_transforms" => { "enabled" => true },
          "predicted_callback_value" => true },
        { "attribute" => "enabled", "input" => false, "saved" => true, "rolled_back" => true,
          "callback_transforms_match" => true, "callback_transforms" => { "enabled" => true },
          "predicted_callback_value" => true },
        { "attribute" => "enabled", "input" => true, "saved" => true, "rolled_back" => true,
          "callback_transforms_match" => true, "callback_transforms" => { "enabled" => true },
          "predicted_callback_value" => true }
      ]
    )
    refute gate.call("runtime_observed_callbacks" => [{ "chain" => "update" }], "callback_transforms" => [])
    refute gate.call("kind" => "active_record_application_replay", "models" => [
      { "callback_transforms" => [] },
      { "callback_transforms" => [transform], "callback_probe_coverage" => [] }
    ])
  end

  def test_callback_coverage_gate_requires_replayed_boolean_state_evidence
    gate = RailsFormal::ActiveRecordRuleReplay.method(:callback_probe_domains_exhaustive?)
    transform = { "attribute" => "enabled", "kind" => "default_if_falsey", "value" => true }
    base = {
      "callback_transforms" => [transform],
      "callback_probe_coverage" => [{
        "attribute" => "enabled", "kind" => "default_if_falsey",
        "raw_input_domain_exhaustive" => false,
        "typed_state_domain_exhaustive" => true,
        "typed_state_domain" => %w[false true],
        "typed_state_values_observed" => %w[false true]
      }],
      "callback_probes" => [
        { "attribute" => "enabled", "input" => nil, "saved" => true, "rolled_back" => true,
          "callback_transforms_match" => true, "callback_transforms" => { "enabled" => true },
          "predicted_callback_value" => true },
        { "attribute" => "enabled", "input" => false, "saved" => true, "rolled_back" => true,
          "callback_transforms_match" => true, "callback_transforms" => { "enabled" => true },
          "predicted_callback_value" => true },
        { "attribute" => "enabled", "input" => true, "saved" => true, "rolled_back" => true,
          "callback_transforms_match" => true, "callback_transforms" => { "enabled" => true },
          "predicted_callback_value" => true }
      ]
    }

    assert gate.call(base)
    false_default = base.merge(
      "callback_transforms" => [transform.merge("value" => false)],
      "callback_probes" => base.fetch("callback_probes").map do |probe|
        next probe if probe.fetch("input") == true

        probe.merge("callback_transforms" => { "enabled" => false }, "predicted_callback_value" => false)
      end
    )
    assert gate.call(false_default)
    refute gate.call(base.merge("callback_probe_coverage" => [
      base.fetch("callback_probe_coverage").first.merge("typed_state_values_observed" => ["true"])
    ]))
    refute gate.call(base.merge("callback_probe_coverage" => base.fetch("callback_probe_coverage") + [
      base.fetch("callback_probe_coverage").first.merge(
        "typed_state_values_observed" => ["false"]
      )
    ]))
    refute gate.call(base.merge("callback_probe_coverage" => [
      base.fetch("callback_probe_coverage").first.merge("typed_state_domain" => ["false"])
    ]))
    refute gate.call(base.merge("callback_probe_coverage" => [
      base.fetch("callback_probe_coverage").first.merge("raw_input_domain_exhaustive" => true,
                                                         "typed_state_domain_exhaustive" => false)
    ]))
    refute gate.call(base.merge("callback_probe_coverage" => [
      base.fetch("callback_probe_coverage").first.merge("kind" => "default_if_nil")
    ]))
    refute gate.call(base.merge("callback_probes" => [
      base.fetch("callback_probes").first.merge("callback_transforms" => { "enabled" => false })
    ]))
    refute gate.call(base.merge("callback_probes" => [
      base.fetch("callback_probes").first.merge("callback_transforms_match" => false)
    ]))
    refute gate.call(base.merge("callback_probes" => base.fetch("callback_probes") + [
      base.fetch("callback_probes").first.merge(
        "callback_transforms" => { "enabled" => false }, "predicted_callback_value" => false
      )
    ]))
    refute gate.call(base.merge("callback_probes" => [base.fetch("callback_probes").first]))
    refute gate.call(base.merge("callback_probes" => base.fetch("callback_probes").drop(1)))
    refute gate.call(base.merge("callback_probes" => [
      base.fetch("callback_probes").first.merge("rolled_back" => false),
      base.fetch("callback_probes").last
    ]))
    refute gate.call(base.merge("callback_probes" => []))
  end

  def test_all_models_discovery_is_incomplete_when_a_callback_is_only_observed_on_finite_updates
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts 'Shipment.after_update { self.label = "touched" }'
      end

      report, code = discover(dir)

      assert_equal 1, code, report.inspect
      assert_equal "incomplete", report.fetch("status"), report.inspect
      assert_equal 1, report.fetch("runtime_observed_callback_models")
      shipment = report.fetch("models").find { |model| model.fetch("model") == "Shipment" }
      refute_empty shipment.fetch("runtime_observed_callbacks")
      assert_equal "matched_on_probes", shipment.fetch("status")
    end
  end

  def test_all_models_discovery_is_incomplete_when_callback_transform_domain_is_not_exhaustive
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts 'Shipment.before_validation { self.label ||= "unlabeled" }'
      end

      report, code = discover(dir)

      assert_equal 1, code, report.inspect
      assert_equal "incomplete", report.fetch("status"), report.inspect
      assert_equal 0, report.fetch("runtime_observed_callback_models")
      assert_equal 1, report.fetch("non_exhaustive_callback_models")
      shipment = report.fetch("models").find { |model| model.fetch("model") == "Shipment" }
      assert_equal "matched_on_probes", shipment.fetch("status")
      assert_equal false, shipment.dig("callback_probe_coverage", 0, "raw_input_domain_exhaustive")
    end
  end


  def run_model(root, name, attrs, allow: true)
    args = [RbConfig.ruby, CLI, "--root", root, "--model", name, "--attributes", JSON.generate(attrs)]
    args << "--allow-execution" if allow
    Open3.capture3(*args)
  end

  def with_app
    Dir.mktmpdir do |dir|
      %w[Gemfile Gemfile.lock].each { |file| FileUtils.cp(File.join(EXAMPLE, file), dir) }
      %w[config db].each { |folder| Dir.mkdir(File.join(dir, folder)) }
      File.write(File.join(dir, "config/environment.rb"), <<~'APP')
        require "active_record"
        ActiveRecord::Base.establish_connection(ENV.fetch("DATABASE_URL"))
        class Shipment < ActiveRecord::Base
          validates :units, numericality: { only_integer: true, greater_than: 2, less_than_or_equal_to: 9 }
          validates :label, presence: true
          validate do
            errors.add(:units, :reserved) if units == 8 && label == "special"
          end
        end
      APP
      File.write(File.join(dir, "db/schema.rb"), <<~'SCHEMA')
        ActiveRecord::Schema.define do
          create_table :shipments do |t|
            t.integer :units, null: false
            t.string :label
            t.boolean :active
          end
        end
      SCHEMA
      yield dir
    end
  end

  def discover(root)
    out, err, status = Open3.capture3(RbConfig.ruby, CLI, "--root", root, "--all-models", "--allow-execution")
    refute_empty out, err
    [JSON.parse(out), status.exitstatus]
  end

  def test_discovers_real_models_and_builds_required_parent_records
    report, code = discover(EXAMPLE)
    assert_equal 0, code, report.inspect
    rows = report.fetch("models").to_h { |row| [row["model"], row] }
    assert_equal %w[EmployeeRecord LeaveAuditRecord LeaveRequestRecord], rows.keys.sort
    assert_equal 3, report.dig("counts", "matched_on_probes")
    request = rows.fetch("LeaveRequestRecord")
    assert_equal ["EmployeeRecord"], request["generated_parents"]
    assert request.fetch("baseline").fetch("saved")
    missing = request.fetch("probes").find { |p| p["attribute"] == "employee_id" && p["input"].nil? }
    assert_equal false, missing.fetch("saved")
    assert_includes missing.dig("errors", "employee"), "blank"
    assert_equal 0, report.fetch("unmapped_tables").size
    manifest = report.dig("runtime_evidence_provenance", "application_source_manifest")
    paths = manifest.map { |row| row.fetch("path") }
    assert_equal paths.sort.uniq, paths
    assert_includes paths, "app/effects/lean_contract.json"
    manifest.each do |entry|
      refute entry.fetch("path").start_with?("/")
      refute_includes entry.fetch("path").split(File::SEPARATOR), ".."
      source = File.binread(File.join(EXAMPLE, entry.fetch("path")))
      assert_equal source.bytesize, entry.fetch("bytes")
      assert_equal Digest::SHA256.hexdigest(source), entry.fetch("sha256")
    end
  end

  def test_runtime_report_binds_application_sources_and_replay_toolchain
    with_app do |dir|
      FileUtils.mkdir_p(File.join(dir, "app/views/shipments"))
      FileUtils.mkdir_p(File.join(dir, "app/assets/javascripts"))
      File.write(File.join(dir, "app/views/shipments/show.html.erb"), "<%= @shipment.label %>\n")
      File.write(File.join(dir, "app/assets/javascripts/shipments.js"), "window.shipments = true;\n")
      File.write(File.join(dir, "db/seed_shipments.csv"), "id,label\n1,parcel\n")
      report, code = discover(dir)
      assert_equal 0, code, report.inspect
      provenance = report.fetch("runtime_evidence_provenance")
      manifest = provenance.fetch("application_source_manifest")
      assert_equal Digest::SHA256.hexdigest(JSON.generate(manifest)), provenance.fetch("application_source_manifest_sha256")
      assert_includes manifest.map { |row| row.fetch("path") }, "config/environment.rb"
      assert_includes manifest.map { |row| row.fetch("path") }, "Gemfile.lock"
      assert_includes manifest.map { |row| row.fetch("path") }, "app/views/shipments/show.html.erb"
      assert_includes manifest.map { |row| row.fetch("path") }, "app/assets/javascripts/shipments.js"
      assert_includes manifest.map { |row| row.fetch("path") }, "db/seed_shipments.csv"
      dependencies = provenance.fetch("runtime_dependency_manifest")
      assert_equal "bound", dependencies.fetch("status")
      assert_operator dependencies.fetch("gems").length, :>, 1
      activerecord = dependencies.fetch("gems").find { |gem| gem.fetch("name") == "activerecord" }
      refute_nil activerecord
      assert_match(/\A[0-9a-f]{64}\z/, activerecord.fetch("runtime_tree_sha256"))
      refute_includes JSON.generate(dependencies), File.expand_path("~")
      gem_spec = Gem::Specification.find_all_by_name("activerecord").find do |spec|
        spec.version.to_s == activerecord.fetch("version") && spec.platform.to_s == activerecord.fetch("platform")
      end
      refute_nil gem_spec
      gem_paths = Dir.glob(["lib/**/*", "ext/**/*", "bin/**/*"], base: gem_spec.full_gem_path)
                     .select { |path| File.file?(File.join(gem_spec.full_gem_path, path)) }.uniq.sort
      gem_entries = gem_paths.map do |path|
        bytes = File.binread(File.join(gem_spec.full_gem_path, path))
        { "path" => path, "sha256" => Digest::SHA256.hexdigest(bytes), "bytes" => bytes.bytesize }
      end
      assert_equal gem_entries.length, activerecord.fetch("file_count")
      assert_equal Digest::SHA256.hexdigest(JSON.generate(gem_entries)), activerecord.fetch("runtime_tree_sha256")
      native = report.fetch("runtime_native_extensions")
      sqlite_extension = native.find do |extension|
        extension.fetch("provider").start_with?("sqlite3-") &&
          extension.fetch("relative_path", "").match?(/sqlite3_native\.(?:bundle|so|dll)\z/)
      end
      refute_nil sqlite_extension
      sqlite_spec = Gem::Specification.find_by_name("sqlite3")
      sqlite_bytes = File.binread(File.join(sqlite_spec.full_gem_path, sqlite_extension.fetch("relative_path")))
      assert_equal sqlite_bytes.bytesize, sqlite_extension.fetch("bytes")
      assert_equal Digest::SHA256.hexdigest(sqlite_bytes), sqlite_extension.fetch("sha256")
      refute_includes JSON.generate(native), File.expand_path("~")
      runtime = report.fetch("runtime_executable")
      assert_equal RUBY_ENGINE, runtime.fetch("engine")
      assert_equal RUBY_VERSION, runtime.fetch("version")
      assert_match(/\A[0-9a-f]{64}\z/, runtime.fetch("sha256"))
      assert_equal File.size(RbConfig.ruby), runtime.fetch("bytes")
      runtime_library = runtime.fetch("libruby")
      library_path = File.join(RbConfig::CONFIG.fetch("libdir"), RbConfig::CONFIG.fetch("LIBRUBY_SO"))
      if File.file?(library_path)
        library_bytes = File.binread(library_path)
        assert_equal "bound", runtime_library.fetch("status")
        assert_equal library_bytes.bytesize, runtime_library.fetch("bytes")
        assert_equal Digest::SHA256.hexdigest(library_bytes), runtime_library.fetch("sha256")
      end
      assert_equal "bound", report.fetch("runtime_native_extension_status")
      embedded_features = native.select { |extension| extension.fetch("status") == "embedded_in_runtime" }
      assert_includes embedded_features.map { |extension| extension.fetch("feature") }, "enumerator.so"
      assert embedded_features.all? do |extension|
        extension.fetch("runtime_executable_sha256") == runtime.fetch("sha256") &&
          extension.fetch("libruby_sha256") == runtime_library.fetch("sha256")
      end
      if RUBY_PLATFORM.include?("darwin")
        assert_equal "partial_content_bound", report.fetch("native_linked_system_libraries_status")
        linked = report.fetch("native_linked_dependencies")
        assert linked.any? { |dependency| dependency.fetch("install_name") == "/usr/lib/libSystem.B.dylib" }
        assert linked.all? { |dependency| dependency.fetch("consumer_sha256").match?(/\A[0-9a-f]{64}\z/) }
        gmp = linked.find { |dependency| dependency.fetch("install_name") == "libgmp.10.dylib" }
        refute_nil gmp
        assert_equal "bound", gmp.fetch("content_status")
        assert_match(/\A[0-9a-f]{64}\z/, gmp.fetch("sha256"))
        refute_includes JSON.generate(linked), File.expand_path("~")
      else
        assert_equal "unsupported_platform", report.fetch("native_linked_system_libraries_status")
      end
      assert_equal true, provenance.fetch("gemfile_lock_present")
      assert_equal "lockfile_bound", provenance.fetch("toolchain_reproducibility")
      %w[replay_tool_sha256 replay_library_sha256 gemfile_lock_sha256].each do |key|
        assert_match(/\A[0-9a-f]{64}\z/, provenance.fetch(key))
      end
      first_digest = provenance.fetch("application_source_manifest_sha256")

      File.open(File.join(dir, "config/environment.rb"), "a") { |file| file.puts "# source revision changed" }
      changed_report, changed_code = discover(dir)
      assert_equal 0, changed_code, changed_report.inspect
      refute_equal first_digest,
                   changed_report.dig("runtime_evidence_provenance", "application_source_manifest_sha256")
    end
  end

  def test_runtime_source_manifest_rejects_source_mutation_during_read
    Dir.mktmpdir do |dir|
      File.write(File.join(dir, "Gemfile"), "source 'https://rubygems.org'\n")
      source = File.join(dir, "config")
      Dir.mkdir(source)
      target = File.join(source, "environment.rb")
      File.write(target, "class Shipment; end\n")
      changed = false

      error = assert_raises(ArgumentError) do
        RailsFormal::RuntimeSourceManifest.build(dir, before_read: lambda do |relative, absolute, _file|
          next unless relative == "config/environment.rb" && !changed

          File.open(absolute, "a") { |file| file.write("# concurrent writer appended distinct bytes\n") }
          changed = true
        end)
      end

      assert changed
      assert_equal "runtime source changed while building manifest: config/environment.rb", error.message
    end
  end

  def test_runtime_replay_report_cli_revalidates_manifest_and_toolchain_without_running_app
    Dir.mktmpdir("replay-report-verify") do |dir|
      FileUtils.mkdir_p(File.join(dir, "config"))
      %w[Gemfile Gemfile.lock].each { |file| FileUtils.cp(File.join(EXAMPLE, file), dir) }
      source_path = File.join(dir, "config", "environment.rb")
      File.write(source_path, "raise 'verification must not execute this file'\n")
      manifest = RailsFormal::RuntimeSourceManifest.build(dir)
      tool = File.expand_path("../tools/replay_model_rules.rb", __dir__)
      library = File.expand_path("../lib/rails_formal/active_record_rule_replay.rb", __dir__)
      report = {
        "kind" => "active_record_application_replay",
        "status" => "matched_on_probes",
        "application_verification" => "incomplete",
        "runtime_evidence_provenance" => {
          "tracked_source_scope" => ["Gemfile", "Gemfile.lock"] + RailsFormal::RuntimeSourceManifest::TRACKED_PATTERNS,
          "application_source_manifest" => manifest,
          "application_source_manifest_sha256" => Digest::SHA256.hexdigest(JSON.generate(manifest)),
          "runtime_dependency_manifest" => RailsFormal::RuntimeSourceManifest.dependency_manifest(dir),
          "replay_tool_sha256" => Digest::SHA256.file(tool).hexdigest,
          "replay_library_sha256" => Digest::SHA256.file(library).hexdigest,
          "gemfile_lock_present" => true,
          "gemfile_lock_sha256" => Digest::SHA256.file(File.join(dir, "Gemfile.lock")).hexdigest,
          "toolchain_reproducibility" => "lockfile_bound"
        }
      }
      report.fetch("runtime_evidence_provenance")["replay_report_payload_sha256"] =
        RailsFormal::RuntimeSourceManifest.report_payload_sha256(report)
      report_path = File.join(dir, "report.json")
      File.write(report_path, JSON.pretty_generate(report))

      out, err, status = Open3.capture3("ruby", File.expand_path("../tools/replay_model_rules.rb", __dir__),
                                       "--root", dir, "--verify-report", report_path)
      assert status.success?, err
      verified = JSON.parse(out)
      assert_equal "provenance_verified", verified.fetch("status")
      assert_equal "source_and_toolchain_provenance_only", verified.fetch("evidence_scope")
      assert_equal "incomplete", verified.fetch("application_verification")

      forged = Marshal.load(Marshal.dump(report))
      forged["status"] = "counterexample"
      File.write(report_path, JSON.pretty_generate(forged))
      out, err, status = Open3.capture3("ruby", File.expand_path("../tools/replay_model_rules.rb", __dir__),
                                       "--root", dir, "--verify-report", report_path)
      refute status.success?
      forged_check = JSON.parse(out)
      assert_equal "provenance_stale", forged_check.fetch("status")
      assert_includes forged_check.fetch("errors"), "replay report payload digest mismatch"

      tampering_cases = [
        ["status", ->(candidate) { candidate["status"] = "counterexample" },
         "replay report status is malformed"],
        ["verification contradiction", ->(candidate) do
          candidate["status"] = "incomplete"
          candidate["application_verification"] = "matched_on_probes"
        end,
         "application verification status contradicts replay status"],
        ["tracked_source_scope", ->(provenance) { provenance["tracked_source_scope"] = ["Gemfile"] },
         "tracked source scope mismatch"],
        ["replay_tool_sha256", ->(provenance) { provenance["replay_tool_sha256"] = "0" * 64 },
         "replay_tool_sha256 mismatch"],
        ["Gemfile.lock", ->(provenance) { provenance["gemfile_lock_sha256"] = "0" * 64 },
         "Gemfile.lock digest mismatch"]
      ]
      tampering_cases.each do |name, mutate, expected_error|
        changed_provenance = Marshal.load(Marshal.dump(report.fetch("runtime_evidence_provenance")))
        tampered = Marshal.load(Marshal.dump(report))
        if name == "status" || name == "verification contradiction"
          mutate.call(tampered)
        else
          mutate.call(changed_provenance)
          tampered["runtime_evidence_provenance"] = changed_provenance
        end
        changed_provenance["replay_report_payload_sha256"] =
          RailsFormal::RuntimeSourceManifest.report_payload_sha256(tampered)
        File.write(report_path, JSON.pretty_generate(tampered))
        out, err, status = Open3.capture3("ruby", File.expand_path("../tools/replay_model_rules.rb", __dir__),
                                         "--root", dir, "--verify-report", report_path)
        refute status.success?, "tampered #{name} was accepted: #{err}"
        result = JSON.parse(out)
        assert_equal "provenance_stale", result.fetch("status"), name
        assert_includes result.fetch("errors"), expected_error
      end

      File.write(source_path, "class Shipment; end\n")
      out, err, status = Open3.capture3("ruby", File.expand_path("../tools/replay_model_rules.rb", __dir__),
                                       "--root", dir, "--verify-report", report_path)
      refute status.success?
      stale = JSON.parse(out)
      assert_equal "provenance_stale", stale.fetch("status")
      assert_includes stale.fetch("errors"), "application source manifest differs from current workspace"
    end
  end

  def test_runtime_source_manifest_rejects_file_addition_or_removal_during_scan
    %i[add remove].each do |mutation|
      Dir.mktmpdir do |dir|
        File.write(File.join(dir, "Gemfile"), "source 'https://rubygems.org'\n")
        FileUtils.mkdir_p(File.join(dir, "config"))
        trigger = File.join(dir, "config", "environment.rb")
        existing = File.join(dir, "Gemfile")
        File.write(trigger, "class Shipment; end\n")
        File.write(existing, "class OtherShipment; end\n")
        changed = false

        error = assert_raises(ArgumentError) do
          RailsFormal::RuntimeSourceManifest.build(dir, before_read: lambda do |relative, _absolute, _file|
            next unless relative == "config/environment.rb" && !changed

            if mutation == :add
              File.write(File.join(dir, "config", "new_runtime_source.rb"), "class NewShipment; end\n")
            else
              File.delete(existing)
            end
            changed = true
          end)
        end

        assert changed
        assert_equal "runtime source inventory changed while building manifest", error.message
      end
    end
  end

  def test_active_record_only_environment_does_not_claim_application_verification
    with_app do |dir|
      report, code = discover(dir)

      assert_equal 0, code, report.inspect
      assert_equal "active_record_environment", report.fetch("boot_mode")
      assert_equal "matched_on_probes", report.fetch("status")
      assert_equal "incomplete", report.fetch("application_verification")
      assert report.fetch("models").all? { |row| row.fetch("status") == "matched_on_probes" }
      assert_includes report.fetch("limitations"),
        "config/environment.rb did not initialize a Rails application; only ActiveRecord model probes were run."
    end
  end

  def test_generates_valid_baselines_and_detects_unmapped_tables
    with_app do |dir|
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts 'ActiveRecord::Schema.define { create_table(:unmapped) { |t| t.string :title } }'
      end
      report, code = discover(dir)
      assert_equal 1, code
      assert_equal ["unmapped"], report["unmapped_tables"]
      assert_equal "incomplete", report["status"]
      row = report.fetch("models").first
      assert_equal "Shipment", row["model"]
      assert_equal "matched_on_probes", row["status"]
      assert_includes 3..9, row.dig("generated_attributes", "units")
      refute_empty row.dig("generated_attributes", "label")
    end
  end

  def test_invalid_model_does_not_hide_another_models_results
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts 'class MissingTable < ActiveRecord::Base; end'
      end
      report, code = discover(dir)
      assert_equal 1, code
      assert_equal({ "unknown" => 1, "matched_on_probes" => 1 }, report["counts"])
      assert_equal "MissingTable", report["models"].find { |r| r["status"] == "unknown" }["model"]
    end
  end

  def test_all_models_refuses_ambiguous_arguments
    _, err, status = Open3.capture3(RbConfig.ruby, CLI, "--root", EXAMPLE, "--allow-execution",
                                   "--all-models", "--model", "EmployeeRecord")
    assert_equal 2, status.exitstatus
    assert_includes err, "choose"
  end

  def test_recovers_finite_choices_and_length_bounds_without_supplied_examples
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~'APP'
          class Package < ActiveRecord::Base
            validates :zone, inclusion: { in: %w[north south] }
            validates :code, length: { minimum: 2, maximum: 4 }
            validates :weight, numericality: { greater_than_or_equal_to: 15 }, allow_nil: true
            validates :whole_weight, numericality: { only_integer: true, greater_than_or_equal_to: 15 }
            validates :odd_weight, numericality: { odd: true, greater_than_or_equal_to: 15 }
            validates :even_weight, numericality: { even: true, greater_than: 15 }
            validates :bounded_weight, numericality: { in: 10...13, greater_than: 9 }
            validates :numeric_weight, numericality: { only_numeric: true, greater_than_or_equal_to: 1 }
            validates :fractional_weight, numericality: { greater_than: 15.5 }
            validates :rational_weight, numericality: { greater_than: Rational(31, 2) }
            validates :decimal_weight, numericality: { greater_than: BigDecimal("15.5") }
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts <<~'SCHEMA'
          ActiveRecord::Schema.define do
            create_table :packages do |t|
              t.string :zone, null: false
              t.string :code
              t.integer :weight
              t.integer :whole_weight
              t.integer :odd_weight
              t.integer :even_weight
              t.integer :bounded_weight
              t.integer :numeric_weight
              t.integer :fractional_weight
              t.integer :rational_weight
              t.integer :decimal_weight
            end
          end
        SCHEMA
      end
      report, code = discover(dir)
      assert_equal 0, code, report.inspect
      row = report.fetch("models").find { |r| r["model"] == "Package" }
      assert_empty row.fetch("probes").select { |probe| probe["saved"] != probe["predicted"] }
      assert_empty row.fetch("update_probes").select { |probe| probe["saved"] != probe["predicted"] || !probe["persistence_matches"] }
      refute row.fetch("update_probes").any? { |probe| probe.dig("changes", "weight").is_a?(Float) },
             "integer-cast Float values must not be treated as unchanged update inputs"
      assert_equal "matched_on_probes", row.fetch("status"), row.inspect
      assert_includes %w[north south], row.dig("generated_attributes", "zone")
      assert_includes 2..4, row.dig("generated_attributes", "code").length
      values = lambda do |name|
        row["probes"].select { |p| p["attribute"] == name }.to_h { |p| [p["input"], p["saved"]] }
      end
      assert_equal true, values.call("weight").fetch(nil)
      assert_equal false, values.call("weight").fetch(14)
      assert_equal true, values.call("weight").fetch(15)
      assert_equal true, values.call("weight").fetch("15")
      assert_equal false, values.call("weight").fetch("14.9")
      assert_equal true, values.call("weight").fetch("15.1")
      assert_equal false, values.call("weight").fetch(14.9)
      assert_equal true, values.call("weight").fetch(15.1)
      assert_equal false, values.call("weight").fetch("12x")
      assert_equal false, values.call("weight").fetch("15x")
      assert_equal false, values.call("weight").fetch("x")
      assert_equal true, values.call("weight").fetch(" ")
      assert_equal false, values.call("weight").fetch(false)
      assert_equal false, values.call("weight").fetch(true)
      whole_weights = row.fetch("probes").select { |probe| probe["attribute"] == "whole_weight" }
      whole_values = whole_weights.to_h { |probe| [probe.fetch("input"), probe.fetch("saved")] }
      assert_equal true, whole_values.fetch("15")
      assert_equal false, whole_values.fetch("15.0")
      assert_equal false, whole_values.fetch("15.1")
      assert_equal false, whole_values.fetch(15.0)
      assert_equal false, whole_values.fetch(15.1)
      odd_values = row.fetch("probes").select { |probe| probe["attribute"] == "odd_weight" }
                       .to_h { |probe| [probe.fetch("input"), probe.fetch("saved")] }
      even_values = row.fetch("probes").select { |probe| probe["attribute"] == "even_weight" }
                        .to_h { |probe| [probe.fetch("input"), probe.fetch("saved")] }
      assert_equal true, odd_values.fetch(15)
      assert_equal false, odd_values.fetch(16)
      assert_equal false, odd_values.fetch(14)
      assert_equal true, even_values.fetch(16)
      assert_equal false, even_values.fetch(15)
      assert_equal true, even_values.fetch(16.9)
      bounded_values = row.fetch("probes").select { |probe| probe["attribute"] == "bounded_weight" }
                           .to_h { |probe| [probe.fetch("input"), probe.fetch("saved")] }
      assert_equal true, bounded_values.fetch(10)
      assert_equal true, bounded_values.fetch(12)
      assert_equal false, bounded_values.fetch(13)
      assert_equal false, bounded_values.fetch(9)
      numeric_values = row.fetch("probes").select { |probe| probe["attribute"] == "numeric_weight" }
                           .to_h { |probe| [probe.fetch("input"), probe.fetch("saved")] }
      assert_equal true, numeric_values.fetch(1)
      assert_equal true, numeric_values.fetch(1.5)
      assert_equal false, numeric_values.fetch("1")
      assert_equal false, numeric_values.fetch("1.5")
      assert_equal false, numeric_values.fetch(false)
      assert_equal false, numeric_values.fetch(true)
      fractional_values = row.fetch("probes").select { |probe| probe["attribute"] == "fractional_weight" }
                             .to_h { |probe| [probe.fetch("input"), probe.fetch("saved")] }
      assert_equal false, fractional_values.fetch("31/2")
      assert_equal true, fractional_values.fetch("78/5")
      rational_values = row.fetch("probes").select { |probe| probe["attribute"] == "rational_weight" }
                              .to_h { |probe| [probe.fetch("input"), probe.fetch("saved")] }
      decimal_values = row.fetch("probes").select { |probe| probe["attribute"] == "decimal_weight" }
                             .to_h { |probe| [probe.fetch("input"), probe.fetch("saved")] }
      assert_equal false, rational_values.fetch("31/2")
      assert_equal true, rational_values.fetch("78/5")
      assert_equal false, decimal_values.fetch("31/2")
      assert_equal true, decimal_values.fetch("78/5")
      oracle = File.join(dir, "RationalOracle.lean")
      File.write(oracle, <<~LEAN)
        import Rails.ModelValidation
        open Rails.ModelValidation
        def main : IO Unit := do
          IO.println (acceptsRat .ge 15 (Rat.divInt 149 10))
          IO.println (acceptsRat .ge 15 (Rat.divInt 151 10))
          IO.println (parityPasses true 15)
          IO.println (parityPasses true 16)
          IO.println (parityPasses false 16)
          IO.println (parityPasses false 15)
          IO.println (acceptsRatRange 10 13 true (Rat.ofInt 10))
          IO.println (acceptsRatRange 10 13 true (Rat.ofInt 13))
          IO.println (acceptsRatRange 10 13 true (Rat.ofInt 9))
          IO.println (numericalityTypeGate true true)
          IO.println (numericalityTypeGate true false)
          IO.println (conditionalApplies true false)
          IO.println (conditionalApplies false false)
          IO.println (conditionalApplies false true)
          IO.println (onlyIntegerAccepts .integerLexeme)
          IO.println (onlyIntegerAccepts .decimalValue)
          IO.println (onlyIntegerAccepts .decimalLexeme)
          IO.println (acceptsRatBound .gt (Rat.divInt 31 2) (Rat.divInt 31 2))
          IO.println (acceptsRatBound .gt (Rat.divInt 31 2) (Rat.divInt 78 5))
          IO.println (acceptsRatBound .gt (Rat.divInt 31 2) (Rat.divInt 77 5))
      LEAN
      output, err, lean_status = Open3.capture3("lake", "env", "lean", "--run", oracle, chdir: ROOT)
      assert_equal 0, lean_status.exitstatus, "#{err}\n#{output}"
      assert_equal ["false", "true", "true", "false", "true", "false", "true", "false", "false", "true", "false",
                    "true", "false", "true", "true", "false", "false", "false", "true", "false"],
                   output.lines.map(&:strip)
      assert_equal true, values.call("zone").fetch("north")
      assert_equal true, values.call("zone").fetch("south")
      assert values.call("zone").any? { |value, saved| value.is_a?(String) && !saved }
      lengths = values.call("code").reject { |key, _| key.nil? }.transform_keys(&:length)
      assert_equal({ 1 => false, 2 => true, 4 => true, 5 => false }, lengths.slice(1, 2, 4, 5))
    end
  end

  def test_replays_numericality_if_boolean_attribute_condition
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~'APP'
          class ConditionalShipment < ActiveRecord::Base
            self.table_name = "conditional_shipments"
            validates :conditional_units, numericality: { greater_than: 5 }, if: :numeric_enabled
            validates :unless_units, numericality: { greater_than: 5 }, unless: :numeric_enabled
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts <<~'SCHEMA'
          ActiveRecord::Schema.define do
            create_table :conditional_shipments do |t|
              t.boolean :numeric_enabled
              t.integer :conditional_units
              t.integer :unless_units
            end
          end
        SCHEMA
      end
      enabled, enabled_err, enabled_status = run_model(
        dir, "ConditionalShipment", { "numeric_enabled" => true, "conditional_units" => 6, "unless_units" => 5 }
      )
      assert_equal 0, enabled_status, "#{enabled_err}\n#{enabled}"
      enabled_report = JSON.parse(enabled)
      rule = enabled_report.fetch("rules").find { |candidate| candidate["attribute"] == "conditional_units" }
      assert_equal [{ "attribute" => "numeric_enabled", "truthy" => true,
                      "falsey_value" => false, "truthy_value" => true }], rule.fetch("conditions")
      conditional = enabled_report.fetch("probes").select { |probe| probe["attribute"] == "conditional_units" }
      assert conditional.any? { |probe| probe["input"] == 5 && probe["saved"] == false && probe["predicted"] == false }

      disabled, disabled_err, disabled_status = run_model(
        dir, "ConditionalShipment", { "numeric_enabled" => false, "conditional_units" => 5, "unless_units" => 6 }
      )
      assert_equal 0, disabled_status, "#{disabled_err}\n#{disabled}"
      disabled_report = JSON.parse(disabled)
      conditional = disabled_report.fetch("probes").select { |probe| probe["attribute"] == "conditional_units" }
      assert conditional.any? { |probe| probe["input"] == 5 && probe["saved"] == true && probe["predicted"] == true }
      condition_rows = disabled_report.fetch("probes").select { |probe| probe["condition_probe"] }
      assert condition_rows.any? { |probe| probe["input"] == false && probe["saved"] == true }
      assert condition_rows.any? { |probe| probe["input"] == true && probe["saved"] == false }
      unless_rule = disabled_report.fetch("rules").find { |candidate| candidate["attribute"] == "unless_units" }
      assert_equal [{ "attribute" => "numeric_enabled", "truthy" => false,
                      "falsey_value" => false, "truthy_value" => true }], unless_rule.fetch("conditions")
    end
  end

  def test_dynamic_only_integer_option_stays_unsupported
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~'APP'
          class DynamicNumericality < ActiveRecord::Base
            self.table_name = "dynamic_numericalities"
            validates :score, numericality: { only_integer: :requires_whole_number? }

            def requires_whole_number?
              true
            end
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts 'ActiveRecord::Schema.define { create_table(:dynamic_numericalities) { |t| t.integer :score } }'
      end

      out, err, status = run_model(dir, "DynamicNumericality", { "score" => 1 })
      assert_equal 1, status.exitstatus, "#{err}\n#{out}"
      report = JSON.parse(out)
      assert_equal "unsupported", report.fetch("status")
      assert report.fetch("unsupported").any? { |row| row["attribute"] == "score" && row["kind"] == "numericality" }
    end
  end

  def test_recovers_numericality_bounds_from_integer_attributes
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~'APP'
          class RangeShipment < ActiveRecord::Base
            validates :amount, numericality: { greater_than: :minimum, less_than_or_equal_to: :maximum }
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts <<~'SCHEMA'
          ActiveRecord::Schema.define do
            create_table :range_shipments do |t|
              t.integer :amount
              t.integer :minimum, default: 0
              t.integer :maximum, default: 10
            end
          end
        SCHEMA
      end

      report, status = discover(dir)
      assert_equal 0, status, report.inspect
      model = report.fetch("models").find { |row| row["model"] == "RangeShipment" }
      assert_equal "matched_on_probes", model.fetch("status"), model.inspect
      rule = model.fetch("rules").find { |candidate| candidate["attribute"] == "amount" }
      assert_equal({ "greater_than" => "minimum", "less_than_or_equal_to" => "maximum" },
                   rule.fetch("bound_attributes"))
      values = model.fetch("probes").select { |probe| probe["attribute"] == "amount" }
                    .to_h { |probe| [probe.fetch("input"), probe.fetch("saved")] }
      assert_equal false, values.fetch(0)
      assert_equal true, values.fetch(1)
      assert_equal true, values.fetch(10)
      assert_equal false, values.fetch(11)

      oracle = File.join(dir, "AttributeBoundOracle.lean")
      File.write(oracle, <<~LEAN)
        import Rails.ModelValidation
        open Rails.ModelValidation
        def main : IO Unit := do
          IO.println (accepts .gt 0 1 && accepts .le 10 1)
          IO.println (accepts .gt 0 10 && accepts .le 10 10)
          IO.println (accepts .gt 0 11 && accepts .le 10 11)
      LEAN
      output, err, lean_status = Open3.capture3("lake", "env", "lean", "--run", oracle, chdir: ROOT)
      assert_equal 0, lean_status.exitstatus, "#{err}\n#{output}"
      assert_equal ["true", "true", "false"], output.lines.map(&:strip)
    end
  end

  def test_replays_acceptance_validator_on_virtual_attribute_against_rails_and_lean
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~'APP'
          class TermsAcceptance < ActiveRecord::Base
            self.table_name = "terms_acceptances"
            attr_accessor :accepted_terms
            attr_accessor :custom_terms
            validates :accepted_terms, acceptance: true, allow_nil: true
            validates :custom_terms, acceptance: { accept: ["yes"] }, allow_blank: true
            validates :score, presence: true
            validates :enabled, presence: true
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts 'ActiveRecord::Schema.define { create_table(:terms_acceptances) { |t| t.string :note; t.integer :score; t.boolean :enabled } }'
      end

      report, code = discover(dir)
      assert_equal 0, code, report.inspect
      model = report.fetch("models").find { |row| row["model"] == "TermsAcceptance" }
      refute_nil model
      assert_empty model.fetch("probes").select { |probe| probe["saved"] != probe["predicted"] }
      assert_empty model.fetch("update_probes").select { |probe|
        probe["saved"] != probe["predicted"] || !probe["persistence_matches"]
      }
      assert_equal "matched_on_probes", model.fetch("status"), model.inspect
      rule = model.fetch("rules").find { |candidate| candidate["kind"] == "acceptance" }
      assert_equal ["1", true], rule.fetch("choices")
      probes = model.fetch("probes").select { |probe| probe["attribute"] == "accepted_terms" }
      observed = probes.to_h { |probe| [probe.fetch("input"), probe.fetch("saved")] }
      assert_equal true, observed.fetch(nil)
      assert_equal true, observed.fetch("1")
      assert_equal true, observed.fetch(true)
      assert_equal false, observed.fetch(false)
      assert_equal false, observed.fetch("")
      custom = model.fetch("probes").select { |probe| probe["attribute"] == "custom_terms" }
      custom_observed = custom.to_h { |probe| [probe.fetch("input"), probe.fetch("saved")] }
      assert_equal true, custom_observed.fetch(nil)
      assert_equal true, custom_observed.fetch("")
      assert_equal true, custom_observed.fetch(false)
      assert_equal true, custom_observed.fetch("yes")
      assert_equal false, custom_observed.fetch("__not_accepted__")
      score = model.fetch("probes").select { |probe| probe["attribute"] == "score" }
      score_observed = score.to_h { |probe| [probe.fetch("input"), probe.fetch("saved")] }
      assert_equal false, score_observed.fetch(nil)
      assert_equal true, score_observed.fetch(0)
      assert_equal true, score_observed.fetch("12x")
      assert_equal true, score_observed.fetch("x")
      assert_equal true, score_observed.fetch(false)
      assert_equal false, score_observed.fetch("")
      enabled = model.fetch("probes").select { |probe| probe["attribute"] == "enabled" }
      enabled_observed = enabled.to_h { |probe| [probe.fetch("input"), probe.fetch("saved")] }
      assert_equal false, enabled_observed.fetch(nil)
      assert_equal false, enabled_observed.fetch(false)
      assert_equal true, enabled_observed.fetch(true)
      assert_equal true, enabled_observed.fetch(" ")
      assert_equal true, enabled_observed.fetch("False")
      assert_equal false, enabled_observed.fetch("false")
      assert_equal false, enabled_observed.fetch("off")

      build, status = Open3.capture2e("lake", "build", "Rails.ModelValidation", chdir: ROOT)
      assert status.success?, build
      oracle = File.join(dir, "AcceptanceOracle.lean")
      File.write(oracle, <<~LEAN)
        import Rails.ModelValidation
        open Rails.ModelValidation
        def main : IO Unit := do
          for value in [AcceptanceValue.text "1", .boolean true, .boolean false, .text ""] do
            IO.println (acceptancePasses [.text "1", .boolean true] value)
      LEAN
      output, err, lean_status = Open3.capture3("lake", "env", "lean", "--run", oracle, chdir: ROOT)
      assert_equal 0, lean_status.exitstatus, err
      assert_equal ["true", "true", "false", "false"], output.lines.map(&:strip)
    end
  end

  def test_cyclic_required_associations_are_incomplete
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts 'class Node < ActiveRecord::Base; belongs_to :parent, class_name: "Node"; end'
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts 'ActiveRecord::Schema.define { create_table(:nodes) { |t| t.integer :parent_id, null: false } }'
      end
      report, code = discover(dir)
      assert_equal 1, code
      assert_equal "unknown", report["models"].find { |row| row["model"] == "Node" }["status"]
      assert_equal 1, report.dig("counts", "matched_on_probes")
    end
  end

  def test_ask_uses_only_saved_report_and_distinguishes_observations_from_inference
    report, code = with_app { |dir| discover(dir) }
    assert_equal 0, code
    Dir.mktmpdir do |dir|
      path = File.join(dir, "rules.json")
      File.write(path, JSON.generate(report))
      ask = lambda do |attributes, kind = "business_norm"|
        out, err, status = Open3.capture3(
          RbConfig.ruby, File.join(ROOT, "tools/spec_workflow.rb"), "ask",
          "--model-report", path, "--model", "Shipment", "--question-kind", kind,
          "--input", JSON.generate(attributes)
        )
        assert status.success?, err
        JSON.parse(out)
      end
      rejection = ask.call({ units: 2 }, "point_observation")
      assert_equal "observed_for_this_input_only", rejection["status"]
      assert_equal false, rejection["answer"]
      assert_equal "unsupported", ask.call({ units: 6 }, "point_observation")["status"]
      prediction = ask.call({ units: 6 })
      assert_equal "underspecified", prediction["status"]
      assert_equal true, prediction["answer"]
      assert_equal false, ask.call({ units: 12 })["answer"]
      assert_equal "unsupported", ask.call({ units: 6 }, "current_implementation")["status"]
      assert_equal "unsupported", ask.call({ units: "6" })["status"]
      assert_equal "unsupported", ask.call({ other: 2 })["status"]
      assert_equal "unsupported", ask.call({ units: 2, label: "" })["status"]
      probes = report["models"].first["probes"]
      probe = probes.find { |row| row["input"] == 2 }
      probes.delete(probe)
      File.write(path, JSON.generate(report))
      assert_equal "unsupported", ask.call({ units: 6 })["status"]
      probes << probe << probe.merge("saved" => true)
      File.write(path, JSON.generate(report))
      assert_equal "contradictory", ask.call({ units: 2 }, "point_observation")["status"]
      probes.pop
      report["models"].first["probes"].first["rolled_back"] = false
      File.write(path, JSON.generate(report))
      assert_equal "unsupported", ask.call({ units: 6 })["status"]
    end
  end

  def test_integer_comparison_replay_agrees_with_lean_for_all_six_operators
    with_app do |dir|
      operators = %w[greater_than greater_than_or_equal_to less_than less_than_or_equal_to equal_to other_than]
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts "class Comparison < ActiveRecord::Base"
        operators.each { |op| file.puts "  validates :v_#{op}, numericality: { #{op}: -7 }" }
        file.puts "end"
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts "ActiveRecord::Schema.define do", "  create_table :comparisons do |t|"
        operators.each { |op| file.puts "    t.integer :v_#{op}" }
        file.puts "  end", "end"
      end
      report, code = discover(dir)
      assert_equal 0, code, report.inspect
      probes = report["models"].find { |row| row["model"] == "Comparison" }.fetch("probes")
      build, status = Open3.capture2e("lake", "build", "Rails.ModelValidation", chdir: ROOT)
      assert status.success?, build
      path = File.join(dir, "ModelOracle.lean")
      File.write(path, <<~LEAN)
        import Rails.ModelValidation
        open Rails.ModelValidation
        def main : IO Unit := do
          for op in [Operator.gt, .ge, .lt, .le, .eq, .ne] do
            for x in [-8, -7, -6, 0] do
              IO.println (accepts op (-7) x)
      LEAN
      output, err, status = Open3.capture3("lake", "env", "lean", "--run", path, chdir: ROOT)
      assert_equal 0, status.exitstatus, err
      pairs = operators.product([-8, -7, -6, 0])
      assert_equal pairs.length, output.lines.size
      pairs.zip(output.lines).each do |(op, input), expected|
        probe = probes.find { |p| p["attribute"] == "v_#{op}" && p["input"] == input }
        assert_equal expected.strip, probe.fetch("saved").to_s, "#{op} on #{input}"
        assert_equal probe["saved"], probe.fetch("predicted")
      end
    end
  end

  def test_recovers_boundaries_and_replays_in_a_disposable_database
    with_app do |dir|
      out, err, status = run_model(dir, "Shipment", { units: 5, label: "box" })
      assert status.success?, err
      doc = JSON.parse(out)
      assert_equal "matched_on_probes", doc["status"]
      assert_equal false, doc["normative_approved"]
      probes = doc.fetch("probes")
      units = probes.select { |row| row["attribute"] == "units" }.to_h { |row| [row["input"], row["saved"]] }
      assert_equal({ 2 => false, 3 => true, 8 => true, 9 => true, 10 => false, nil => false }, units.slice(2, 3, 8, 9, 10, nil))
      assert probes.any? { |row| row["attribute"] == "label" && row["input"] == "" && row["saved"] == false }
      assert probes.all? { |row| row["rolled_back"] == true }
      assert_equal [], Dir.glob(File.join(dir, "**/*.sqlite3"))
    end
  end

  def test_custom_validator_causes_a_counterexample
    with_app do |dir|
      out, err, status = run_model(dir, "Shipment", { units: 5, label: "special" })
      assert_equal 1, status.exitstatus, err
      doc = JSON.parse(out)
      assert_equal "counterexample", doc["status"]
      row = doc["probes"].find { |probe| probe["input"] == 8 }
      assert_equal true, row["predicted"]
      assert_equal false, row["saved"]
      assert_includes row["errors"]["units"], "reserved"
    end
  end

  def test_real_rails_not_null_constraints_and_baseline
    attrs = { name: "Sam", role_kind: "member", department: "R", tenure_months: 4, annual_leave_total: 12 }
    out, err, status = run_model(EXAMPLE, "EmployeeRecord", attrs)
    assert status.success?, "#{err} #{out}"
    doc = JSON.parse(out)
    assert_equal "matched_on_probes", doc["status"]
    assert doc["probes"].any? { |row| row["attribute"] == "tenure_months" && row["exception"] == "ActiveRecord::NotNullViolation" }
    assert_equal true, doc.dig("baseline", "saved")
  end

  def test_unsupported_validator_is_not_silently_ignored
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts 'Shipment.validates :label, length: { maximum: 12 }, if: -> { label.present? }'
      end
      out, err, status = run_model(dir, "Shipment", { units: 5, label: "box" })
      assert_equal 1, status.exitstatus, err
      doc = JSON.parse(out)
      assert_equal "unsupported", doc["status"]
      assert doc["unsupported"].any? { |row| row["attribute"] == "label" && row["kind"] == "length" }
      assert_equal "conditional", doc["unsupported"].find { |row| row["kind"] == "length" }["reason"]
    end
  end

  def test_refuses_other_database_before_schema_load
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts 'ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: "other.sqlite3")'
      end
      out, err, status = run_model(dir, "Shipment", { units: 5, label: "box" })
      assert_equal 2, status.exitstatus
      assert_includes err, "expected the disposable SQLite database"
      assert_empty out
      refute File.exist?(File.join(dir, "other.sqlite3"))
    end
  end

  def test_exceptions_do_not_count_as_successful_rejections
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts 'Shipment.before_validation { raise "unexpected" if units.nil? }'
      end
      out, err, status = run_model(dir, "Shipment", { units: 5, label: "box" })
      assert_equal 1, status.exitstatus, err
      doc = JSON.parse(out)
      assert_equal "unknown", doc["status"]
      failure = doc["probes"].find { |probe| probe["exception"] == "RuntimeError" }
      assert_nil failure.fetch("saved")
      assert failure["rolled_back"]
    end
  end

  def test_model_lifecycle_side_effect_callbacks_are_not_verified_as_validator_semantics
    with_app do |dir|
      effect_path = File.join(dir, "external-effect.log")
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts "Shipment.after_create { File.write(#{effect_path.inspect}, \"sent\") }"
      end

      out, err, status = run_model(dir, "Shipment", { units: 5, label: "box" })
      report = JSON.parse(out)

      assert_equal 1, status.exitstatus, err
      assert File.file?(effect_path), "the non-transactional callback side effect should run in this probe"
      assert_equal "unsupported", report.fetch("status")
      assert_includes report.fetch("unsupported").map { |row| row["kind"] }, "lifecycle_callback"
    end
  end

  def test_simple_before_validation_nil_default_is_replayed_and_reported
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts 'Shipment.before_validation { self.label ||= "unlabeled" }'
      end

      out, err, status = run_model(dir, "Shipment", { units: 5, label: nil })
      report = JSON.parse(out)

      assert_equal 0, status.exitstatus, "#{err} #{out}"
      assert_equal "matched_on_probes", report.fetch("status")
      transform = report.fetch("callback_transforms").fetch(0)
      assert_equal ["default_if_nil", "label", "unlabeled"], transform.values_at("kind", "attribute", "value")
      assert_equal "environment.rb", transform.dig("source", "file")
      assert_operator transform.dig("source", "line"), :>, 0
      blank_probe = report.fetch("probes").find { |probe| probe["attribute"] == "label" && probe["input"].nil? }
      assert_equal [true, true], blank_probe.values_at("predicted", "saved")
      string_callback_probes = report.fetch("callback_probes").select { |row| row["attribute"] == "label" }
      assert_equal [nil, "unlabeled", "", "value", 0, "0", false, true, [], {}],
                   string_callback_probes.map { |row| row["input"] }
      assert_equal ["unlabeled", "unlabeled", "", "value", "0", "0", "f", "t", "[]", "{}"],
                   string_callback_probes.map { |row| row.fetch("predicted_callback_value") }
      assert string_callback_probes.all? { |row| row["callback_transforms_match"] && row["rolled_back"] }
      string_coverage = report.fetch("callback_probe_coverage").find { |row| row["attribute"] == "label" }
      assert_equal %w[nil string integer boolean array object], string_coverage.fetch("raw_input_classes_observed")
      assert_equal false, string_coverage.fetch("raw_input_domain_exhaustive")
      assert_equal false, string_coverage.fetch("typed_state_domain_exhaustive")
      assert_equal "stringDefaultAfterCast", string_coverage.dig("formal_model", "definition")
      assert_equal true, report.dig("baseline", "callback_transforms_match")
      update = report.fetch("update_probes").find { |probe| probe["changes"] == { "label" => nil } }
      assert_equal true, update.fetch("persistence_matches")
      assert_equal "unlabeled", update.dig("expected_after", "label")
      assert_equal "unlabeled", update.dig("after", "label")
    end
  end

  def test_conditional_before_validation_default_is_not_misclassified_as_unconditional
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts 'Shipment.before_validation(if: :active?) { self.active ||= true }'
        file.puts 'Shipment.before_save(if: :active?) { self.label ||= "save-default" }'
        file.puts 'Shipment.before_create(if: :active?) { self.units ||= 9 }'
      end

      out, err, status = run_model(dir, "Shipment", { units: 5, label: "box", active: false })
      report = JSON.parse(out)

      assert_equal 1, status.exitstatus, "#{err} #{out}"
      assert_empty report.fetch("callback_transforms")
      unsupported = report.fetch("unsupported")
      assert_includes unsupported.map { |row| row["kind"] }, "custom_validation"
      assert_equal %w[create save], unsupported.select { |row| row["kind"] == "lifecycle_callback" }
        .map { |row| row["chain"] }.uniq.sort, unsupported.inspect
      refute_equal "matched_on_probes", report.fetch("status")
    end
  end

  def test_conditional_before_update_default_is_not_misclassified_as_unconditional
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts 'Shipment.before_update(if: :active?) { self.active ||= true }'
      end

      out, err, status = run_model(dir, "Shipment", { units: 5, label: "box", active: false })
      report = JSON.parse(out)

      assert_equal 0, status.exitstatus, "#{err} #{out}"
      assert_empty report.fetch("callback_transforms")
      callback = report.fetch("runtime_observed_callbacks").find { |row| row["kind"] == "lifecycle_callback" }
      refute_nil callback, report.fetch("runtime_observed_callbacks").inspect
      assert_equal "update", callback.fetch("chain")
      assert_equal "incomplete", report.fetch("application_verification")
    end
  end

  def test_integer_before_validation_nil_default_is_replayed_and_rejects_wrong_literal_type
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts 'Shipment.before_validation { self.units ||= 3 }'
      end

      out, err, status = run_model(dir, "Shipment", { units: nil, label: "box" })
      report = JSON.parse(out)

      assert_equal 0, status.exitstatus, "#{err} #{out}"
      assert_equal "matched_on_probes", report.fetch("status")
      transform = report.fetch("callback_transforms").fetch(0)
      assert_equal ["default_if_nil", "units", 3], transform.values_at("kind", "attribute", "value")
      assert_operator transform.dig("source", "line"), :>, 0
      assert_equal "integerDefaultAfterCast", transform.dig("formal_model", "definition")
      assert_equal %w[integer_cast_nil_uses_default integer_cast_blank_uses_default
                     integer_cast_invalid_string_is_zero integer_cast_boolean_values
                     integer_cast_container_uses_default],
                   transform.dig("formal_model", "theorems")
      assert_equal Digest::SHA256.file(File.join(ROOT, "Rails/ModelValidation.lean")).hexdigest,
                   transform.dig("formal_model", "source_sha256")
      probe = report.fetch("probes").find { |row| row["attribute"] == "units" && row["input"].nil? }
      assert_equal [true, true], probe.values_at("predicted", "saved")
      integer_callback_probes = report.fetch("callback_probes").select { |row| row["attribute"] == "units" }
      assert_equal [nil, 3, -1, 0, 1, "", " ", "abc", "0", "1", "1.5", "1e2", false, true, [], {}],
                   integer_callback_probes.map { |row| row["input"] }
      assert_equal [3, 3, -1, 0, 1, 3, 3, 0, 0, 1, 1, 1, 0, 1, 3, 3],
                   integer_callback_probes.map { |row| row.fetch("predicted_callback_value") }
      assert integer_callback_probes.all? { |row| row["callback_transforms_match"] && row["rolled_back"] }
      integer_coverage = report.fetch("callback_probe_coverage").find { |row| row["attribute"] == "units" }
      assert_equal %w[nil integer string boolean array object], integer_coverage.fetch("raw_input_classes_observed")
      assert_equal false, integer_coverage.fetch("raw_input_domain_exhaustive")
      assert_equal false, integer_coverage.fetch("typed_state_domain_exhaustive")

      bad_root = File.join(dir, "bad-type")
      FileUtils.mkdir_p(bad_root)
      %w[Gemfile Gemfile.lock].each { |file| FileUtils.cp(File.join(dir, file), bad_root) }
      %w[config db].each { |folder| FileUtils.cp_r(File.join(dir, folder), bad_root) }
      environment = File.join(bad_root, "config/environment.rb")
      source = File.read(environment).sub('self.units ||= 3', 'self.units ||= "3"')
      File.write(environment, source)
      unsupported_out, unsupported_err, unsupported_status = run_model(bad_root, "Shipment", { units: 3, label: "box" })
      unsupported = JSON.parse(unsupported_out)
      assert_equal 1, unsupported_status.exitstatus, unsupported_err
      refute_equal "matched_on_probes", unsupported.fetch("status")
      assert_empty unsupported.fetch("callback_transforms")
      assert_includes unsupported.fetch("unsupported").map { |row| row["kind"] }, "custom_validation"
    end
  end

  def test_boolean_before_validation_or_assignment_replaces_false_and_nil
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts 'Shipment.before_validation { self.active ||= true }'
      end

      [false, nil].each do |input|
        out, err, status = run_model(dir, "Shipment", { units: 5, label: "box", active: input })
        report = JSON.parse(out)
        assert_equal 0, status.exitstatus, "#{err} #{out}"
        assert_equal "matched_on_probes", report.fetch("status")
        transform = report.fetch("callback_transforms").fetch(0)
        assert_equal ["default_if_falsey", "active", true], transform.values_at("kind", "attribute", "value")
        assert_equal "defaultIfFalsey", transform.dig("formal_model", "definition")
        assert_equal %w[boolean_default_replaces_nil boolean_default_replaces_false boolean_default_preserves_true
                        boolean_default_falsey_truth_table],
                     transform.dig("formal_model", "theorems")
        assert_equal true, report.dig("baseline", "callback_transforms", "active")
        assert_equal true, report.dig("baseline", "callback_transforms_match")
        callback_probes = report.fetch("callback_probes").select { |row| row["attribute"] == "active" }
        assert_equal [nil, false, true], callback_probes.map { |row| row["input"] }
        assert_equal [true, true, true], callback_probes.map { |row| row.fetch("predicted_callback_value") }
        assert callback_probes.all? { |row| row["callback_transforms_match"] && row["rolled_back"] }
        coverage = report.fetch("callback_probe_coverage").find { |row| row["attribute"] == "active" }
        assert_equal true, coverage.fetch("typed_state_domain_exhaustive")
        assert_equal false, coverage.fetch("raw_input_domain_exhaustive")
      end
    end
  end

  def test_boolean_before_save_default_is_replayed_over_the_complete_option_domain
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts 'Shipment.before_save { self.active ||= true }'
      end

      out, err, status = run_model(dir, "Shipment", { units: 5, label: "box", active: false })
      report = JSON.parse(out)

      assert_equal 0, status.exitstatus, "#{err} #{out}"
      assert_equal "matched_on_probes", report.fetch("status")
      transform = report.fetch("callback_transforms").find { |row| row["attribute"] == "active" }
      assert_equal ["default_if_falsey", "active", true, "before_save"],
                   transform.values_at("kind", "attribute", "value", "chain")
      assert_equal "environment.rb", transform.dig("source", "file")
      probes = report.fetch("callback_probes").select { |row| row["attribute"] == "active" }
      assert_equal [nil, false, true], probes.map { |row| row.fetch("input") }
      assert_equal [true, true, true], probes.map { |row| row.fetch("predicted_callback_value") }
      assert probes.all? { |row| row["saved"] && row["rolled_back"] && row["callback_transforms_match"] }
      assert RailsFormal::ActiveRecordRuleReplay.callback_probe_domains_exhaustive?(report)
      assert_equal true, report.dig("callback_probe_coverage").find { |row| row["attribute"] == "active" }
                                .fetch("typed_state_domain_exhaustive")
    end
  end

  def test_boolean_before_create_default_is_replayed_without_applying_it_to_updates
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts 'Shipment.before_create { self.active ||= true }'
      end

      out, err, status = run_model(dir, "Shipment", { units: 5, label: "box", active: false })
      report = JSON.parse(out)

      assert_equal 0, status.exitstatus, "#{err} #{out}"
      assert_equal "matched_on_probes", report.fetch("status")
      transform = report.fetch("callback_transforms").find { |row| row["attribute"] == "active" }
      assert_equal ["default_if_falsey", "active", true, "before_create"],
                   transform.values_at("kind", "attribute", "value", "chain")
      probes = report.fetch("callback_probes").select { |row| row["attribute"] == "active" }
      assert_equal [nil, false, true], probes.map { |row| row.fetch("input") }
      assert probes.all? { |row| row["saved"] && row["rolled_back"] && row["callback_transforms_match"] }
      assert RailsFormal::ActiveRecordRuleReplay.callback_probe_domains_exhaustive?(report)
      assert report.fetch("update_probes").all? { |row| row["rolled_back"] && row["persistence_matches"] }
    end
  end

  def test_boolean_before_update_default_is_replayed_on_updates_only
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts 'Shipment.before_update { self.active ||= true }'
      end

      out, err, status = run_model(dir, "Shipment", { units: 5, label: "box", active: false })
      report = JSON.parse(out)

      assert_equal 0, status.exitstatus, "#{err} #{out}"
      assert_equal "matched_on_probes", report.fetch("status")
      transform = report.fetch("callback_transforms").find { |row| row["attribute"] == "active" }
      assert_equal ["default_if_falsey", "active", true, "before_update"],
                   transform.values_at("kind", "attribute", "value", "chain")
      callback_probes = report.fetch("callback_update_probes").select { |row| row["attribute"] == "active" }
      assert_equal [nil, false, true], callback_probes.map { |row| row.fetch("input") }
      assert callback_probes.all? do |row|
        row["saved"] && row["rolled_back"] && row["persistence_matches"] &&
          row["predicted_callback_value"] == true && row["after"]["active"] == true
      end
      assert RailsFormal::ActiveRecordRuleReplay.callback_probe_domains_exhaustive?(report)
    end
  end

  def test_validate_callback_assignment_is_not_misclassified_as_before_validation_default
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts 'Shipment.validate { self.label ||= "unlabeled" }'
      end

      out, _err, _status = run_model(dir, "Shipment", { units: 5, label: nil })
      report = JSON.parse(out)

      assert_empty report.fetch("callback_transforms")
      assert_includes report.fetch("unsupported").map { |row| row["kind"] }, "custom_validation"
      refute_equal "matched_on_probes", report.fetch("status")
    end
  end

  def test_reports_empty_domain_without_invoking_the_model
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts 'class Box < ActiveRecord::Base; before_create { raise "must not save" }; end'
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts 'ActiveRecord::Schema.define { create_table(:boxes) { |t| t.string :name } }'
      end
      out, err, status = run_model(dir, "Box", { name: "empty" })
      assert_equal 1, status.exitstatus, err
      doc = JSON.parse(out)
      assert_equal "unsupported", doc["status"]
      assert_empty doc["probes"]
      assert_nil doc["baseline"]
    end
  end

  def test_refuses_execution_without_opt_in_and_invalid_baselines
    with_app do |dir|
      _, err, status = run_model(dir, "Shipment", {}, allow: false)
      assert_equal 2, status.exitstatus
      assert_includes err, "--allow-execution"
      out, err, status = run_model(dir, "Shipment", { units: 1, label: "box" })
      assert_equal 1, status.exitstatus, err
      assert_equal "invalid_baseline", JSON.parse(out)["status"]
    end
  end

  def test_replays_conjunction_and_controls_and_answers_from_report
    with_app do |dir|
      out, err, status = run_model(dir, "Shipment", { units: 5, label: "box" })
      assert status.success?, err
      doc = JSON.parse(out)
      rule = doc.fetch("interaction_rules").first
      assert_equal({ "units" => 8, "label" => "special" }, rule.fetch("when"))
      assert_equal "reserved", rule["error"]
      rows = doc.fetch("interaction_probes")
      assert rows.all? { |row| row["rolled_back"] && row["saved"] == row["predicted"] }
      actual = rows.to_h { |r| [r["input"], r["saved"]] }
      assert_equal false, actual.fetch({ "units" => 8, "label" => "special" })
      assert_equal true, actual.fetch({ "units" => 5, "label" => "special" })
      assert_equal true, actual.fetch({ "units" => 8, "label" => "box" })
      require_relative "../lib/rails_formal/model_rule_query"
      query = RailsFormal::ModelRuleQuery
      attrs = { "units" => 8, "label" => "special" }
      observed = query.answer(out, "Shipment", attrs, "point_observation")
      assert_equal "observed_for_this_input_only", observed["status"]
      assert_equal false, observed["answer"]
      assert_equal false, query.answer(out, "Shipment", attrs, "business_norm")["answer"]
      assert_equal true, query.answer(out, "Shipment", attrs.merge("units" => 7), "business_norm")["answer"]
      assert_equal true, query.answer(out, "Shipment", { "units" => 8 }, "business_norm")["answer"]
      rows.shift
      assert_equal "unsupported", query.answer(doc.to_json, "Shipment", attrs, "business_norm")["status"]
    end
  end

  def test_unrecognized_validation_block_cannot_pass_by_coincidence
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |f|
        f.puts 'Shipment.validate { errors.add(:label, :bad) if label.to_s.start_with?("zzz") }'
      end
      out, err, status = run_model(dir, "Shipment", { units: 5, label: "box" })
      assert_equal 1, status.exitstatus, err
      doc = JSON.parse(out)
      assert_equal "unsupported", doc["status"]
      assert_includes doc["unsupported"].map { |row| row["kind"] }, "custom_validation"
    end
  end

  def test_named_validation_without_standard_validators_and_mutated_reader
    with_app do |dir|
      env = File.join(dir, "config/environment.rb")
      File.open(env, "a") do |f|
        f.puts <<~APP
          class Ticket < ActiveRecord::Base
            validate :check_access
            private
            def check_access
              if closed == true && role == "guest"
                errors.add(:base, :denied)
              end
            end
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |f|
        f.puts 'ActiveRecord::Schema.define { create_table(:tickets) { |t| t.boolean :closed; t.string :role } }'
      end
      attrs = { closed: false, role: "staff" }
      out, err, status = run_model(dir, "Ticket", attrs)
      assert status.success?, "#{err} #{out}"
      probes = JSON.parse(out).fetch("interaction_probes")
      assert_equal [false, true, true], probes.map { |row| row["saved"] }
      assert_equal ["denied"], probes.first.dig("errors", "base")
      oracle = File.join(dir, "TicketOracle.lean")
      File.write(oracle, <<~LEAN)
        import Rails.ModelValidation
        open Rails.ModelValidation
        def main : IO Unit := do
          for pair in [(true, "guest"), (false, "guest"), (true, "staff")] do
            let input := fun key : Bool => if key then toString pair.1 else pair.2
            IO.println (!rejectedByGuard [(true, "true"), (false, "guest")] input)
      LEAN
      build, status = Open3.capture2e("lake", "build", "Rails.ModelValidation", chdir: ROOT)
      assert status.success?, build
      output, err, status = Open3.capture3("lake", "env", "lean", "--run", oracle, chdir: ROOT)
      assert status.success?, "#{output} #{err}"
      assert_equal probes.map { |row| row["saved"].to_s }, output.lines.map(&:strip)
      File.open(env, "a") { |f| f.puts 'class Ticket; def closed = false; end' }
      out, err, status = run_model(dir, "Ticket", attrs)
      assert_equal 1, status.exitstatus, err
      doc = JSON.parse(out)
      assert_equal "counterexample", doc["status"]
      assert_equal true, doc["interaction_probes"].first["saved"]
      assert_equal false, doc["interaction_probes"].first["expected_errors_observed"]
    end
  end

  def with_band(condition)
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |f|
        f.puts <<~APP
          class Band < ActiveRecord::Base
            validate do
              errors.add(:score, :excluded) if #{condition}
            end
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |f|
        f.puts 'ActiveRecord::Schema.define { create_table(:bands) { |t| t.integer :score; t.string :zone } }'
      end
      yield dir
    end
  end

  def test_compound_integer_bounds_have_independent_boundary_probes
    with_band('score > -3 && score <= 4 && score != 0 && zone == "north"') do |dir|
      report, code = discover(dir)
      band = report["models"].find { |row| row["model"] == "Band" }
      assert_equal 0, code, band.inspect
      probes = band.fetch("interaction_probes")
      north = probes.select { |p| p["input"]["zone"] == "north" }.to_h { |p| [p["input"]["score"], p["saved"]] }
      assert_equal({ -4 => true, -3 => true, -2 => false, -1 => false, 0 => true, 1 => false,
                     3 => false, 4 => false, 5 => true }, north)
      oracle = File.join(dir, "BandOracle.lean")
      File.write(oracle, <<~LEAN)
        import Rails.ModelValidation
        open Rails.ModelValidation
        def main : IO Unit := do
          for score in [-4, -3, -2, -1, 0, 1, 3, 4, 5] do
            IO.println (!acceptsAll [(.gt, -3), (.le, 4), (.ne, 0)] score)
      LEAN
      build, status = Open3.capture2e("lake", "build", "Rails.ModelValidation", chdir: ROOT)
      assert status.success?, build
      output, err, status = Open3.capture3("lake", "env", "lean", "--run", oracle, chdir: ROOT)
      assert status.success?, "#{output} #{err}"
      assert_equal north.sort.map { |_, saved| saved.to_s }, output.lines.map(&:strip)
      assert probes.any? { |p| p["input"]["zone"] != "north" && p["input"]["score"] == -2 && p["saved"] }
      require_relative "../lib/rails_formal/model_rule_query"
      query = RailsFormal::ModelRuleQuery
      attrs = { "score" => 2, "zone" => "north" }
      assert_equal false, query.answer(report.to_json, "Band", attrs, "business_norm")["answer"]
      assert_equal "unsupported", query.answer(report.to_json, "Band", attrs, "point_observation")["status"]
      assert_equal "unsupported", query.answer(report.to_json, "Band", attrs.merge("score" => nil), "business_norm")["status"]
      probes.delete_if { |p| p["input"]["score"] == 4 }
      assert_equal "unsupported", query.answer(report.to_json, "Band", attrs, "business_norm")["status"]
    end
  end

  def test_impossible_guard_and_nil_exception_are_not_verified
    with_band("score >= 6 && score < 6") do |dir|
      out, _, status = run_model(dir, "Band", { score: 4 })
      assert_equal 1, status.exitstatus
      assert_equal "unsupported", JSON.parse(out)["status"]
    end
    with_band("score >= 4") do |dir|
      out, _, status = run_model(dir, "Band", { score: nil })
      assert_equal 1, status.exitstatus
      assert_equal "unknown", JSON.parse(out)["status"]
    end
  end

  def test_generated_baseline_respects_multiple_guards_and_column_bounds
    with_band("score >= 0") do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |f|
        f.puts 'Band.validates :score, numericality: { greater_than: -10 }'
        f.puts 'Band.validate { errors.add(:score, :too_low) if score < -4 }'
      end
      report, = discover(dir)
      band = report["models"].find { |row| row["model"] == "Band" }
      assert_includes(-4..-1, band.dig("generated_attributes", "score"))
      assert_equal true, band.dig("baseline", "saved")
      assert_equal "unknown", band["status"]
      nil_probe = band["probes"].find { |probe| probe["input"].nil? }
      assert_equal "NoMethodError", nil_probe["exception"]
      assert_nil nil_probe["saved"]
      zero = band["probes"].find { |probe| probe["input"] == 0 }
      assert_equal [true, false], zero.values_at("predicted", "saved")
      assert band["interaction_probes"].all? { |probe| probe["predicted"] == probe["saved"] }
    end
  end

  def with_quota(condition)
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |f|
        f.puts <<~APP
          class Quota < ActiveRecord::Base
            self.table_name = "quotas"
            validate do
              errors.add(:requested, :invalid) if #{condition}
            end
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |f|
        f.puts 'ActiveRecord::Schema.define { create_table(:quotas) { |t| t.integer :requested; t.integer :available; t.boolean :override; t.string :state } }'
      end
      yield dir
    end
  end

  def test_cross_column_order_and_nested_disjunction
    with_quota('(requested > available && override == false) || state == "locked"') do |dir|
      report, code = discover(dir)
      row = report.fetch("models").find { |m| m["model"] == "Quota" }
      assert_equal 0, code, row.inspect
      probes = row.fetch("interaction_probes")
      signatures = probes.map do |probe|
        x = probe.fetch("input")
        order = x["requested"] <=> x["available"]
        locked = x["state"] == "locked"
        assert_equal !locked && (order <= 0 || x["override"]), probe["saved"], x.inspect
        [order, locked, x["override"]]
      end
      assert_empty [-1, 0, 1].product([true, false], [true, false]) - signatures
      oracle = File.join(dir, "QuotaOracle.lean")
      File.write(oracle, <<~LEAN)
        import Rails.ModelValidation
        open Rails.ModelValidation
        def policy : GuardExpr Nat := .either (.both (.atom 0) (.atom 1)) (.atom 2)
        def main : IO Unit := do
          for a in [0, 1] do
            for b in [0, 1] do
              for exempt in [false, true] do
                for locked in [false, true] do
                  let tests := fun key : Nat =>
                    match key with
                    | 0 => accepts .gt b a
                    | 1 => !exempt
                    | _ => locked
                  IO.println (!policy.eval tests)
      LEAN
      build, status = Open3.capture2e("lake", "build", "Rails.ModelValidation", chdir: ROOT)
      assert status.success?, build
      output, err, status = Open3.capture3("lake", "env", "lean", "--run", oracle, chdir: ROOT)
      assert status.success?, "#{output} #{err}"
      actual = probes.to_h do |probe|
        attrs = probe["input"]
        [[attrs["requested"], attrs["available"], attrs["override"], attrs["state"] == "locked"], probe["saved"]]
      end
      cells = [0, 1].product([0, 1], [false, true], [false, true])
      assert_equal cells.map { |cell| actual.fetch(cell).to_s }, output.lines.map(&:strip)
      require_relative "../lib/rails_formal/model_rule_query"
      input = { "requested" => 101, "available" => 100, "override" => false, "state" => "new" }
      ask = ->(attrs) { RailsFormal::ModelRuleQuery.answer(report.to_json, "Quota", attrs, "business_norm") }
      assert_equal false, ask.call(input)["answer"]
      assert_equal true, ask.call(input.merge("override" => true))["answer"]
      assert_equal true, ask.call(input.merge("requested" => 100))["answer"]
      assert_equal false, ask.call(input.merge("requested" => 99, "state" => "locked"))["answer"]
      probes.pop
      assert_equal "unsupported", ask.call(input)["status"]
    end
  end

  def test_unsupported_disjunct_or_impossible_relation_cannot_be_dropped
    ['requested > available || state.to_s.empty?', 'requested > available && available >= requested'].each do |condition|
      with_quota(condition) do |dir|
        out, err, status = run_model(dir, "Quota", { requested: 1, available: 2, state: "ok" })
        assert_equal 1, status.exitstatus, err
        assert_equal "unsupported", JSON.parse(out)["status"]
      end
    end
  end

  def test_comparison_validator_is_checked_in_both_directions
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |f|
        f.puts <<~APP
          class Window < ActiveRecord::Base
            validates :opening, comparison: { less_than_or_equal_to: :closing, greater_than: -2 }
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |f|
        f.puts 'ActiveRecord::Schema.define { create_table(:windows) { |t| t.integer :opening; t.integer :closing } }'
      end
      report, code = discover(dir)
      row = report.fetch("models").find { |m| m["model"] == "Window" }
      assert_equal 0, code, row.inspect
      assert_equal 2, row.fetch("interaction_rules").length
      errors = row.fetch("interaction_probes").flat_map do |probe|
        first, last = probe.fetch("input").values_at("opening", "closing")
        assert_equal(first <= last && first > -2, probe["saved"])
        Array(probe.dig("errors", "opening"))
      end
      assert_includes errors, "less_than_or_equal_to"
      assert_includes errors, "greater_than"
      require_relative "../lib/rails_formal/model_rule_query"
      query = RailsFormal::ModelRuleQuery
      attrs = { "opening" => 5, "closing" => 4 }
      assert_equal false, query.answer(report.to_json, "Window", attrs, "business_norm")["answer"]
      assert_equal true, query.answer(report.to_json, "Window", attrs.merge("closing" => 5), "business_norm")["answer"]
      assert_equal "unsupported", query.answer(report.to_json, "Window", attrs.merge("opening" => nil), "business_norm")["status"]
    end
  end

  def test_all_rails_comparisons_against_order_signs
    with_app do |dir|
      signs = { "less_than" => [-1], "less_than_or_equal_to" => [-1, 0], "greater_than" => [1],
                "greater_than_or_equal_to" => [0, 1], "equal_to" => [0], "other_than" => [-1, 1] }
      File.open(File.join(dir, "config/environment.rb"), "a") do |f|
        signs.keys.each_with_index do |op, i|
          f.puts "class Pair#{i} < ActiveRecord::Base"
          f.puts '  self.table_name = "pairs"'
          f.puts "  validates :a, comparison: { #{op}: :b }"
          f.puts "end"
        end
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |f|
        f.puts 'ActiveRecord::Schema.define { create_table(:pairs) { |t| t.integer :a; t.integer :b } }'
      end
      report, code = discover(dir)
      assert_equal 0, code, report["counts"].inspect
      signs.to_a.each_with_index do |(op, accepted), i|
        model = report["models"].find { |row| row["model"] == "Pair#{i}" }
        assert_equal 4, model["interaction_probes"].length
        model["interaction_probes"].each do |probe|
          a, b = probe["input"].values_at("a", "b")
          expected = accepted.include?(a <=> b)
          assert_equal expected, probe["saved"]
          assert_equal expected, probe["predicted"]
          assert_equal [op], probe.dig("errors", "a") unless expected
        end
      end
    end
  end

  def test_short_circuit_can_expose_null_comparison_in_another_guard
    with_quota('state == "locked" && requested > available') do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |f|
        f.puts 'Quota.validate { errors.add(:state, :disabled) if state == "locked" && override == true }'
      end
      out, err, status = run_model(dir, "Quota", { requested: nil, available: 1, state: "open", override: false })
      assert_equal 1, status.exitstatus, err
      row = JSON.parse(out)
      assert_equal "unknown", row["status"]
      assert row.dig("baseline", "saved")
      probe = row["interaction_probes"].find { |r| r["exception"] == "NoMethodError" }
      assert_equal "locked", probe.dig("input", "state")
      assert_nil probe["predicted"]
      assert_nil probe["saved"]
      assert probe["rolled_back"]
    end
  end

  def test_large_order_chain_replays_all_feasible_signatures
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |f|
        f.puts <<~APP
          class Sequence < ActiveRecord::Base
            validate do
              errors.add(:base, :unordered) if a > b || b > c || c > d || d > e || e > f
            end
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |f|
        f.puts 'ActiveRecord::Schema.define { create_table(:sequences) { |t| t.integer :a, :b, :c, :d, :e, :f } }'
      end
      report, code = discover(dir)
      row = report["models"].find { |m| m["model"] == "Sequence" }
      assert_equal 0, code, row["unsupported"].inspect
      probes = row.fetch("interaction_probes")
      assert_equal 243, probes.size
      coverage = row.fetch("interaction_rules").first.fetch("coverage")
      assert_equal "comparison_signatures", coverage.fetch("strategy")
      assert_equal 46_656, coverage.fetch("cartesian_size")
      assert_equal 243, coverage.fetch("representatives")
      probes.each do |p|
        values = p.fetch("input").values_at(*%w[a b c d e f])
        assert_equal values.sort == values, p["saved"]
        assert p["rolled_back"]
      end
      oracle = File.join(dir, "ChainOracle.lean")
      File.write(oracle, <<~LEAN)
        import Rails.ModelValidation
        open Rails.ModelValidation
        def main : IO Unit := do
          let expr : GuardExpr Nat := .either (.atom 0) (.either (.atom 1) (.either (.atom 2) (.either (.atom 3) (.atom 4))))
          for n in [0:243] do
            let step := fun i : Nat => Int.ofNat ((n / (3 ^ i)) % 3) - 1
            let tests := fun i : Nat => accepts .gt 0 (step i)
            IO.println (!expr.eval tests)
      LEAN
      build, status = Open3.capture2e("lake", "build", "Rails.ModelValidation", chdir: ROOT)
      assert status.success?, build
      output, err, status = Open3.capture3("lake", "env", "lean", "--run", oracle, chdir: ROOT)
      assert status.success?, "#{output} #{err}"
      results = probes.to_h do |probe|
        values = probe["input"].values_at(*%w[a b c d e f])
        index = values.each_cons(2).with_index.sum { |(a, b), i| ((a <=> b) + 1) * 3**i }
        [index, probe["saved"].to_s]
      end
      assert_equal (0...243).map { |n| results.fetch(n) }, output.lines.map(&:strip)
      require_relative "../lib/rails_formal/model_rule_query"
      attrs = %w[a b c d e f].zip([11, 12, 13, 13, 14, 20]).to_h
      query = -> { RailsFormal::ModelRuleQuery.answer(report.to_json, "Sequence", attrs, "business_norm") }
      assert_equal true, query.call["answer"]
      attrs["e"] = 30
      assert_equal false, query.call["answer"]
      coverage["representatives"] = 242
      assert_equal "unsupported", query.call["status"]
      coverage["representatives"] = 243
      probes.pop
      assert_equal "unsupported", query.call["status"]
    end
  end

  def test_uniqueness_exclusion_and_absence_replay_against_runtime
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~'APP'
          class Account < ActiveRecord::Base
            validates :code, uniqueness: true
            validates :zone, exclusion: { in: %w[blocked] }
            validates :note, absence: true
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts <<~'SCHEMA'
          ActiveRecord::Schema.define do
            create_table :accounts do |t|
              t.string :code, null: false
              t.string :zone, null: false
              t.string :note
            end
          end
        SCHEMA
      end
      report, code = discover(dir)
      row = report.fetch("models").find { |m| m["model"] == "Account" }
      assert_equal 0, code, row.inspect
      duplicates = row.fetch("uniqueness_probes").select { |p| p.dig("input", "code") == row.dig("generated_attributes", "code") }
      refute_empty duplicates
      assert duplicates.all? { |p| p["saved"] == false && p["predicted"] == false }
      zone = row.fetch("probes").select { |p| p["attribute"] == "zone" }.to_h { |p| [p["input"], p["saved"]] }
      assert_equal false, zone.fetch("blocked")
      note = row.fetch("probes").select { |p| p["attribute"] == "note" }.to_h { |p| [p["input"], p["saved"]] }
      assert_equal true, note.fetch(nil)
      assert_equal false, note.fetch("x")
    end
  end

  def test_boolean_conditional_uniqueness_is_checked_for_create_and_update
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~APP
          class ConditionalUniqueAccount < ActiveRecord::Base
            validates :if_code, uniqueness: true, if: :enforce_if_code
            validates :unless_code, uniqueness: true, unless: :skip_unless_code
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts <<~SCHEMA
          ActiveRecord::Schema.define do
            create_table :conditional_unique_accounts do |t|
              t.string :if_code, null: false
              t.boolean :enforce_if_code, default: false, null: false
              t.string :unless_code, null: false
              t.boolean :skip_unless_code, default: false, null: false
            end
          end
        SCHEMA
      end
      report, code = discover(dir)
      row = report.fetch("models").find { |model| model["model"] == "ConditionalUniqueAccount" }
      assert_equal 0, code, row.inspect
      assert_equal "matched_on_probes", row.fetch("status"), row.inspect
      assert_empty row.fetch("unsupported")

      {
        "if_code" => ["enforce_if_code", true],
        "unless_code" => ["skip_unless_code", false]
      }.each do |attribute, (condition, active_value)|
        rule = row.fetch("uniqueness_rules").find { |candidate| candidate.fetch("columns") == [attribute] }
        refute_nil rule, attribute
        assert_equal [{ "attribute" => condition, "truthy" => active_value,
                        "falsey_value" => false, "truthy_value" => true }], rule.fetch("conditions")
        probes = row.fetch("uniqueness_probes").select { |probe| probe.dig("rule", "columns") == [attribute] }
        occupied = row.dig("generated_attributes", attribute)
        active_duplicate = probes.find do |probe|
          probe.dig("input", attribute) == occupied && probe.dig("input", condition) == active_value
        end
        skipped_duplicate = probes.find do |probe|
          probe.dig("input", attribute) == occupied && probe.dig("input", condition) != active_value
        end
        refute_nil active_duplicate, [attribute, probes].inspect
        refute_nil skipped_duplicate, [attribute, probes].inspect
        assert_equal [false, false], [active_duplicate.fetch("saved"), active_duplicate.fetch("predicted")]
        assert_equal [true, true], [skipped_duplicate.fetch("saved"), skipped_duplicate.fetch("predicted")]

        updates = row.fetch("uniqueness_update_probes").select do |probe|
          probe.dig("rule", "columns") == [attribute]
        end
        same_owner = updates.find { |probe| probe["case"] == "same_owner" }
        other_owner = updates.find { |probe| probe["case"] == "other_owner" }
        refute_nil same_owner, [attribute, updates].inspect
        refute_nil other_owner, [attribute, updates].inspect
        assert_equal [true, true], [same_owner.fetch("saved"), same_owner.fetch("predicted")]
        assert_equal [false, false], [other_owner.fetch("saved"), other_owner.fetch("predicted")]
      end

      build, build_status = Open3.capture2e("lake", "build", "Rails.ModelValidation", chdir: ROOT)
      assert build_status.success?, build
      oracle = File.join(dir, "ConditionalUniquenessOracle.lean")
      File.write(oracle, <<~LEAN)
        import Rails.ModelValidation
        #print axioms Rails.ModelValidation.if_all_conditions_reject_duplicate
        #print axioms Rails.ModelValidation.if_failed_condition_allows_duplicate
        #print axioms Rails.ModelValidation.unless_all_conditions_reject_duplicate
        #print axioms Rails.ModelValidation.unless_failed_condition_allows_duplicate
      LEAN
      output, err, lean_status = Open3.capture3("lake", "env", "lean", oracle, chdir: ROOT)
      output = [output, err].join
      assert lean_status.success?, "#{err}\n#{output}"
      %w[if_all_conditions_reject_duplicate if_failed_condition_allows_duplicate
         unless_all_conditions_reject_duplicate unless_failed_condition_allows_duplicate].each do |name|
        assert_includes output, "#{name}' depends on axioms:"
      end
      refute_includes output, "sorryAx"
    end
  end

  def test_conditional_uniqueness_shared_opposite_condition_is_not_overwritten
    with_app do |dir|
      File.write(File.join(dir, "config/environment.rb"), <<~'APP')
        require "active_record"
        ActiveRecord::Base.establish_connection(ENV.fetch("DATABASE_URL"))
        class ConflictingConditionalUnique < ActiveRecord::Base
          validates :if_code, uniqueness: true, if: :enabled
          validates :unless_code, uniqueness: true, unless: :enabled
        end
      APP
      File.write(File.join(dir, "db/schema.rb"), <<~'SCHEMA')
        ActiveRecord::Schema.define do
          create_table :conflicting_conditional_uniques do |t|
            t.string :if_code, null: false
            t.string :unless_code, null: false
            t.boolean :enabled, default: false, null: false
          end
        end
      SCHEMA

      report, code = discover(dir)
      row = report.fetch("models").find { |model| model.fetch("model") == "ConflictingConditionalUnique" }
      assert_equal 0, code, row.inspect
      assert_equal "matched_on_probes", row.fetch("status"), row.inspect
      assert_empty row.fetch("unsupported")

      probes_for = ->(attribute) do
        row.fetch("uniqueness_probes").select { |probe| probe.dig("rule", "columns") == [attribute] }
      end
      active_if_duplicate = probes_for.call("if_code").find do |probe|
        probe.dig("input", "enabled") == true &&
          probe.dig("input", "if_code") == row.dig("generated_attributes", "if_code")
      end
      inactive_if_duplicate = probes_for.call("if_code").find do |probe|
        probe.dig("input", "enabled") == false &&
          probe.dig("input", "if_code") == row.dig("generated_attributes", "if_code")
      end
      refute_nil active_if_duplicate, probes_for.call("if_code").inspect
      refute_nil inactive_if_duplicate, probes_for.call("if_code").inspect
      assert_equal [false, false], [active_if_duplicate.fetch("saved"), active_if_duplicate.fetch("predicted")]
      assert_equal [true, true], [inactive_if_duplicate.fetch("saved"), inactive_if_duplicate.fetch("predicted")]

      active_unless_duplicate = probes_for.call("unless_code").find do |probe|
        probe.dig("input", "enabled") == false &&
          probe.dig("input", "unless_code") == row.dig("generated_attributes", "unless_code")
      end
      inactive_unless_duplicate = probes_for.call("unless_code").find do |probe|
        probe.dig("input", "enabled") == true &&
          probe.dig("input", "unless_code") == row.dig("generated_attributes", "unless_code")
      end
      refute_nil active_unless_duplicate, probes_for.call("unless_code").inspect
      refute_nil inactive_unless_duplicate, probes_for.call("unless_code").inspect
      assert_equal [false, false], [active_unless_duplicate.fetch("saved"), active_unless_duplicate.fetch("predicted")]
      assert_equal [true, true], [inactive_unless_duplicate.fetch("saved"), inactive_unless_duplicate.fetch("predicted")]
    end
  end

  def test_format_validator_replays_matching_and_rejecting_strings
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts 'class Badge < ActiveRecord::Base; validates :code, format: { with: /\ABDG-/ }; end'
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts 'ActiveRecord::Schema.define { create_table(:badges) { |t| t.string :code, null: false } }'
      end
      report, code = discover(dir)
      row = report.fetch("models").find { |m| m["model"] == "Badge" }
      assert_equal 0, code, row.inspect
      assert_equal "matched_on_probes", row.fetch("status"), row.inspect
      assert_empty row.fetch("unsupported")
      rule = row.fetch("rules").find { |candidate| candidate["kind"] == "anchored_format" }
      refute_nil rule
      assert_equal "BDG-", rule.fetch("prefix")
      probes = row.fetch("probes").select { |p| p["attribute"] == "code" }.to_h { |p| [p["input"], p["saved"]] }
      assert_equal true, probes.fetch("BDG-sample")
      assert_equal false, probes.fetch("!sample")
      assert_equal false, probes.fetch("")
      assert_equal false, probes.fetch(nil)
    end
  end

  def test_format_validator_preserves_multiline_and_extended_regexp_options
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~'APP'
          class FormattedRecord < ActiveRecord::Base
            validates :multiline_code, format: { with: /\Afirst.second\z/m }, allow_blank: true
            validates :extended_code, format: { with: /\A [A-Z] [0-9]+ \z/x }, allow_blank: true
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts 'ActiveRecord::Schema.define { create_table(:formatted_records) { |t| t.string :multiline_code; t.string :extended_code } }'
      end
      report, code = discover(dir)
      row = report.fetch("models").find { |model| model["model"] == "FormattedRecord" }
      assert_equal 1, code, row.inspect
      assert_equal "unsupported", row.fetch("status")
      assert_equal %w[extended_code multiline_code],
                   row.fetch("unsupported").map { |entry| entry["attribute"] }.sort
      assert row.fetch("unsupported").all? { |entry| entry["kind"] == "format" }
    end
  end

  def test_format_validator_supports_without_pattern
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts 'class SafeBadge < ActiveRecord::Base; validates :code, format: { without: /blocked/i }; end'
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts 'ActiveRecord::Schema.define { create_table(:safe_badges) { |t| t.string :code } }'
      end
      report, code = discover(dir)
      row = report.fetch("models").find { |model| model["model"] == "SafeBadge" }
      assert_equal 1, code, row.inspect
      assert_equal "unsupported", row.fetch("status")
      assert_equal [{ "attribute" => "code", "kind" => "format" }], row.fetch("unsupported")
    end
  end

  def test_anchored_format_prefix_and_suffix_validators_replay_on_probes
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~'APP'
          class Invoice < ActiveRecord::Base
            validates :code, format: { with: /\AINV-/ }
            validates :suffix_code, format: { with: /-END\z/, allow_blank: true }
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts <<~'SCHEMA'
          ActiveRecord::Schema.define do
            create_table :invoices do |t|
              t.string :code, null: false
              t.string :suffix_code
            end
          end
        SCHEMA
      end
      report, code = discover(dir)
      row = report.fetch("models").find { |model| model["model"] == "Invoice" }
      assert_equal 0, code, row.inspect
      assert_equal "matched_on_probes", row.fetch("status"), row.inspect
      assert_empty row.fetch("unsupported")
      rules = row.fetch("rules").select { |rule| rule["kind"] == "anchored_format" }
      assert_equal %w[code suffix_code], rules.map { |rule| rule["attribute"] }.sort
      prefix_rule = rules.find { |rule| rule["attribute"] == "code" }
      assert_equal "INV-", prefix_rule.fetch("prefix")
      assert_equal false, prefix_rule.fetch("allow_nil")
      assert_equal false, prefix_rule.fetch("allow_blank")
      suffix_rule = rules.find { |rule| rule["attribute"] == "suffix_code" }
      assert_equal "-END", suffix_rule.fetch("suffix")
      assert_equal false, suffix_rule.fetch("allow_nil")
      assert_equal true, suffix_rule.fetch("allow_blank")
      assert row.fetch("probes").all? { |probe| probe.fetch("rolled_back") == true }
      assert_empty row.fetch("probes").select { |probe| probe["saved"] != probe["predicted"] }

      prefix_probes = row.fetch("probes").select { |probe| probe["attribute"] == "code" }
                         .to_h { |probe| [probe["input"], probe["saved"]] }
      assert_equal true, prefix_probes.fetch("INV-sample")
      assert_equal false, prefix_probes.fetch("!sample")
      assert_equal false, prefix_probes.fetch("")
      assert_equal false, prefix_probes.fetch(nil)
      suffix_probes = row.fetch("probes").select { |probe| probe["attribute"] == "suffix_code" }
                         .to_h { |probe| [probe["input"], probe["saved"]] }
      assert_equal true, suffix_probes.fetch("sample-END")
      assert_equal false, suffix_probes.fetch("sample!")
      assert_equal true, suffix_probes.fetch("")
      assert_equal true, suffix_probes.fetch(nil)
    end
  end

  def test_anchored_format_rejects_complex_regexp_as_unsupported
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~'APP'
          class ComplexCode < ActiveRecord::Base
            self.table_name = "complex_codes"
            validates :code, format: { with: /\A[a-z]+\d+\z/i }
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts 'ActiveRecord::Schema.define { create_table(:complex_codes) { |t| t.string :code } }'
      end
      report, code = discover(dir)
      row = report.fetch("models").find { |model| model["model"] == "ComplexCode" }
      assert_equal 1, code, row.inspect
      assert_equal "unsupported", row.fetch("status")
      assert_equal [{ "attribute" => "code", "kind" => "format" }], row.fetch("unsupported")
      refute row.fetch("rules").any? { |rule| rule["kind"] == "anchored_format" }
    end
  end

  def test_conditional_validator_stays_unsupported
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts 'class Ticket < ActiveRecord::Base; validates :code, presence: true, if: :code?; end'
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts 'ActiveRecord::Schema.define { create_table(:tickets) { |t| t.string :code } }'
      end
      report, code = discover(dir)
      assert_equal 1, code
      row = report.fetch("models").find { |m| m["model"] == "Ticket" }
      assert_equal "unsupported", row["status"]
      assert_equal "conditional", row.fetch("unsupported").first["reason"]
    end
  end

  def test_nullable_string_condition_controls_uniqueness_on_create_and_update
    with_app do |dir|
      File.write(File.join(dir, "config/environment.rb"), <<~'APP')
        require "active_record"
        ActiveRecord::Base.establish_connection(ENV.fetch("DATABASE_URL"))
        class StringConditionUnique < ActiveRecord::Base
          validates :code, uniqueness: true, if: :mode
        end
      APP
      File.write(File.join(dir, "db/schema.rb"), <<~'SCHEMA')
        ActiveRecord::Schema.define do
          create_table :string_condition_uniques do |t|
            t.string :mode
            t.string :code, null: false
          end
        end
      SCHEMA

      report, status = discover(dir)
      row = report.fetch("models").find { |model| model.fetch("model") == "StringConditionUnique" }
      assert_equal 0, status, report.inspect
      report = row
      assert_equal "matched_on_probes", report.fetch("status"), report.inspect
      rule = report.fetch("uniqueness_rules").fetch(0)
      assert_equal [{ "attribute" => "mode", "truthy" => true,
                      "falsey_value" => nil, "truthy_value" => "" }], rule.fetch("conditions")
      occupied = report.dig("generated_attributes", "code")
      probes = report.fetch("uniqueness_probes").select do |probe|
        probe.dig("input", "code") == occupied
      end
      active_duplicate = probes.find { |probe| probe.dig("input", "mode") == "" }
      skipped_duplicate = probes.find { |probe| probe.dig("input", "mode").nil? }
      assert_equal [false, false], [active_duplicate.fetch("saved"), active_duplicate.fetch("predicted")]
      assert_equal [true, true], [skipped_duplicate.fetch("saved"), skipped_duplicate.fetch("predicted")]
      other_owner = report.fetch("uniqueness_update_probes").find do |probe|
        probe.fetch("case") == "other_owner" && probe.dig("changes", "mode") == ""
      end
      assert_equal [false, false], [other_owner.fetch("saved"), other_owner.fetch("predicted")]
      assert_equal true, other_owner.fetch("rolled_back")
    end
  end

  def test_comparison_validator_with_boolean_if_and_unless_conditions_is_replayed
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~APP
          class ConditionalComparison < ActiveRecord::Base
            validates_comparison_of :strict_units, greater_than: 4, if: :strict_mode
            validates_comparison_of :optional_units, less_than_or_equal_to: 12, unless: :skip_limit
            validates_comparison_of :array_if_units, greater_than: 4, if: [:first_mode, :second_mode]
            validates_comparison_of :array_unless_units, less_than_or_equal_to: 12, unless: [:skip_first, :skip_second]
            validates_comparison_of :integer_guarded_units, greater_than: 4, if: :integer_mode
            validates :text_guarded_code, presence: true, unless: :text_mode
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts <<~SCHEMA
          ActiveRecord::Schema.define do
            create_table :conditional_comparisons do |t|
              t.boolean :strict_mode, default: false
              t.integer :strict_units
              t.boolean :skip_limit, default: false
              t.integer :optional_units
              t.boolean :first_mode, default: false
              t.boolean :second_mode, default: false
              t.integer :array_if_units
              t.boolean :skip_first, default: false
              t.boolean :skip_second, default: false
              t.integer :array_unless_units
              t.integer :integer_mode
              t.integer :integer_guarded_units
              t.string :text_mode
              t.string :text_guarded_code
            end
          end
        SCHEMA
      end
      attrs = {
        strict_mode: true, strict_units: 5, skip_limit: false, optional_units: 12,
        first_mode: true, second_mode: true, array_if_units: 5,
        skip_first: false, skip_second: false, array_unless_units: 12,
        integer_mode: 0, integer_guarded_units: 5, text_mode: "", text_guarded_code: nil
      }
      out, err, status = run_model(dir, "ConditionalComparison", attrs)
      row = JSON.parse(out)
      assert_equal 0, status.exitstatus, "#{err} #{row.inspect}"
      assert_equal "matched_on_probes", row.fetch("status"), row.inspect
      assert_empty row.fetch("unsupported")
      assert_equal 5, row.fetch("interaction_rules").length

      probes = row.fetch("interaction_probes")
      strict_invalid = probes.find do |probe|
        probe.dig("input", "strict_mode") == true && probe.dig("input", "strict_units") == 4
      end
      strict_skipped = probes.find do |probe|
        probe.dig("input", "strict_mode") == false && probe.dig("input", "strict_units") == 4
      end
      optional_invalid = probes.find do |probe|
        probe.dig("input", "skip_limit") == false && probe.dig("input", "optional_units") == 13
      end
      optional_skipped = probes.find do |probe|
        probe.dig("input", "skip_limit") == true && probe.dig("input", "optional_units") == 13
      end
      assert_equal [false, false], [strict_invalid.fetch("saved"), strict_invalid.fetch("predicted")]
      assert_equal [true, true], [strict_skipped.fetch("saved"), strict_skipped.fetch("predicted")]
      assert_equal [false, false], [optional_invalid.fetch("saved"), optional_invalid.fetch("predicted")]
      assert_equal [true, true], [optional_skipped.fetch("saved"), optional_skipped.fetch("predicted")]
      array_if = probes.find do |probe|
        probe.dig("input", "first_mode") == true && probe.dig("input", "second_mode") == true &&
          probe.dig("input", "array_if_units") == 4
      end
      array_if_skipped = probes.find do |probe|
        probe.dig("input", "first_mode") == true && probe.dig("input", "second_mode") == false &&
          probe.dig("input", "array_if_units") == 4
      end
      array_unless = probes.find do |probe|
        probe.dig("input", "skip_first") == false && probe.dig("input", "skip_second") == false &&
          probe.dig("input", "array_unless_units") == 13
      end
      array_unless_skipped = probes.find do |probe|
        probe.dig("input", "skip_first") == false && probe.dig("input", "skip_second") == true &&
          probe.dig("input", "array_unless_units") == 13
      end
      assert_equal [false, false], [array_if.fetch("saved"), array_if.fetch("predicted")]
      assert_equal [true, true], [array_if_skipped.fetch("saved"), array_if_skipped.fetch("predicted")]
      assert_equal [false, false], [array_unless.fetch("saved"), array_unless.fetch("predicted")]
      assert_equal [true, true], [array_unless_skipped.fetch("saved"), array_unless_skipped.fetch("predicted")]

      integer_zero_is_truthy = probes.find do |probe|
        probe.dig("input", "integer_mode") == 0 && probe.dig("input", "integer_guarded_units") == 4
      end
      integer_nil_is_falsey = probes.find do |probe|
        probe.dig("input", "integer_mode").nil? && probe.dig("input", "integer_guarded_units") == 4
      end
      assert_equal [false, false], [integer_zero_is_truthy.fetch("saved"), integer_zero_is_truthy.fetch("predicted")]
      assert_equal [true, true], [integer_nil_is_falsey.fetch("saved"), integer_nil_is_falsey.fetch("predicted")]
      text_empty_is_truthy = row.fetch("probes").find do |probe|
        probe["attribute"] == "text_mode" && probe["input"] == ""
      end
      text_nil_is_falsey = row.fetch("probes").find do |probe|
        probe["attribute"] == "text_mode" && probe["input"].nil?
      end
      assert_equal [true, true], [text_empty_is_truthy.fetch("saved"), text_empty_is_truthy.fetch("predicted")]
      assert_equal [false, false], [text_nil_is_falsey.fetch("saved"), text_nil_is_falsey.fetch("predicted")], text_nil_is_falsey.inspect

      build, build_status = Open3.capture2e("lake", "build", "Rails.ModelValidation", chdir: ROOT)
      assert build_status.success?, build
      oracle = File.join(dir, "ConditionalComparisonOracle.lean")
      File.write(oracle, <<~LEAN)
        import Rails.ModelValidation
        open Rails.ModelValidation
        #print axioms Rails.ModelValidation.if_false_skips_comparison
        #print axioms Rails.ModelValidation.unless_true_skips_comparison
        #print axioms Rails.ModelValidation.if_true_enforces_comparison
        #print axioms Rails.ModelValidation.unless_false_enforces_comparison
        #print axioms Rails.ModelValidation.if_all_conditions_enforce_comparison
        #print axioms Rails.ModelValidation.if_failed_condition_skips_comparison
        #print axioms Rails.ModelValidation.unless_all_conditions_enforce_comparison
        #print axioms Rails.ModelValidation.unless_failed_condition_skips_comparison
        #print axioms Rails.ModelValidation.if_integer_zero_condition_applies
        #print axioms Rails.ModelValidation.unless_nil_condition_applies
        #print axioms Rails.ModelValidation.unless_empty_string_condition_skips
        def main : IO Unit := do
          for enabled in [false, true] do
            for isUnless in [false, true] do
              for x in [3, 4, 5] do
                IO.println (conditionalComparisonAccepts enabled isUnless .gt 4 x)
      LEAN
      output, err, lean_status = Open3.capture3("lake", "env", "lean", "--run", oracle, chdir: ROOT)
      output = [output, err].join
      assert lean_status.success?, "#{err}\n#{output}"
      %w[if_false_skips_comparison unless_true_skips_comparison if_true_enforces_comparison
         unless_false_enforces_comparison if_all_conditions_enforce_comparison if_failed_condition_skips_comparison
         unless_all_conditions_enforce_comparison unless_failed_condition_skips_comparison].each do |name|
        assert_includes output, "#{name}' depends on axioms: [propext]"
      end
      %w[if_integer_zero_condition_applies unless_nil_condition_applies unless_empty_string_condition_skips].each do |name|
        assert_includes output, "#{name}' does not depend on any axioms"
      end
      refute_includes output, "sorryAx"
      refute_includes output, "Classical.choice"
      rows = output.lines.last(12).map(&:strip)
      assert_equal [true, true, true, false, false, true, false, false, true, true, true, true].map(&:to_s), rows
    end
  end

  def test_schema_loads_from_migrations_when_schema_rb_is_absent
    Dir.mktmpdir do |dir|
      %w[Gemfile Gemfile.lock].each { |file| FileUtils.cp(File.join(EXAMPLE, file), dir) }
      %w[config db].each { |folder| Dir.mkdir(File.join(dir, folder)) }
      FileUtils.mkdir_p(File.join(dir, "db/migrate"))
      File.write(File.join(dir, "config/environment.rb"), <<~'APP')
        require "active_record"
        ActiveRecord::Base.establish_connection(ENV.fetch("DATABASE_URL"))
        class Bin < ActiveRecord::Base
          validates :label, presence: true
        end
      APP
      File.write(File.join(dir, "db/migrate/20261219000001_create_bins.rb"), <<~'MIG')
        class CreateBins < ActiveRecord::Migration[8.0]
          def change
            create_table :bins do |t|
              t.string :label, null: false
            end
          end
        end
      MIG
      report, code = discover(dir)
      row = report.fetch("models").find { |m| m["model"] == "Bin" }
      assert_equal 0, code, report.inspect
      assert_equal "matched_on_probes", row["status"]
    end
  end

  def test_reports_coverage_limit_separately_from_contradiction
    with_app do |dir|
      names = 13.times.map { |i| "flag_#{i}" }
      File.open(File.join(dir, "config/environment.rb"), "a") do |f|
        f.puts "class Switchboard < ActiveRecord::Base", "  validate do"
        f.puts "    errors.add(:base, :active) if " + names.map { |name| "#{name} == true" }.join(" || ")
        f.puts "  end", "end"
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |f|
        f.puts "ActiveRecord::Schema.define do", "  create_table :switchboards do |t|"
        names.each { |name| f.puts "    t.boolean :#{name}" }
        f.puts "  end", "end"
      end
      report, code = discover(dir)
      assert_equal 1, code
      row = report["models"].find { |m| m["model"] == "Switchboard" }
      assert_equal "unsupported", row["status"]
      assert_empty row["interaction_probes"]
      reason = row["unsupported"].first
      assert_equal "comparison_signature_limit", reason["reason"]
      assert_equal 8192, reason["cartesian_size"]
      assert_equal 4096, reason["limit"]
    end
  end

  def test_rails_example_unauthenticated_routes_are_observed_and_auth_skip_is_not_full_verification
    report, code = discover(EXAMPLE)
    assert_equal 0, code, report.inspect
    replay = report.fetch("request_replay")
    refute_empty replay.fetch("probes")
    create = replay.fetch("probes").find { |probe| probe["path"] == "/leave/requests" && probe["verb"] == "POST" }
    balance = replay.fetch("probes").find { |probe| probe["path"] == "/leave/balance" && probe["verb"] == "GET" }
    refute_nil create, replay.inspect
    refute_nil balance, replay.inspect
    assert_equal 401, create["status"]
    assert_equal 401, balance["status"]
    assert_equal "matched_on_probes", replay["status"]
    refute_equal "observed", replay["status"]
    authenticated = replay.fetch("authenticated_replay")
    assert_equal "matched_on_probes", authenticated["status"]
    labels = authenticated.fetch("probes").to_h { |probe| [probe["label"], probe] }
    assert_equal 201, labels.fetch("member_create")["status"]
    assert_equal 403, labels.fetch("owner_self_approval")["status"]
    assert_equal 403, labels.fetch("cross_department_approval")["status"]
    assert_equal 200, labels.fetch("manager_approval")["status"]
    assert_equal 1, labels.fetch("manager_approval")["body"]["leave_used"]
    assert_equal 200, labels.fetch("manager_approval_retry")["status"]
    assert_equal 1, labels.fetch("leave_used_after_retry")["observed"]
    assert_equal 200, labels.fetch("member_balance")["status"]
    assert_equal 3, labels.fetch("member_balance")["body"]["remaining_days"]
    assert_equal 3, labels.fetch("member_balance")["body"]["carryover_days"]
    assert_equal 200, labels.fetch("manager_view_balance")["status"]
    assert_equal 3, labels.fetch("manager_view_balance")["body"]["remaining_days"]
    assert_equal 404, labels.fetch("foreign_view_balance")["status"]
    unrouted = replay.fetch("unrouted_actions")
    assert_empty unrouted
    refute_includes unrouted, "payroll#calculate"
    refute_includes unrouted, "documents#perform"
    refute_includes unrouted, "leave_requests#create"
    refute_includes unrouted, "leave_requests#approve"
    payroll = replay.fetch("probes").find { |probe| probe["path"] == "/payroll/calculate" && probe["verb"] == "POST" }
    documents = replay.fetch("probes").find { |probe| probe["path"] == "/documents/perform" && probe["verb"] == "POST" }
    refute_nil payroll, replay.inspect
    refute_nil documents, replay.inspect
    assert_equal 401, payroll["status"]
    assert_equal 401, documents["status"]
    assert_equal 403, labels.fetch("member_payroll")["status"]
    assert_equal 403, labels.fetch("eng_manager_payroll")["status"]
    assert_equal 200, labels.fetch("finance_manager_payroll")["status"]
    assert_equal 145_000, labels.fetch("finance_manager_payroll")["body"]["gross_pay"]
    assert_equal 29_000, labels.fetch("finance_manager_payroll")["body"]["tax_amount"]
    assert_equal 101_000, labels.fetch("finance_manager_payroll")["body"]["net_pay"]
    assert_equal 200, labels.fetch("finance_member_read_document")["status"]
    assert_equal 404, labels.fetch("eng_member_read_document")["status"]
    assert_equal 200, labels.fetch("finance_manager_approve_document")["status"]
    assert_equal 403, labels.fetch("finance_manager_over_limit_document")["status"]
    assert_equal 201, labels.fetch("memory_member_create")["status"]
    assert_equal "pending", labels.fetch("memory_member_create")["body"]["status"]
    assert_equal 403, labels.fetch("memory_manager_create")["status"]
    assert_equal 422, labels.fetch("memory_over_balance_create")["status"]
    assert_equal 403, labels.fetch("memory_owner_self_approval")["status"]
    assert_equal 404, labels.fetch("memory_cross_department_approval")["status"]
    assert_equal 200, labels.fetch("memory_manager_approval")["status"]
    assert_equal 2, labels.fetch("memory_manager_approval")["body"]["leave_used"]
    assert_equal 2, labels.fetch("memory_leave_used_after_retry")["observed"]
    assert_equal "matched_on_probes", report["application_verification"]
    refute_equal "incomplete", report["application_verification"]

    Dir.mktmpdir do |dir|
      FileUtils.cp_r(Dir.glob(File.join(EXAMPLE, "*")), dir)
      path = File.join(dir, "app/controllers/rails_leave_requests_controller.rb")
      File.write(path, File.read(path).sub("head :unauthorized unless current_user", "nil"))
      mutated, mutated_code = discover(dir)
      mutated_create = mutated.dig("request_replay", "probes").find { |probe| probe["path"] == "/leave/requests" && probe["verb"] == "POST" }
      refute_nil mutated_create, mutated.inspect
      refute_equal 401, mutated_create["status"]
      refute_equal "matched_on_probes", mutated.dig("request_replay", "status")
      assert_equal "incomplete", mutated["application_verification"]
      refute_equal 0, mutated_code if mutated["status"] != "matched_on_probes"
    end

    Dir.mktmpdir do |dir|
      FileUtils.cp_r(Dir.glob(File.join(EXAMPLE, "*")), dir)
      path = File.join(dir, "app/controllers/rails_leave_requests_controller.rb")
      File.write(path, File.read(path).sub("return head :forbidden unless leave_authorized?(Authorization::LeaveAction::Approve.new, owner)", "nil"))
      mutated, = discover(dir)
      owner = mutated.dig("request_replay", "authenticated_replay", "probes").find { |probe| probe["label"] == "owner_self_approval" }
      refute_nil owner, mutated.inspect
      refute_equal 403, owner["status"]
      assert_equal "counterexample", mutated.dig("request_replay", "authenticated_replay", "status")
      refute_equal "matched_on_probes", mutated.dig("request_replay", "authenticated_replay", "status")
      assert_equal "incomplete", mutated["application_verification"]
    end

    Dir.mktmpdir do |dir|
      FileUtils.cp_r(Dir.glob(File.join(EXAMPLE, "*")), dir)
      path = File.join(dir, "app/controllers/leave_requests_controller.rb")
      File.write(path, File.read(path).sub(
        "remaining = PaidLeave.remaining_leave(owner.annual_leave_total, owner.leave_used)",
        "remaining = owner.annual_leave_total"
      ))
      mutated, = discover(dir)
      balance = mutated.dig("request_replay", "authenticated_replay", "probes").find { |probe| probe["label"] == "member_balance" }
      refute_nil balance, mutated.inspect
      refute_equal 3, balance.dig("body", "remaining_days")
      assert_equal "counterexample", mutated.dig("request_replay", "authenticated_replay", "status")
      refute_equal "matched_on_probes", mutated.dig("request_replay", "authenticated_replay", "status")
      assert_equal "incomplete", mutated["application_verification"]
    end

    Dir.mktmpdir do |dir|
      FileUtils.cp_r(Dir.glob(File.join(EXAMPLE, "*")), dir)
      path = File.join(dir, "app/controllers/payroll_controller.rb")
      source = File.read(path)
      source = source.gsub("unless Authorization.authorize(", "unless true || Authorization.authorize(")
      File.write(path, source)
      mutated, = discover(dir)
      member_payroll = mutated.dig("request_replay", "authenticated_replay", "probes").find { |probe| probe["label"] == "member_payroll" }
      refute_nil member_payroll, mutated.inspect
      refute_equal 403, member_payroll["status"]
      assert_equal "counterexample", mutated.dig("request_replay", "authenticated_replay", "status")
      refute_equal "matched_on_probes", mutated.dig("request_replay", "authenticated_replay", "status")
      assert_equal "incomplete", mutated["application_verification"]
    end

    Dir.mktmpdir do |dir|
      FileUtils.cp_r(Dir.glob(File.join(EXAMPLE, "*")), dir)
      path = File.join(dir, "app/controllers/leave_requests_controller.rb")
      File.write(path, File.read(path).sub(
        "return render_leave_denied(:request, owner) unless leave_allowed?(:request, owner)",
        "nil"
      ))
      mutated, = discover(dir)
      manager_create = mutated.dig("request_replay", "authenticated_replay", "probes").find { |probe| probe["label"] == "memory_manager_create" }
      refute_nil manager_create, mutated.inspect
      refute_equal 403, manager_create["status"]
      assert_equal "counterexample", mutated.dig("request_replay", "authenticated_replay", "status")
      refute_equal "matched_on_probes", mutated.dig("request_replay", "authenticated_replay", "status")
      assert_equal "incomplete", mutated["application_verification"]
    end
  end

  def test_consumer_without_environment_replays_models_but_stays_incomplete
    consumer = File.join(ROOT, "test/fixtures/rails_demo/neutral_rails_consumer")
    Dir.mktmpdir do |dir|
      FileUtils.cp_r(Dir.glob(File.join(consumer, "*")), dir)
      FileUtils.rm_f(File.join(dir, "config/environment.rb"))
      report, code = discover(dir)
      assert_equal 1, code
      assert_equal "incomplete", report["status"]
      assert_equal "active_record_models", report["boot_mode"]
      assert_equal "incomplete", report["application_verification"]
      refute_empty report["models"]
      assert report["models"].all? { |row| row["status"] == "matched_on_probes" }, report.inspect
      refute_equal "matched_on_probes", report["application_verification"]
    end
  end

  def test_consumer_rails_boot_compares_requests_and_jobs_against_independent_expected_values
    consumer = File.join(ROOT, "test/fixtures/rails_demo/neutral_rails_consumer")
    report, code = discover(consumer)
    assert_equal "rails_environment", report["boot_mode"]
    replay = report.fetch("request_replay")
    labels = replay.fetch("authenticated_replay").fetch("probes").to_h { |probe| [probe["label"], probe] }
    assert_equal 401, labels.fetch("consumer_unauthenticated_create")["status"]
    assert_equal 201, labels.fetch("consumer_member_create")["status"]
    assert_equal "pending", labels.fetch("consumer_member_create")["body"]["status"]
    assert_equal 422, labels.fetch("consumer_over_limit_create")["status"]
    assert_equal 403, labels.fetch("consumer_manager_create")["status"]
    assert_equal 403, labels.fetch("consumer_cross_tenant_create")["status"]
    assert_equal 403, labels.fetch("consumer_member_approve")["status"]
    assert_equal 403, labels.fetch("consumer_foreign_manager_approve")["status"]
    assert_equal 403, labels.fetch("consumer_self_approve")["status"]
    assert_equal 200, labels.fetch("consumer_manager_approve")["status"]
    assert_equal "approved", labels.fetch("consumer_manager_approve")["body"]["status"]
    assert_equal false, labels.fetch("consumer_manager_approve")["body"]["replayed"]
    assert_equal 200, labels.fetch("consumer_manager_approve_retry")["status"]
    assert_equal true, labels.fetch("consumer_manager_approve_retry")["body"]["replayed"]
    assert_equal 409, labels.fetch("consumer_sync_pending")["status"]
    assert_equal 200, labels.fetch("consumer_sync_approved")["status"]
    assert_equal "synced", labels.fetch("consumer_sync_approved")["body"]["status"]
    assert_equal true, labels.fetch("consumer_sync_retry")["body"]["replayed"]
    jobs = report.fetch("job_replay")
    job_labels = jobs.fetch("probes").to_h { |probe| [probe["label"], probe] }
    assert_equal "SyncService::NotApprovedError", job_labels.fetch("job_sync_pending")["exception"]
    assert_equal "synced", job_labels.fetch("job_sync_approved")["observed"]
    assert_equal "synced", job_labels.fetch("job_sync_retry")["observed"]
    assert_equal 1, job_labels.fetch("job_sync_retry")["sync_count"]
    assert_empty replay.fetch("unrouted_actions")
    assert_equal "matched_on_probes", replay["status"]
    assert_equal "matched_on_probes", jobs["status"]
    assert_equal "matched_on_probes", report["application_verification"]
    assert_equal 0, code
    refute_equal "incomplete", report["application_verification"]

    Dir.mktmpdir do |dir|
      FileUtils.cp_r(Dir.glob(File.join(consumer, "*")), dir)
      path = File.join(dir, "app/controllers/requests_controller.rb")
      File.write(path, File.read(path).sub(
        "return head :forbidden unless ApprovalPolicy.can_approve?(current_user, request)",
        "nil"
      ))
      mutated, = discover(dir)
      approve = mutated.dig("request_replay", "authenticated_replay", "probes").find { |probe| probe["label"] == "consumer_member_approve" }
      refute_nil approve, mutated.inspect
      refute_equal 403, approve["status"]
      assert_equal "counterexample", mutated.dig("request_replay", "authenticated_replay", "status")
      assert_equal "incomplete", mutated["application_verification"]
    end

    Dir.mktmpdir do |dir|
      FileUtils.cp_r(Dir.glob(File.join(consumer, "*")), dir)
      path = File.join(dir, "app/jobs/sync_job.rb")
      File.write(path, File.read(path).sub(
        "SyncService.sync!(actor: actor, request: request)",
        "SyncRecord.create!(tenant_key: request.tenant_key, request_id: request.id, status: \"synced\")"
      ))
      mutated, = discover(dir)
      refute_equal "matched_on_probes", mutated.dig("job_replay", "status")
      assert_equal "incomplete", mutated["application_verification"]
      refute_equal "matched_on_probes", mutated["application_verification"]
    end
  end

  def write_independent_probe_app(dir, probes:, jobs: nil)
    consumer = File.join(ROOT, "test/fixtures/rails_demo/neutral_rails_consumer")
    %w[Gemfile Gemfile.lock].each { |file| FileUtils.cp(File.join(consumer, file), dir) }
    %w[config app/models app/controllers db].each { |folder| FileUtils.mkdir_p(File.join(dir, folder)) }
    File.write(File.join(dir, "config/boot.rb"), "ENV[\"BUNDLE_GEMFILE\"] ||= File.expand_path(\"../Gemfile\", __dir__)\nrequire \"bundler/setup\"\n")
    File.write(File.join(dir, "config/environment.rb"), "require_relative \"application\"\nRails.application.initialize!\n")
    File.write(File.join(dir, "config/database.yml"), "test:\n  adapter: sqlite3\n  database: db/test.sqlite3\n")
    File.write(File.join(dir, "config/application.rb"), <<~'APP')
      require_relative "boot"
      require "rails"
      require "action_controller/railtie"
      require "active_record/railtie"
      module ProbeApp
        class Application < Rails::Application
          config.load_defaults 8.0
          config.eager_load = false
          config.secret_key_base = "b" * 64
          config.logger = Logger.new($stdout, level: Logger::ERROR)
          config.api_only = true
      config.hosts.clear
        end
      end
    APP
    File.write(File.join(dir, "config/routes.rb"), "Rails.application.routes.draw { post \"/widgets\", to: \"widgets#create\" }\n")
    File.write(File.join(dir, "db/schema.rb"), <<~'SCHEMA')
      ActiveRecord::Schema.define do
        create_table :widgets, force: true do |t|
          t.string :name, null: false
        end
      end
    SCHEMA
    File.write(File.join(dir, "app/models/application_record.rb"), "class ApplicationRecord < ActiveRecord::Base\n  self.abstract_class = true\nend\n")
    File.write(File.join(dir, "app/models/widget.rb"), "class Widget < ApplicationRecord\nend\n")
    File.write(File.join(dir, "app/controllers/application_controller.rb"), <<~'CTRL')
      class ApplicationController < ActionController::API
        def current_user
          raise NotImplementedError
        end
      end
    CTRL
    File.write(File.join(dir, "app/controllers/widgets_controller.rb"), <<~'CTRL')
      class WidgetsController < ApplicationController
        def create
          return head :unauthorized if current_user.nil?
          return head :forbidden unless current_user["role"] == "member"

          Widget.create!(name: params.require(:name))
          render json: { status: "created" }, status: :created
        end
      end
    CTRL
    File.write(File.join(dir, "rails_formal_request_probes.json"), JSON.pretty_generate(probes))
    return unless jobs

    FileUtils.mkdir_p(File.join(dir, "app/jobs"))
    File.write(File.join(dir, "db/schema.rb"), <<~'SCHEMA')
      ActiveRecord::Schema.define do
        create_table :widgets, force: true do |t|
          t.string :name, null: false
        end
        create_table :widget_results, force: true do |t|
          t.string :name, null: false
          t.string :status, null: false
        end
      end
    SCHEMA
    File.write(File.join(dir, "app/models/widget_result.rb"), "class WidgetResult < ApplicationRecord\nend\n")
    File.write(File.join(dir, "app/jobs/application_job.rb"), "class ApplicationJob\nend\n")
    File.write(File.join(dir, "app/jobs/widget_job.rb"), <<~'JOB')
      class WidgetJob
        def self.perform(name:)
          widget = Widget.find_by!(name: name)
          raise "pending" if widget.name == "pending"

          WidgetResult.find_or_create_by!(name: widget.name) { |row| row.status = "synced" }
        end
      end
    JOB
    File.write(File.join(dir, "rails_formal_job_probes.json"), JSON.pretty_generate(jobs))
  end

  def independent_widget_job_probes(pending_exception: "RuntimeError")
    {
      "seeds" => [
        { "model" => "Widget", "attributes" => { "name" => "pending" } },
        { "model" => "Widget", "attributes" => { "name" => "ready" } }
      ],
      "probes" => [
        { "label" => "pending_widget_job", "class" => "WidgetJob", "kwargs" => { "name" => "pending" },
          "expected_exception" => pending_exception },
        { "label" => "ready_widget_job", "class" => "WidgetJob", "kwargs" => { "name" => "ready" },
          "expected_record" => { "model" => "WidgetResult", "find_by" => { "name" => "ready" },
                                 "attributes" => { "status" => "synced" } } },
        { "label" => "ready_widget_job_retry", "class" => "WidgetJob", "kwargs" => { "name" => "ready" },
          "expected_record" => { "model" => "WidgetResult", "find_by" => { "name" => "ready" },
                                 "attributes" => { "status" => "synced" } },
          "expected_count" => { "model" => "WidgetResult", "where" => { "name" => "ready" }, "count" => 1 } }
      ]
    }
  end

  def independent_active_job_probes(pending_exception: "RuntimeError")
    {
      "seeds" => [
        { "model" => "Widget", "attributes" => { "name" => "pending" } },
        { "model" => "Widget", "attributes" => { "name" => "ready" } }
      ],
      "probes" => [
        { "label" => "active_pending", "active_job" => true, "class" => "WidgetJob", "args" => ["pending"],
          "expected_enqueue" => { "count" => 1, "queue" => "maintenance", "args" => ["pending"] },
          "perform_enqueued" => true, "expected_exception" => pending_exception,
          "expected_state" => { "changed_tables" => [] } },
        { "label" => "active_ready", "active_job" => true, "class" => "WidgetJob", "args" => ["ready"],
          "expected_enqueue" => { "count" => 1, "queue" => "maintenance", "args" => ["ready"] },
          "perform_enqueued" => true,
          "expected_record" => { "model" => "WidgetResult", "find_by" => { "name" => "ready" },
                                 "attributes" => { "status" => "synced" } },
          "expected_count" => { "model" => "WidgetResult", "where" => { "name" => "ready" }, "count" => 1 },
          "expected_state" => { "changed_tables" => ["widget_results"],
                                "records" => [{ "model" => "WidgetResult", "find_by" => { "name" => "ready" },
                                                "attributes" => { "status" => "synced" } }],
                                "counts" => [{ "model" => "WidgetResult", "where" => { "name" => "ready" }, "count" => 1 }] } },
        { "label" => "active_ready_retry", "active_job" => true, "class" => "WidgetJob", "args" => ["ready"],
          "expected_enqueue" => { "count" => 1, "queue" => "maintenance", "args" => ["ready"] },
          "perform_enqueued" => true,
          "expected_count" => { "model" => "WidgetResult", "where" => { "name" => "ready" }, "count" => 1 },
          "expected_state" => { "changed_tables" => [],
                                "records" => [{ "model" => "WidgetResult", "find_by" => { "name" => "ready" },
                                                "attributes" => { "status" => "synced" } }],
                                "counts" => [{ "model" => "WidgetResult", "where" => { "name" => "ready" }, "count" => 1 }] } }
      ]
    }
  end

  def independent_widget_probes(forbidden_status: 403)
    no_write = { "changed_tables" => [] }
    create_state = {
      "changed_tables" => ["widgets"],
      "records" => [{ "model" => "Widget", "find_by" => { "name" => "alpha" },
                      "attributes" => { "name" => "alpha" } }],
      "counts" => [{ "model" => "Widget", "where" => { "name" => "alpha" }, "count" => 1 }]
    }
    coverage_case = lambda do |scenario, authenticated, principal, expected_status, expected_body, expected_state|
      { "scenario" => scenario, "verb" => "POST", "path" => "/widgets",
        "authenticated" => authenticated, "principal" => principal,
        "params" => { "name" => "alpha" }, "expected_status" => expected_status,
        "expected_body" => expected_body, "expected_state" => expected_state }
    end
    {
      "user_model" => nil,
      "seeds" => [],
      "coverage" => { "widgets#create" => [
        coverage_case.call("anonymous", false, nil, 401, nil, no_write),
        coverage_case.call("member", true, { "role" => "member" }, 201, { "status" => "created" }, create_state),
        coverage_case.call("manager", true, { "role" => "manager" }, forbidden_status, nil, no_write)
      ] },
      "probes" => [
        { "label" => "unauthenticated_widget", "scenario" => "anonymous", "verb" => "POST", "path" => "/widgets", "user" => nil,
          "params" => { "name" => "alpha" }, "expected_status" => 401, "expected_state" => no_write },
        { "label" => "member_widget", "scenario" => "member", "verb" => "POST", "path" => "/widgets",
          "user" => { "role" => "member" }, "params" => { "name" => "alpha" },
          "expected_status" => 201, "expected_body" => { "status" => "created" }, "expected_state" => create_state },
        { "label" => "manager_widget", "scenario" => "manager", "verb" => "POST", "path" => "/widgets",
          "user" => { "role" => "manager" }, "params" => { "name" => "alpha" },
          "expected_status" => forbidden_status, "expected_state" => no_write }
      ]
    }
  end

  def test_installed_rails_replay_blocks_network_and_input_drift
    cli = ENV.fetch("RF198_TEST_CLI", File.expand_path("../bin/rubylemma", __dir__))
    Dir.mktmpdir do |dir|
      app = File.join(dir, "app")
      Dir.mkdir(app)
      write_independent_probe_app(app, probes: independent_widget_probes)
      run = lambda do |name|
        out, err, code = Open3.capture3(RbConfig.ruby, cli, "replay-rails", "--allow-execution", app, name, chdir: dir)
        assert_equal 2, code.exitstatus
        assert_empty out
        refute File.exist?(File.join(dir, name, "report.json"))
        err
      end
      boot = File.join(app, "config/environment.rb")
      original = File.binread(boot)
      File.binwrite(boot, "TCPSocket.new('127.0.0.1', 1)\n" + original)
      assert_includes run.call("network"), "network disabled during Rails replay"
      File.binwrite(boot, original + "\nFile.open(__FILE__, 'ab') { |f| f.write('# changed') }\n")
      assert_includes run.call("drift"), "tracked application inputs changed"
      File.delete(File.join(app, "rails_formal_request_probes.json"))
      assert_includes run.call("missing"), "missing rails_formal_request_probes.json"
      refute File.exist?(File.join(dir, "missing"))
    end
  end

  def test_rails_replay_timeout_does_not_publish_a_report
    require_relative "../lib/rails_formal/rails_app_replay"
    dir = Dir.mktmpdir
    begin
      write_independent_probe_app(dir, probes: independent_widget_probes)
      output = File.join(dir, "timeout")
      assert_raises(Timeout::Error) { RailsFormal::RailsAppReplay.run(dir, output, timeout: 0.1) }
      refute File.exist?(File.join(output, "report.json"))
    ensure
      # Windows can briefly retain the terminated child's working directory.
      retries = 0
      begin
        FileUtils.remove_entry(dir)
      rescue Errno::EACCES
        raise unless Gem.win_platform? && (retries += 1) <= 120

        sleep 0.1
        retry
      end
    end
  end

  def test_request_regression_ignores_empty_or_unknown_observations
    require_relative "../lib/rails_formal/rails_app_replay"
    Dir.mktmpdir do |dir|
      requests = { "status" => "counterexample", "source" => "rails_formal_request_probes.json", "probes" => [] }
      [[], [{ "status" => "unknown", "matched" => false }]].each do |rows|
        requests["probes"] = rows
        RailsFormal::RailsAppReplay.write_regression(dir, requests, [], "0" * 64)
      end
      assert_empty Dir.children(dir)
    end
  end

  def test_request_minimum_preserves_required_database_setup
    cli = ENV.fetch("RF198_TEST_CLI", File.join(ROOT, "bin/rubylemma"))
    Dir.mktmpdir do |dir|
      app = File.join(dir, "widget")
      Dir.mkdir(app)
      probes = independent_widget_probes
      write_independent_probe_app(app, probes: probes)
      controller = File.join(app, "app/controllers/widgets_controller.rb")
      File.binwrite(controller, File.binread(controller).sub("head :forbidden",
        "head(Widget.exists? ? :ok : :forbidden)"))
      path = File.join(app, "rails_formal_request_probes.json")
      before = File.binread(path)
      out, err, code = Open3.capture3(RbConfig.ruby, cli, "replay-rails", "--allow-execution",
                                     app, "results", "--minimize", chdir: dir)
      assert_equal 1, code.exitstatus, err
      report = File.binread(out.strip)
      minimum = JSON.parse(File.binread(File.join(dir, "results/request_minimum.json")))
      assert_equal Digest::SHA256.hexdigest(report), minimum.fetch("report_sha256")
      assert_equal "shortest_reproduced", minimum.fetch("status"), minimum.inspect
      assert_equal [403, 200, true], minimum.fetch("target").fetch_values("expected_status", "status", "authenticated")
      assert_equal true, minimum.fetch("state_matched")
      assert_equal [1, 2], minimum.fetch("indices")
      assert_equal [[2], [0, 2], [1, 2], [1, 2]], minimum.fetch("attempts").map { |a| a["indices"] }
      assert_equal probes.merge("probes" => probes["probes"].drop(1)), minimum.fetch("input")
      assert_equal before, File.binread(path)
      refute File.exist?(File.join(app, "db/test.sqlite3"))
    end
  end

  def test_response_difference_preserves_only_declared_failures
    replay = RailsFormal::ActiveRecordRuleReplay
    expected = { "error" => nil, "ok" => true }
    assert_nil replay.response_difference(expected, expected.merge("extra" => 7), false)
    assert_equal({ "missing" => ["error"], "wrong" => { "ok" => false } },
                 replay.response_difference(expected, { "ok" => false, "extra" => 7 }, false))
    assert_equal({ "empty_response" => true }, replay.response_difference(expected, {}, true))
    assert_equal({ "non_object" => nil }, replay.response_difference(expected, nil, false))
    assert_equal({ "invalid_expectation" => true }, replay.response_difference(false, {}, false))
    assert_nil replay.response_difference(nil, {}, true)
  end

  def test_request_minimum_distinguishes_missing_field_from_wrong_value
    cli = ENV.fetch("RF198_TEST_CLI", File.join(ROOT, "bin/rubylemma"))
    Dir.mktmpdir do |dir|
      app = File.join(dir, "widget")
      Dir.mkdir(app)
      probes = independent_widget_probes
      probes.fetch("coverage").fetch("widgets#create")[2]["expected_body"] = { "error" => nil }
      probes.fetch("probes")[2]["expected_body"] = { "error" => nil }
      write_independent_probe_app(app, probes: probes)
      controller = File.join(app, "app/controllers/widgets_controller.rb")
      replacement = 'render(json: (Widget.exists? ? {} : { error: "wrong" }), status: :forbidden)'
      File.binwrite(controller, File.binread(controller).sub("head :forbidden", replacement))
      out, err, code = Open3.capture3(RbConfig.ruby, cli, "replay-rails", "--allow-execution",
                                     app, "results", "--minimize", chdir: dir)
      assert_equal 1, code.exitstatus, err
      report = JSON.parse(File.binread(out.strip))
      failed = report.dig("request_replay", "authenticated_replay", "probes").fetch(2)
      assert_equal [403, 403, {}, false], failed.fetch_values("expected_status", "status", "body", "matched")
      assert_equal true, failed.dig("state", "matched")
      path = File.join(dir, "results/request_minimum.json")
      assert File.file?(path), "missing response body counterexample"
      minimum = JSON.parse(File.binread(path))
      assert_equal "shortest_reproduced", minimum.fetch("status"), minimum.inspect
      assert_equal [1, 2], minimum.fetch("indices")
      assert_equal %w[different different same same], minimum.fetch("attempts").map { |a| a["outcome"] }
      assert_equal({ "missing" => ["error"], "wrong" => {} }, minimum.dig("target", "body_difference"))
      assert_equal probes.fetch("probes").drop(1), minimum.dig("input", "probes")
      assert_equal false, minimum.fetch("close_allowed")
    end
  end

  def test_request_minimum_stops_on_unknown_or_exhaustion
    require_relative "../lib/rails_formal/request_minimum"
    search = RailsFormal::RequestMinimum
    assert_equal "incomplete", search.search(2) { :unknown }.fetch(:status)
    assert_equal "budget_exhausted", search.search(4) { :different }.fetch(:status)
    outcomes = [:same, :different]
    assert_equal "incomplete", search.search(2) { outcomes.shift }.fetch(:status)
    assert_equal [2], search.search(2) { :same }.fetch(:indices)
  end

  def test_required_null_response_field_must_be_present
    cli = ENV.fetch("RF198_TEST_CLI", File.join(ROOT, "bin/rubylemma"))
    Dir.mktmpdir do |dir|
      app = File.join(dir, "widget app")
      Dir.mkdir(app)
      probes = independent_widget_probes
      probes.fetch("coverage").fetch("widgets#create")[1].fetch("expected_body")["error"] = nil
      probes.fetch("probes")[1].fetch("expected_body")["error"] = nil
      write_independent_probe_app(app, probes: probes)
      controller = File.join(app, "app/controllers/widgets_controller.rb")
      original = File.binread(controller)
      repaired = original.sub('status: "created"', 'status: "created", error: nil, extra: true')
      refute_equal original, repaired
      [original, repaired].each_with_index do |source, index|
        File.binwrite(controller, source)
        out, err, code = Open3.capture3(RbConfig.ruby, cli, "replay-rails", "--allow-execution",
                                       app, "result#{index}", chdir: dir)
        assert_equal 1 - index, code.exitstatus, err
        report = JSON.parse(File.binread(out.strip))
        row = report.dig("request_replay", "authenticated_replay", "probes").fetch(1)
        assert_equal 201, row.fetch("status")
        assert_equal true, row.dig("state", "matched")
        assert_equal index == 1, row.fetch("body").key?("error")
        assert_equal index == 1, row.fetch("matched")
        assert_nil row.fetch("body").fetch("error") if index == 1
      end
    end
  end

  def test_installed_rails_replay_detects_controller_drift
    cli = ENV.fetch("RF198_TEST_CLI", File.join(ROOT, "bin/rubylemma"))
    Dir.mktmpdir do |dir|
      app = File.join(dir, "widget app")
      Dir.mkdir(app)
      write_independent_probe_app(app, probes: independent_widget_probes)
      invoke = ->(*args) { Open3.capture3(RbConfig.ruby, cli, "replay-rails", *args, chdir: dir) }
      _, err, code = invoke.call(app, "forbidden")
      assert_equal 2, code.exitstatus
      assert_includes err, "--allow-execution"
      refute File.exist?(File.join(dir, "forbidden"))
      controller = File.join(app, "app/controllers/widgets_controller.rb")
      original = File.binread(controller)
      changed = original.sub("head :forbidden", "head :ok")
      refute_equal original, changed
      [original, changed].each_with_index do |source, index|
        File.binwrite(controller, source)
        out, err, code = invoke.call("--allow-execution", app, "run#{index}")
        assert_equal index, code.exitstatus, err
        report = JSON.parse(File.binread(out.strip))
        assert_equal "matched_on_probes", report.fetch("status")
        assert_equal index.zero? ? "matched_on_probes" : "incomplete", report.fetch("application_verification")
        actual = report.dig("request_replay", "authenticated_replay", "probes")
        assert_equal 3, actual.size
        manager = actual.find { |row| row["label"] == "manager_widget" }
        assert_equal 403, manager.fetch("expected_status")
        assert_equal index.zero? ? 403 : 200, manager.fetch("status")
        assert_equal index.zero?, manager.fetch("matched")
        assert_equal source, File.binread(controller)
        refute File.exist?(File.join(app, "db/test.sqlite3"))
      end
      assert_equal ["report.json"], Dir.children(File.join(dir, "run0"))
      output = File.join(dir, "run1")
      meta = JSON.parse(File.binread(File.join(output, "request_regression.json")))
      assert_equal "not_run", meta.fetch("execution")
      assert_equal Digest::SHA256.file(File.join(output, "report.json")).hexdigest, meta.fetch("report_sha256")
      assert_equal [[2, "manager_widget", 403, 200]], meta.fetch("differences").map { |row|
        row.fetch_values("index", "label", "expected_status", "status")
      }
      spec = File.join(output, meta.fetch("path"))
      assert_equal Digest::SHA256.file(spec).hexdigest, meta.fetch("sha256")
      run_spec = lambda do |failures|
        env = { "RF198_APP" => app }
        lib = ENV["RF198_TEST_CLI"] ? [] : ["-I", File.join(ROOT, "lib")]
        text, errors, result = Open3.capture3(env, RbConfig.ruby, *lib, "-S", "rspec", spec,
                                             "--format", "json", chdir: dir)
        assert_equal failures, result.exitstatus, errors
        data = JSON.parse(text)
        assert_equal [1, failures, 0, 0], data.fetch("summary").fetch_values(
          "example_count", "failure_count", "pending_count", "errors_outside_of_examples_count"
        )
        data.dig("examples", 0, "exception", "message")
      end
      assert_includes run_spec.call(1), "manager_widget"
      File.binwrite(controller, original)
      run_spec.call(0)
      File.write(File.join(app, "rails_formal_request_probes.json"), JSON.generate(independent_widget_probes(forbidden_status: 200)))
      assert_includes run_spec.call(1), "request probes changed"
      _, _, status = invoke.call("--allow-execution", app, "run1")
      assert_equal 2, status.exitstatus
    end
  end

  def test_independent_probe_file_compares_an_unseen_rails_app_and_rejects_mismatch
    Dir.mktmpdir do |dir|
      write_independent_probe_app(dir, probes: independent_widget_probes)
      report, code = discover(dir)
      replay = report.fetch("request_replay")
      labels = replay.fetch("authenticated_replay").fetch("probes").to_h { |probe| [probe["label"], probe] }
      assert_equal 401, labels.fetch("unauthenticated_widget")["status"]
      assert_equal 201, labels.fetch("member_widget")["status"]
      assert_equal "created", labels.fetch("member_widget")["body"]["status"]
      assert_equal 403, labels.fetch("manager_widget")["status"]
      assert_equal "matched_on_probes", replay["status"]
      assert_equal "matched_on_probes", report["application_verification"]
      assert_equal 0, code
      refute_equal "observed", replay["status"]
    end

    Dir.mktmpdir do |dir|
      write_independent_probe_app(dir, probes: independent_widget_probes(forbidden_status: 200))
      report, = discover(dir)
      manager = report.dig("request_replay", "authenticated_replay", "probes").find { |probe| probe["label"] == "manager_widget" }
      assert_equal 403, manager["status"]
      assert_equal 200, manager["expected_status"]
      assert_equal false, manager["matched"]
      assert_equal "counterexample", report.dig("request_replay", "authenticated_replay", "status")
      assert_equal "incomplete", report["application_verification"]
    end

    Dir.mktmpdir do |dir|
      write_independent_probe_app(dir, probes: independent_widget_probes)
      FileUtils.rm_f(File.join(dir, "rails_formal_request_probes.json"))
      report, = discover(dir)
      assert_equal "observed", report.dig("request_replay", "status")
      assert_equal "incomplete", report["application_verification"]
      refute_equal "matched_on_probes", report["application_verification"]
    end
  end

  def test_application_verification_requires_a_spec_probe_for_each_routed_controller_action
    Dir.mktmpdir do |dir|
      write_independent_probe_app(dir, probes: independent_widget_probes)
      File.write(File.join(dir, "config/routes.rb"), <<~'ROUTES')
        Rails.application.routes.draw do
          post "/widgets", to: "widgets#create"
          get "/widgets/:id", to: "widgets#show"
          get "/widgets/by-name/:name", to: "widgets#show"
        end
      ROUTES
      controller_path = File.join(dir, "app/controllers/widgets_controller.rb")
      controller = File.read(controller_path)
      File.write(controller_path, controller.sub(/^end\s*\z/,
        "  def show\n    return head :accepted if request.head?\n\n    widget = params[:name] ? Widget.find_by!(name: params[:name]) : Widget.find(params[:id])\n    render json: { status: widget.name }\n  end\nend\n"))

      report, code = discover(dir)
      assert_equal 0, code
      coverage = report.dig("request_replay", "action_coverage")
      assert_equal ["widgets#show"], coverage.fetch("missing_actions")
      assert_equal false, coverage.fetch("complete")
      assert_equal "incomplete", report.dig("request_replay", "status")
      assert_equal "incomplete", report.fetch("application_verification")

      probes = independent_widget_probes
      probes["seeds"] = [{ "model" => "Widget", "attributes" => { "name" => "seeded" } }]
      probes["coverage"]["widgets#show"] = [
        { "scenario" => "anonymous", "verb" => "GET", "path" => "/widgets/1",
          "authenticated" => false, "principal" => nil, "params" => {},
          "expected_status" => 200, "expected_body" => { "status" => "seeded" },
          "expected_state" => { "changed_tables" => [],
                                "records" => [{ "model" => "Widget", "find_by" => { "name" => "seeded" },
                                                "attributes" => { "name" => "seeded" } }] } }
      ]
      probes["coverage"]["widgets#show"] << {
        "scenario" => "anonymous_head", "verb" => "HEAD", "path" => "/widgets/1",
        "authenticated" => false, "principal" => nil, "params" => {},
        "expected_status" => 202, "expected_body" => nil,
        "expected_state" => { "changed_tables" => [],
                              "records" => [{ "model" => "Widget", "find_by" => { "name" => "seeded" },
                                              "attributes" => { "name" => "seeded" } }] }
      }
      probes["probes"] << { "label" => "widget_show", "scenario" => "anonymous", "verb" => "GET", "path" => "/widgets/1",
                            "user" => nil, "expected_status" => 200,
                            "expected_body" => { "status" => "seeded" },
                            "expected_state" => probes.dig("coverage", "widgets#show", 0, "expected_state") }
      probes["probes"] << { "label" => "widget_show_head", "scenario" => "anonymous_head", "verb" => "HEAD",
                            "path" => "/widgets/1", "user" => nil, "expected_status" => 202,
                            "expected_state" => probes.dig("coverage", "widgets#show", 1, "expected_state") }
      File.write(File.join(dir, "rails_formal_request_probes.json"), JSON.pretty_generate(probes))
      partial, = discover(dir)
      assert_equal [
        { "action" => "widgets#show", "verb" => "GET", "path" => "/widgets/by-name/:name(.:format)", "constraints" => {} },
        { "action" => "widgets#show", "verb" => "HEAD", "path" => "/widgets/by-name/:name(.:format)", "constraints" => {} }
      ], partial.dig("request_replay", "action_coverage", "missing_route_methods")
      assert_equal "incomplete", partial.fetch("application_verification")

      probes["coverage"]["widgets#show"] << {
        "scenario" => "named_get", "verb" => "GET", "path" => "/widgets/by-name/seeded",
        "authenticated" => false, "principal" => nil, "params" => {},
        "expected_status" => 200, "expected_body" => { "status" => "seeded" },
        "expected_state" => probes.dig("coverage", "widgets#show", 0, "expected_state")
      }
      probes["coverage"]["widgets#show"] << {
        "scenario" => "named_head", "verb" => "HEAD", "path" => "/widgets/by-name/seeded",
        "authenticated" => false, "principal" => nil, "params" => {},
        "expected_status" => 202, "expected_body" => nil,
        "expected_state" => probes.dig("coverage", "widgets#show", 0, "expected_state")
      }
      probes["probes"] << { "label" => "widget_show_named", "scenario" => "named_get", "verb" => "GET",
                            "path" => "/widgets/by-name/seeded", "user" => nil, "expected_status" => 200,
                            "expected_body" => { "status" => "seeded" },
                            "expected_state" => probes.dig("coverage", "widgets#show", 0, "expected_state") }
      probes["probes"] << { "label" => "widget_show_named_head", "scenario" => "named_head", "verb" => "HEAD",
                            "path" => "/widgets/by-name/seeded", "user" => nil, "expected_status" => 202,
                            "expected_state" => probes.dig("coverage", "widgets#show", 0, "expected_state") }
      File.write(File.join(dir, "rails_formal_request_probes.json"), JSON.pretty_generate(probes))
      report, code = discover(dir)
      assert_equal 0, code, report.inspect
      coverage = report.dig("request_replay", "action_coverage")
      assert_equal [], coverage.fetch("missing_actions")
      assert_equal true, coverage.fetch("complete")
      assert_equal [], coverage.fetch("missing_route_methods")
      assert_equal "matched_on_probes", report.fetch("application_verification")
    end
  end

  def test_routed_controller_action_outside_app_controller_files_still_requires_a_probe
    Dir.mktmpdir do |dir|
      write_independent_probe_app(dir, probes: independent_widget_probes)
      File.write(File.join(dir, "config/routes.rb"), <<~'ROUTES')
        Rails.application.routes.draw do
          post "/widgets", to: "widgets#create"
          post "/unlisted", to: "unlisted#create"
        end
      ROUTES
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts 'require_relative "../app/controllers/application_controller"'
        file.puts <<~'CONTROLLER'
          Object.const_set(:UnlistedController, Class.new(ApplicationController) do
            def create
              render json: { status: "outside_inventory" }
            end
          end)
        CONTROLLER
      end

      report, code = discover(dir)
      coverage = report.dig("request_replay", "action_coverage")
      observed = report.dig("request_replay", "probes").find { |probe| probe["path"] == "/unlisted" }

      assert_equal 0, code, report.inspect
      assert_equal 200, observed.fetch("status")
      assert_includes coverage.fetch("required_actions"), "unlisted#create"
      assert_includes coverage.fetch("missing_actions"), "unlisted#create"
      assert_equal "incomplete", report.fetch("application_verification")
    end
  end

  def test_mounted_rack_endpoint_requires_and_accepts_compared_request_probe
    Dir.mktmpdir do |dir|
      probes = independent_widget_probes
      write_independent_probe_app(dir, probes: probes)
      File.write(File.join(dir, "config/routes.rb"), <<~'ROUTES')
        Rails.application.routes.draw do
          post "/widgets", to: "widgets#create"
          mount ->(_env) { [200, { "content-type" => "application/json" }, ['{"status":"mounted"}']] }, at: "/mounted"
        end
      ROUTES

      unprobed, code = discover(dir)
      coverage = unprobed.dig("request_replay", "action_coverage")
      endpoint = coverage.fetch("missing_actions").find { |action| action.start_with?("route[") }
      assert_equal 0, code, unprobed.inspect
      refute_nil endpoint, coverage.inspect
      assert_equal "incomplete", unprobed.fetch("application_verification")

      scenario = { "scenario" => "mounted_endpoint", "verb" => "GET", "path" => "/mounted",
                   "host" => nil, "authenticated" => false, "principal" => nil, "params" => {},
                   "expected_status" => 200, "expected_body" => { "status" => "mounted" },
                   "expected_state" => { "changed_tables" => [] } }
      probes["coverage"][endpoint] = [scenario]
      probes["probes"] << { "label" => "mounted_endpoint", "scenario" => "mounted_endpoint",
        "verb" => "GET", "path" => "/mounted", "user" => nil, "params" => {},
        "expected_status" => 200, "expected_body" => { "status" => "mounted" },
        "expected_state" => { "changed_tables" => [] } }
      File.write(File.join(dir, "rails_formal_request_probes.json"), JSON.pretty_generate(probes))

      compared, compared_code = discover(dir)
      assert_equal 0, compared_code, compared.inspect
      assert_equal "matched_on_probes", compared.fetch("application_verification"), compared.inspect
      assert_empty compared.dig("request_replay", "action_coverage").fetch("missing_actions")
      assert_empty compared.dig("request_replay", "action_coverage").fetch("missing_route_methods")
    end
  end

  def test_each_http_verb_for_a_controller_action_requires_a_compared_probe
    Dir.mktmpdir do |dir|
      write_independent_probe_app(dir, probes: independent_widget_probes)
      File.write(File.join(dir, "config/routes.rb"), <<~'ROUTES')
        Rails.application.routes.draw do
          post "/widgets", to: "widgets#create"
          get "/widgets", to: "widgets#create"
        end
      ROUTES

      report, code = discover(dir)
      coverage = report.dig("request_replay", "action_coverage")

      assert_equal 0, code, report.inspect
      assert_equal ["widgets#create"], coverage.fetch("covered_actions")
      assert_equal [
        { "action" => "widgets#create", "verb" => "GET", "path" => "/widgets(.:format)", "constraints" => {} },
        { "action" => "widgets#create", "verb" => "HEAD", "path" => "/widgets(.:format)", "constraints" => {} }
      ], coverage.fetch("missing_route_methods")
      assert_equal "incomplete", report.fetch("application_verification")
    end
  end

  def test_route_constraints_require_a_probe_for_the_constrained_route_variant
    Dir.mktmpdir do |dir|
      probes = independent_widget_probes
      write_independent_probe_app(dir, probes: probes)
      File.write(File.join(dir, "config/routes.rb"), <<~'ROUTES')
        Rails.application.routes.draw do
          post "/widgets", to: "widgets#create", constraints: { host: "admin.example.test" }
          post "/widgets", to: "widgets#create", constraints: { host: "www.example.test" }
        end
      ROUTES

      unprobed, code = discover(dir)
      coverage = unprobed.dig("request_replay", "action_coverage")

      assert_equal 0, code, unprobed.inspect
      assert_equal "incomplete", unprobed.fetch("application_verification")
      missing = coverage.fetch("missing_route_methods")
      assert_equal ["admin.example.test", "www.example.test"], missing.map { |route| route.dig("constraints", "host") }.sort

      probes["coverage"]["widgets#create"].each { |scenario| scenario["host"] = "www.example.test" }
      probes["probes"].each { |probe| probe["host"] = "www.example.test" }
      scenario = { "scenario" => "admin_host_anonymous", "verb" => "POST", "path" => "/widgets",
                   "host" => "admin.example.test", "authenticated" => false, "principal" => nil,
                   "params" => { "name" => "alpha" }, "expected_status" => 401, "expected_body" => nil,
                   "expected_state" => { "changed_tables" => [] } }
      probes["coverage"]["widgets#create"] << scenario
      probes["probes"] << { "label" => "admin_host_anonymous", "scenario" => "admin_host_anonymous",
        "verb" => "POST", "path" => "/widgets", "host" => "admin.example.test", "user" => nil,
        "params" => { "name" => "alpha" }, "expected_status" => 401,
        "expected_state" => { "changed_tables" => [] } }
      File.write(File.join(dir, "rails_formal_request_probes.json"), JSON.pretty_generate(probes))
      covered, covered_code = discover(dir)
      assert_equal 0, covered_code, covered.inspect
      assert_equal "matched_on_probes", covered.fetch("application_verification"), covered.dig("request_replay", "action_coverage").inspect
      assert_empty covered.dig("request_replay", "action_coverage").fetch("missing_route_methods")
    end
  end

  def test_namespaced_unrouted_controller_action_blocks_application_verification
    Dir.mktmpdir do |dir|
      probes = independent_widget_probes
      scenario = { "scenario" => "admin_index", "verb" => "GET", "path" => "/admin/widgets",
                   "authenticated" => true, "principal" => { "role" => "member" }, "params" => {},
                   "expected_status" => 200, "expected_body" => { "status" => "ready" },
                   "expected_state" => { "changed_tables" => [] } }
      probes["coverage"]["admin/widgets#index"] = [scenario]
      probes["probes"] << { "label" => "admin_widgets_index", "scenario" => "admin_index",
        "verb" => "GET", "path" => "/admin/widgets", "user" => { "role" => "member" },
        "params" => {}, "expected_status" => 200, "expected_body" => { "status" => "ready" },
        "expected_state" => { "changed_tables" => [] } }
      write_independent_probe_app(dir, probes: probes)
      File.write(File.join(dir, "config/routes.rb"), <<~'ROUTES')
        Rails.application.routes.draw do
          post "/widgets", to: "widgets#create"
          get "/admin/widgets", to: "admin/widgets#index"
        end
      ROUTES
      controller_dir = File.join(dir, "app/controllers/admin")
      FileUtils.mkdir_p(controller_dir)
      File.write(File.join(controller_dir, "widgets_controller.rb"), <<~'CONTROLLER')
        module Admin
          class WidgetsController < ApplicationController
            def index
              render json: { status: "ready" }
            end

            def orphan
              head :ok
            end
          end
        end
      CONTROLLER

      report, code = discover(dir)

      assert_equal 0, code
      assert_includes report.dig("request_replay", "unrouted_actions"), "admin/widgets#orphan"
      assert_equal "incomplete", report.fetch("application_verification")
    end
  end

  def test_application_verification_requires_declared_and_exercised_authentication_scenarios
    Dir.mktmpdir do |dir|
      probes = independent_widget_probes
      probes["probes"].last.delete("scenario")
      write_independent_probe_app(dir, probes: probes)
      report, = discover(dir)
      coverage = report.dig("request_replay", "action_coverage")
      assert_equal [{ "scenario" => "manager", "reason" => "not_exercised" }],
                   coverage.dig("missing_scenarios", "widgets#create")
      assert_equal "incomplete", report.dig("request_replay", "status")
      assert_equal "incomplete", report.fetch("application_verification")

      probes["probes"].last["scenario"] = "manager"
      probes.delete("coverage")
      File.write(File.join(dir, "rails_formal_request_probes.json"), JSON.pretty_generate(probes))
      report, = discover(dir)
      coverage = report.dig("request_replay", "action_coverage")
      assert_equal true, coverage.fetch("coverage_declaration_missing")
      assert_equal "incomplete", report.fetch("application_verification")
    end
  end

  def test_request_coverage_rejects_a_declared_response_that_disagrees_with_its_probe
    mutations = [
      ->(scenario) { scenario["expected_status"] = 401 },
      ->(scenario) { scenario["expected_body"] = { "status" => "created" } }
    ]
    mutations.each do |mutate|
      Dir.mktmpdir do |dir|
        probes = independent_widget_probes
        mutate.call(probes.dig("coverage", "widgets#create").last)
        write_independent_probe_app(dir, probes: probes)

        report, code = discover(dir)

        assert_equal 0, code, report.inspect
        assert_equal 403, report.dig("request_replay", "authenticated_replay", "probes")
          .find { |probe| probe["label"] == "manager_widget" }.fetch("status")
        assert_equal [{ "scenario" => "manager", "reason" => "expected_outcome_mismatch" }],
          report.dig("request_replay", "action_coverage", "missing_scenarios", "widgets#create"), mutate.source_location.inspect
        assert_equal "incomplete", report.fetch("application_verification")
      end
    end
  end

  def test_request_coverage_rejects_wrong_route_authentication_and_input_conditions
    mutations = [
      ->(scenario) { scenario["principal"] = { "role" => "owner" } },
      ->(scenario) { scenario["params"]["name"] = "different" },
      ->(scenario) { scenario["authenticated"] = false; scenario["principal"] = nil },
      ->(scenario) { scenario["path"] = "/missing/widgets" }
    ]

    mutations.each do |mutate|
      Dir.mktmpdir do |dir|
        probes = independent_widget_probes
        mutate.call(probes.dig("coverage", "widgets#create").last)
        write_independent_probe_app(dir, probes: probes)
        report, = discover(dir)
        coverage = report.dig("request_replay", "action_coverage")
        assert_equal [{ "scenario" => "manager", "reason" => "not_exercised" }],
                     coverage.dig("missing_scenarios", "widgets#create"), mutate.source_location.inspect
        assert_equal "incomplete", report.fetch("application_verification")
      end
    end
  end

  def test_independent_request_probes_compare_update_and_delete_persistence
    Dir.mktmpdir do |dir|
      probes = independent_widget_probes
      probes["seeds"] = [{ "model" => "Widget", "attributes" => { "name" => "initial" } }]
      probes["coverage"]["widgets#update"] = [{
        "scenario" => "member_update", "verb" => "PATCH", "path" => "/widgets/1",
        "authenticated" => true, "principal" => { "role" => "member" }, "params" => { "name" => "revised" },
        "expected_status" => 200, "expected_body" => { "status" => "updated" },
        "expected_state" => { "changed_tables" => ["widget_events", "widgets"],
                              "records" => [{ "model" => "Widget", "find_by" => { "id" => 1 },
                                              "attributes" => { "name" => "revised" } },
                                            { "model" => "WidgetEvent", "find_by" => { "widget_id" => 1, "operation" => "update" },
                                              "attributes" => { "value" => "revised" } }],
                              "counts" => [{ "model" => "Widget", "where" => { "id" => 1 }, "count" => 1 },
                                           { "model" => "WidgetEvent", "where" => { "widget_id" => 1 }, "count" => 1 }] }
      }, {
        "scenario" => "member_rejected_update", "verb" => "PATCH", "path" => "/widgets/1",
        "authenticated" => true, "principal" => { "role" => "member" }, "params" => { "name" => "reject" },
        "expected_status" => 422, "expected_body" => { "status" => "rejected" },
        "expected_state" => { "changed_tables" => [],
                              "records" => [{ "model" => "Widget", "find_by" => { "id" => 1 },
                                              "attributes" => { "name" => "revised" } }],
                              "counts" => [{ "model" => "Widget", "where" => { "id" => 1 }, "count" => 1 },
                                           { "model" => "WidgetEvent", "where" => { "widget_id" => 1 }, "count" => 1 }] }
      }]
      probes["coverage"]["widgets#destroy"] = [{
        "scenario" => "member_delete", "verb" => "DELETE", "path" => "/widgets/1",
        "authenticated" => true, "principal" => { "role" => "member" }, "params" => {},
        "expected_status" => 204, "expected_body" => nil,
        "expected_state" => { "changed_tables" => ["widget_events", "widgets"],
                              "absent" => [{ "model" => "Widget", "find_by" => { "id" => 1 } }],
                              "counts" => [{ "model" => "Widget", "where" => { "id" => 1 }, "count" => 0 },
                                           { "model" => "WidgetEvent", "where" => { "widget_id" => 1 }, "count" => 2 }] }
      }]
      probes["probes"] << {
        "label" => "member_update", "scenario" => "member_update", "verb" => "PATCH", "path" => "/widgets/1",
        "user" => { "role" => "member" }, "params" => { "name" => "revised" }, "expected_status" => 200,
        "expected_body" => { "status" => "updated" },
        "expected_state" => probes.dig("coverage", "widgets#update", 0, "expected_state")
      }
      probes["probes"] << {
        "label" => "member_rejected_update", "scenario" => "member_rejected_update",
        "verb" => "PATCH", "path" => "/widgets/1", "user" => { "role" => "member" },
        "params" => { "name" => "reject" }, "expected_status" => 422,
        "expected_body" => { "status" => "rejected" },
        "expected_state" => probes.dig("coverage", "widgets#update", 1, "expected_state")
      }
      probes["probes"] << {
        "label" => "member_delete", "scenario" => "member_delete", "verb" => "DELETE", "path" => "/widgets/1",
        "user" => { "role" => "member" }, "params" => {}, "expected_status" => 204,
        "expected_state" => probes.dig("coverage", "widgets#destroy", 0, "expected_state")
      }
      write_independent_probe_app(dir, probes: probes)
      schema_path = File.join(dir, "db/schema.rb")
      File.write(schema_path, File.read(schema_path).sub("t.string :name, null: false", "t.string :name"))
      File.write(File.join(dir, "app/models/widget.rb"), <<~'MODEL')
        class Widget < ApplicationRecord
          validates :name, presence: true
        end
      MODEL
      File.write(File.join(dir, "app/models/widget_event.rb"), <<~'MODEL')
        class WidgetEvent < ApplicationRecord
          validates :operation, presence: true
        end
      MODEL
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts <<~'DDL'
          ActiveRecord::Base.connection.execute("CREATE TABLE widget_events (id INTEGER PRIMARY KEY AUTOINCREMENT, widget_id INTEGER, operation TEXT, value TEXT)")
          ActiveRecord::Base.connection.execute(<<~SQL)
            CREATE TRIGGER widget_update_audit AFTER UPDATE OF name ON widgets
            WHEN NEW.name IN ('revised', 'temporary')
            BEGIN
              INSERT INTO widget_events(widget_id, operation, value) VALUES (NEW.id, 'update', NEW.name);
            END;
          SQL
          ActiveRecord::Base.connection.execute(<<~SQL)
            CREATE TRIGGER widget_delete_audit AFTER DELETE ON widgets
            WHEN OLD.name IN ('revised', 'temporary')
            BEGIN
              INSERT INTO widget_events(widget_id, operation, value) VALUES (OLD.id, 'delete', OLD.name);
            END;
          SQL
        DDL
      end
      File.write(File.join(dir, "config/routes.rb"), <<~'ROUTES')
        Rails.application.routes.draw do
          post "/widgets", to: "widgets#create"
          patch "/widgets/:id", to: "widgets#update"
          delete "/widgets/:id", to: "widgets#destroy"
        end
      ROUTES
      controller_path = File.join(dir, "app/controllers/widgets_controller.rb")
      controller = File.read(controller_path)
      methods = <<~'METHODS'
        def update
          return head :unauthorized if current_user.nil?
          return head :forbidden unless current_user["role"] == "member"

          if params[:name] == "reject"
            Widget.transaction do
              Widget.find(params[:id]).update!(name: "temporary")
              raise ActiveRecord::Rollback
            end
            return render json: { status: "rejected" }, status: :unprocessable_entity
          end

          Widget.find(params[:id]).update!(name: params.require(:name))
          render json: { status: "updated" }
        end

        def destroy
          return head :unauthorized if current_user.nil?
          return head :forbidden unless current_user["role"] == "member"

          Widget.find(params[:id]).destroy!
          head :no_content
        end
      METHODS
      File.write(controller_path, controller.sub(/^end\s*\z/, methods + "end\n"))

      report, code = discover(dir)
      assert_equal 0, code, report.inspect
      assert_equal "matched_on_probes", report.fetch("application_verification")
      probes = report.dig("request_replay", "authenticated_replay", "probes").to_h { |probe| [probe["label"], probe] }
      assert_equal true, probes.fetch("member_update").dig("state", "matched")
      assert_equal %w[widget_events widgets], probes.fetch("member_update").dig("state", "changed_tables")
      assert_equal true, probes.fetch("member_delete").dig("state", "matched")
      assert_equal %w[widget_events widgets], probes.fetch("member_delete").dig("state", "changed_tables")
      assert_equal true, probes.fetch("member_rejected_update").dig("state", "matched")
      assert_equal [], probes.fetch("member_rejected_update").dig("state", "changed_tables")

      request_spec = JSON.parse(File.read(File.join(dir, "rails_formal_request_probes.json")))
      update_expectation = request_spec.dig("coverage", "widgets#update", 0, "expected_state")
      update_expectation["changed_tables"] = []
      request_spec.fetch("probes").find { |probe| probe["label"] == "member_update" }["expected_state"]["changed_tables"] = []
      File.write(File.join(dir, "rails_formal_request_probes.json"), JSON.generate(request_spec))
      mutated, = discover(dir)
      update = mutated.dig("request_replay", "authenticated_replay", "probes").find { |probe| probe["label"] == "member_update" }
      assert_equal %w[widget_events widgets], update.dig("state", "changed_tables")
      assert_equal [], update.dig("state", "expected_changed_tables")
      assert_equal false, update.dig("state", "matched")
      assert_equal "counterexample", mutated.dig("request_replay", "authenticated_replay", "status")
      assert_equal "incomplete", mutated.fetch("application_verification")

      request_spec = JSON.parse(File.read(File.join(dir, "rails_formal_request_probes.json")))
      request_spec.dig("coverage", "widgets#update", 0, "expected_state")["changed_tables"] = %w[widget_events widgets]
      request_spec.fetch("probes").find { |probe| probe["label"] == "member_update" }["expected_state"]["changed_tables"] = %w[widget_events widgets]
      File.write(File.join(dir, "rails_formal_request_probes.json"), JSON.generate(request_spec))
      controller_source = File.read(controller_path).sub("raise ActiveRecord::Rollback", "nil")
      File.write(controller_path, controller_source)
      partial_commit, = discover(dir)
      failed_update = partial_commit.dig("request_replay", "authenticated_replay", "probes").find do |probe|
        probe["label"] == "member_rejected_update"
      end
      assert_equal %w[widget_events widgets], failed_update.dig("state", "changed_tables")
      assert_equal false, failed_update.dig("state", "matched")
      assert_equal "counterexample", partial_commit.dig("request_replay", "authenticated_replay", "status")
    end
  end

  def test_independent_job_probe_file_compares_an_unseen_rails_job_and_rejects_mismatch
    Dir.mktmpdir do |dir|
      write_independent_probe_app(dir, probes: independent_widget_probes, jobs: independent_widget_job_probes)
      report, code = discover(dir)
      jobs = report.fetch("job_replay")
      labels = jobs.fetch("probes").to_h { |probe| [probe["label"], probe] }
      assert_equal "RuntimeError", labels.fetch("pending_widget_job")["exception"]
      assert_equal "synced", labels.fetch("ready_widget_job")["observed"]
      assert_equal 1, labels.fetch("ready_widget_job_retry")["count"]
      assert_equal "matched_on_probes", jobs["status"]
      assert_equal "matched_on_probes", report.fetch("request_replay")["status"]
      assert_equal "matched_on_probes", report["application_verification"]
      assert_equal 0, code
      refute_equal "incomplete", report["application_verification"]
    end

    Dir.mktmpdir do |dir|
      write_independent_probe_app(dir, probes: independent_widget_probes,
                                  jobs: independent_widget_job_probes(pending_exception: "ArgumentError"))
      report, = discover(dir)
      pending = report.dig("job_replay", "probes").find { |probe| probe["label"] == "pending_widget_job" }
      assert_equal "RuntimeError", pending["exception"]
      assert_equal "ArgumentError", pending["expected_exception"]
      assert_equal false, pending["matched"]
      assert_equal "counterexample", report.dig("job_replay", "status")
      assert_equal "incomplete", report["application_verification"]
    end

    Dir.mktmpdir do |dir|
      write_independent_probe_app(dir, probes: independent_widget_probes, jobs: independent_widget_job_probes)
      FileUtils.rm_f(File.join(dir, "rails_formal_job_probes.json"))
      report, = discover(dir)
      assert_equal "incomplete", report.dig("job_replay", "status")
      assert_equal "incomplete", report["application_verification"]
      refute_equal "matched_on_probes", report["application_verification"]
    end
  end

  def test_job_probe_coverage_requires_every_job_class
    Dir.mktmpdir do |dir|
      jobs = independent_widget_job_probes
      write_independent_probe_app(dir, probes: independent_widget_probes, jobs: jobs)
      File.write(File.join(dir, "app/jobs/audit_job.rb"), <<~'JOB')
        class AuditJob
          def self.perform(name:)
            WidgetResult.create!(name: name, status: "audited")
          end
        end
      JOB
      FileUtils.mkdir_p(File.join(dir, "app/jobs/billing"))
      File.write(File.join(dir, "app/jobs/billing/invoice_job.rb"), <<~'JOB')
        module Billing
          class InvoiceJob
            def self.perform(code:)
              WidgetResult.create!(name: code, status: "invoiced")
            end
          end
        end
      JOB

      report, code = discover(dir)
      coverage = report.dig("job_replay", "job_coverage")
      assert_equal 0, code, report.inspect
      assert_equal "matched_on_probes", report.fetch("status")
      assert_equal ["AuditJob", "Billing::InvoiceJob", "WidgetJob"], coverage.fetch("required_classes")
      assert_equal ["WidgetJob"], coverage.fetch("covered_classes")
      assert_equal ["AuditJob", "Billing::InvoiceJob"], coverage.fetch("missing_classes")
      assert_equal "incomplete", report.dig("job_replay", "status")
      assert_equal "incomplete", report.fetch("application_verification")

      jobs.fetch("probes") << {
        "label" => "audit_widget_job", "class" => "AuditJob", "kwargs" => { "name" => "audit" },
        "expected_record" => { "model" => "WidgetResult", "find_by" => { "name" => "audit" },
                                "attributes" => { "status" => "audited" } }
      }
      jobs.fetch("probes") << {
        "label" => "billing_invoice_job", "class" => "Billing::InvoiceJob", "kwargs" => { "code" => "invoice" },
        "expected_record" => { "model" => "WidgetResult", "find_by" => { "name" => "invoice" },
                                "attributes" => { "status" => "invoiced" } }
      }
      File.write(File.join(dir, "rails_formal_job_probes.json"), JSON.pretty_generate(jobs))
      covered, covered_code = discover(dir)
      assert_equal 0, covered_code, covered.inspect
      assert_equal ["AuditJob", "Billing::InvoiceJob", "WidgetJob"],
        covered.dig("job_replay", "job_coverage", "covered_classes")
      assert_empty covered.dig("job_replay", "job_coverage", "missing_classes")
      assert_equal "matched_on_probes", covered.dig("job_replay", "status")
      assert_equal "matched_on_probes", covered.fetch("application_verification")

      File.write(File.join(dir, "app/jobs/application_job.rb"), <<~'JOB')
        class ApplicationJob
          def self.perform(name:)
            WidgetResult.create!(name: name, status: "base_job")
          end
        end
      JOB
      base_unprobed, = discover(dir)
      assert_equal ["ApplicationJob"], base_unprobed.dig("job_replay", "job_coverage", "missing_classes")
      assert_equal "incomplete", base_unprobed.fetch("application_verification")

      jobs.fetch("probes") << {
        "label" => "application_job", "class" => "ApplicationJob", "kwargs" => { "name" => "base" },
        "expected_record" => { "model" => "WidgetResult", "find_by" => { "name" => "base" },
                                "attributes" => { "status" => "base_job" } }
      }
      File.write(File.join(dir, "rails_formal_job_probes.json"), JSON.pretty_generate(jobs))
      base_covered, = discover(dir)
      assert_empty base_covered.dig("job_replay", "job_coverage", "missing_classes")
      assert_equal "matched_on_probes", base_covered.fetch("application_verification")

      File.write(File.join(dir, "app/jobs/dynamic_dispatch.rb"), <<~'JOB')
        class ExportDispatcher
          def self.perform; end
        end
      JOB
      unclassified, = discover(dir)
      assert_equal [{ "path" => "app/jobs/dynamic_dispatch.rb", "reason" => "no_job_class_found" }],
        unclassified.dig("job_replay", "job_coverage", "unclassified_files")
      assert_equal "incomplete", unclassified.dig("job_replay", "status")
      assert_equal "incomplete", unclassified.fetch("application_verification")
    end
  end

  def test_application_job_subclass_without_job_suffix_requires_its_own_probe
    Dir.mktmpdir do |dir|
      jobs = independent_widget_job_probes
      write_independent_probe_app(dir, probes: independent_widget_probes, jobs: jobs)
      File.write(File.join(dir, "app/jobs/export_dispatcher.rb"), <<~'JOB')
        class ExportDispatcher < ApplicationJob
          def self.perform(name:)
            WidgetResult.create!(name: name, status: "exported")
          end
        end
      JOB
      File.write(File.join(dir, "app/jobs/regional_export.rb"), <<~'JOB')
        class RegionalExport < ExportDispatcher
        end
      JOB

      unprobed, code = discover(dir)
      coverage = unprobed.dig("job_replay", "job_coverage")
      assert_equal 0, code, unprobed.inspect
      assert_equal ["ExportDispatcher", "RegionalExport", "WidgetJob"], coverage.fetch("required_classes")
      assert_equal ["ExportDispatcher", "RegionalExport"], coverage.fetch("missing_classes")
      assert_equal "incomplete", unprobed.fetch("application_verification")

      jobs.fetch("probes") << {
        "label" => "export_dispatcher", "class" => "ExportDispatcher", "kwargs" => { "name" => "report" },
        "expected_record" => { "model" => "WidgetResult", "find_by" => { "name" => "report" },
                                "attributes" => { "status" => "exported" } }
      }
      File.write(File.join(dir, "rails_formal_job_probes.json"), JSON.pretty_generate(jobs))
      parent_only, parent_only_code = discover(dir)
      assert_equal 0, parent_only_code, parent_only.inspect
      assert_equal ["RegionalExport"], parent_only.dig("job_replay", "job_coverage", "missing_classes")
      assert_equal "incomplete", parent_only.fetch("application_verification")

      jobs.fetch("probes") << {
        "label" => "regional_export", "class" => "RegionalExport", "kwargs" => { "name" => "regional" },
        "expected_record" => { "model" => "WidgetResult", "find_by" => { "name" => "regional" },
                                "attributes" => { "status" => "exported" } }
      }
      File.write(File.join(dir, "rails_formal_job_probes.json"), JSON.pretty_generate(jobs))
      covered, covered_code = discover(dir)
      assert_equal 0, covered_code, covered.inspect
      assert_equal "matched_on_probes", covered.dig("job_replay", "status")
      assert_empty covered.dig("job_replay", "job_coverage", "missing_classes")
      assert_equal "matched_on_probes", covered.fetch("application_verification")
    end
  end

  def test_active_job_enqueue_execution_exception_and_retry_match_independent_state
    Dir.mktmpdir do |dir|
      write_independent_probe_app(dir, probes: independent_widget_probes, jobs: independent_active_job_probes)
      application = File.join(dir, "config/application.rb")
      File.write(application, File.read(application).sub('require "active_record/railtie"',
                                                         "require \"active_record/railtie\"\nrequire \"active_job/railtie\""))
      File.write(File.join(dir, "app/jobs/widget_job.rb"), <<~'JOB')
        class WidgetJob < ActiveJob::Base
          queue_as :maintenance

          def perform(name)
            widget = Widget.find_by!(name: name)
            raise "pending" if widget.name == "pending"

            WidgetResult.find_or_create_by!(name: widget.name) { |row| row.status = "synced" }
          end
        end
      JOB

      report, code = discover(dir)
      assert_equal 0, code, report.inspect
      jobs = report.fetch("job_replay")
      assert_equal "matched_on_probes", jobs.fetch("status")
      rows = jobs.fetch("probes").to_h { |probe| [probe["label"], probe] }
      assert_equal "RuntimeError", rows.fetch("active_pending")["exception"]
      assert_equal 1, rows.fetch("active_pending")["enqueue_count"]
      assert_equal [], rows.fetch("active_pending").dig("state", "changed_tables")
      assert_equal 1, rows.fetch("active_ready")["performed_count"]
      assert_equal ["widget_results"], rows.fetch("active_ready").dig("state", "changed_tables")
      assert_equal true, rows.fetch("active_ready").dig("state", "matched")
      assert_equal 1, rows.fetch("active_ready_retry").dig("state", "checks").find { |check| check["kind"] == "count" }["observed"]
      assert_equal [], rows.fetch("active_ready_retry").dig("state", "changed_tables")
      assert_equal "matched_on_probes", report.fetch("application_verification")

      jobs_spec = JSON.parse(File.read(File.join(dir, "rails_formal_job_probes.json")))
      jobs_spec.fetch("probes").find { |probe| probe["label"] == "active_ready" }.dig("expected_enqueue")["queue"] = "wrong"
      File.write(File.join(dir, "rails_formal_job_probes.json"), JSON.generate(jobs_spec))
      mutated, = discover(dir)
      assert_equal "counterexample", mutated.dig("job_replay", "status")
      assert_equal "incomplete", mutated.fetch("application_verification")

      jobs_spec.fetch("probes").find { |probe| probe["label"] == "active_ready" }.dig("expected_enqueue")["queue"] = "maintenance"
      File.write(File.join(dir, "rails_formal_job_probes.json"), JSON.generate(jobs_spec))
      job_path = File.join(dir, "app/jobs/widget_job.rb")
      source = File.read(job_path).sub(
        'raise "pending" if widget.name == "pending"',
        'if widget.name == "pending"; WidgetResult.create!(name: "pending", status: "partial"); raise "pending"; end'
      )
      File.write(job_path, source)
      partial_effect, = discover(dir)
      pending = partial_effect.dig("job_replay", "probes").find { |probe| probe["label"] == "active_pending" }
      assert_equal ["widget_results"], pending.dig("state", "changed_tables")
      assert_equal false, pending.dig("state", "matched")
      assert_equal "counterexample", partial_effect.dig("job_replay", "status")
      assert_equal "incomplete", partial_effect.fetch("application_verification")
    end
  end

  def test_request_enqueued_active_job_is_executed_and_compared_end_to_end
    Dir.mktmpdir do |dir|
      request_probes = independent_widget_probes
      request_probes["seeds"] = [{ "model" => "Widget", "attributes" => { "name" => "job_ready" } }]
      expected_jobs = [{ "class" => "WidgetJob", "queue" => "maintenance", "args" => ["job_ready"] }]
      scenario = { "scenario" => "member_enqueue", "verb" => "POST", "path" => "/widgets/enqueue",
                   "authenticated" => true, "principal" => { "role" => "member" },
                   "params" => { "name" => "job_ready" }, "expected_status" => 202,
                   "expected_body" => { "status" => "enqueued" },
                   "expected_state" => { "changed_tables" => [] },
                   "expected_enqueued_jobs" => expected_jobs }
      request_probes["coverage"]["widgets#enqueue"] = [scenario]
      request_probes["probes"] << { "label" => "enqueue_widget_job", "scenario" => "member_enqueue",
        "verb" => "POST", "path" => "/widgets/enqueue", "user" => { "role" => "member" },
        "params" => { "name" => "job_ready" }, "expected_status" => 202,
        "expected_body" => { "status" => "enqueued" }, "expected_state" => { "changed_tables" => [] },
        "expected_enqueued_jobs" => expected_jobs }

      jobs = independent_active_job_probes
      jobs["probes"] << { "label" => "active_from_request", "active_job" => true, "class" => "WidgetJob",
        "from_request" => "enqueue_widget_job", "expected_enqueue" => expected_jobs.first.merge("count" => 1),
        "perform_enqueued" => true,
        "expected_record" => { "model" => "WidgetResult", "find_by" => { "name" => "job_ready" },
                               "attributes" => { "status" => "synced" } },
        "expected_state" => { "changed_tables" => ["widget_results"],
          "records" => [{ "model" => "WidgetResult", "find_by" => { "name" => "job_ready" },
                          "attributes" => { "status" => "synced" } }],
          "counts" => [{ "model" => "WidgetResult", "where" => { "name" => "job_ready" }, "count" => 1 }] } }
      write_independent_probe_app(dir, probes: request_probes, jobs: jobs)
      application = File.join(dir, "config/application.rb")
      File.write(application, File.read(application).sub('require "active_record/railtie"',
                                                         "require \"active_record/railtie\"\nrequire \"active_job/railtie\""))
      File.write(File.join(dir, "app/jobs/widget_job.rb"), <<~'JOB')
        class WidgetJob < ActiveJob::Base
          queue_as :maintenance

          def perform(name)
            widget = Widget.find_by!(name: name)
            raise "pending" if widget.name == "pending"

            WidgetResult.find_or_create_by!(name: widget.name) { |row| row.status = "synced" }
          end
        end
      JOB
      File.write(File.join(dir, "config/routes.rb"), <<~'ROUTES')
        Rails.application.routes.draw do
          post "/widgets", to: "widgets#create"
          post "/widgets/enqueue", to: "widgets#enqueue"
        end
      ROUTES
      controller = File.join(dir, "app/controllers/widgets_controller.rb")
      actions = <<~'ACTIONS'
        def enqueue
          return head :unauthorized if current_user.nil?
          return head :forbidden unless current_user["role"] == "member"

          WidgetJob.perform_later(params.require(:name))
          render json: { status: "enqueued" }, status: :accepted
        rescue StandardError => error
          render json: { error: error.class.name, message: error.message }, status: :internal_server_error
        end
      ACTIONS
      File.write(controller, File.read(controller).sub(/\nend\s*\z/, "\n#{actions}end\n"))
      report, code = discover(dir)
      assert_equal 0, code, report.inspect
      request = report.dig("request_replay", "authenticated_replay", "probes").find { |row| row["label"] == "enqueue_widget_job" }
      assert_equal true, request["matched"]
      assert_equal [{ "class" => "WidgetJob", "queue" => "maintenance" }], request["enqueued_jobs"]
      job = report.fetch("job_replay").fetch("probes").find { |row| row["label"] == "active_from_request" }
      assert_equal 1, job["performed_count"]
      assert_equal "enqueue_widget_job", job["source_request"]
      assert_equal ["widget_results"], job.dig("state", "changed_tables")
      assert_equal true, job["matched"]
    end
  end

  def test_consumer_callback_mutation_is_not_matched
    consumer = File.join(ROOT, "test/fixtures/rails_demo/neutral_rails_consumer")
    Dir.mktmpdir do |dir|
      FileUtils.cp_r(Dir.glob(File.join(consumer, "*")), dir)
      path = File.join(dir, "app/models/approval_request.rb")
      File.write(path, File.read(path).sub(/^end\s*\z/, "  before_save { self.tenant_key = nil }\nend\n"))
      report, code = discover(dir)
      assert_equal 1, code
      assert_equal "incomplete", report["status"]
      row = report.fetch("models").find { |item| item["model"] == "ApprovalRequest" }
      refute_nil row, report.inspect
      refute_equal "matched_on_probes", row["status"]
    end
  end

  def test_numericality_other_than_and_allow_nil_replay
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~'APP'
          class CombinedScore < ActiveRecord::Base
            self.table_name = "combined_scores"
            validates :score, numericality: { other_than: 0, allow_nil: true }
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts 'ActiveRecord::Schema.define { create_table(:combined_scores) { |t| t.integer :score } }'
      end

      out, err, status = run_model(dir, "CombinedScore", { "score" => 1 })
      assert_equal 0, status.exitstatus, "#{err}\n#{out}"
      report = JSON.parse(out)
      assert_equal "matched_on_probes", report.fetch("status"), report.inspect
      assert_empty report.fetch("probes").select { |probe| probe["saved"] != probe["predicted"] }
      score_probes = report.fetch("probes").select { |probe| probe["attribute"] == "score" }
      observed = score_probes.to_h { |probe| [probe.fetch("input"), probe.fetch("saved")] }
      assert_equal true, observed.fetch(nil)
      assert_equal false, observed.fetch(0)
      assert_equal true, observed.fetch(1)
    end
  end

  def test_dependent_destroy_probe_matches_and_rolls_back
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~'APP'
          class ParentRecord < ActiveRecord::Base
            self.table_name = "parent_records"
            validates :name, presence: true
            has_many :child_records, class_name: "ChildRecord", foreign_key: :parent_record_id,
                     dependent: :destroy
          end
          class ChildRecord < ActiveRecord::Base
            self.table_name = "child_records"
            belongs_to :parent_record, class_name: "ParentRecord", foreign_key: :parent_record_id
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts <<~'SCHEMA'
          ActiveRecord::Schema.define do
            create_table :parent_records do |t|
              t.string :name, null: false
            end
            create_table :child_records do |t|
              t.integer :parent_record_id, null: false
              t.string :label
            end
          end
        SCHEMA
      end

      out, err, status = run_model(dir, "ParentRecord", { "name" => "parent" })
      assert_equal 0, status.exitstatus, "#{err}\n#{out}"
      report = JSON.parse(out)
      assert_equal "matched_on_probes", report.fetch("status"), report.inspect
      probes = report.fetch("association_deletion_probes")
      assert_equal 1, probes.length
      probe = probes.first
      assert_equal "child_records", probe.fetch("association")
      assert_equal "destroy", probe.fetch("policy")
      assert_equal "matched", probe.fetch("status")
      assert_equal true, probe.fetch("accepted")
      assert_equal(-1, probe.fetch("parent_count_delta"))
      assert_equal(-probe.fetch("child_count_before"), probe.fetch("child_count_delta"))
      assert_equal true, probe.fetch("matched")
      assert_equal true, probe.fetch("rolled_back")
      assert_equal probe.fetch("frame_before").keys.sort, probe.fetch("frame_after").keys.sort
    end
  end

  def test_dependent_restrict_with_error_probe_rejects_and_preserves_rows
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~'APP'
          class RestrictedParent < ActiveRecord::Base
            self.table_name = "restricted_parents"
            validates :name, presence: true
            has_many :restricted_children, class_name: "RestrictedChild", foreign_key: :restricted_parent_id,
                     dependent: :restrict_with_error
          end
          class RestrictedChild < ActiveRecord::Base
            self.table_name = "restricted_children"
            belongs_to :restricted_parent, class_name: "RestrictedParent", foreign_key: :restricted_parent_id
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts <<~'SCHEMA'
          ActiveRecord::Schema.define do
            create_table :restricted_parents do |t|
              t.string :name, null: false
            end
            create_table :restricted_children do |t|
              t.integer :restricted_parent_id, null: false
              t.string :label
            end
          end
        SCHEMA
      end

      out, err, status = run_model(dir, "RestrictedParent", { "name" => "parent" })
      assert_equal 0, status.exitstatus, "#{err}\n#{out}"
      report = JSON.parse(out)
      assert_equal "matched_on_probes", report.fetch("status"), report.inspect
      probes = report.fetch("association_deletion_probes")
      assert_equal 1, probes.length
      probe = probes.first
      assert_equal "restricted_children", probe.fetch("association")
      assert_equal "restrict_with_error", probe.fetch("policy")
      assert_equal "matched", probe.fetch("status")
      assert_equal false, probe.fetch("accepted")
      assert_equal 0, probe.fetch("parent_count_delta")
      assert_equal 0, probe.fetch("child_count_delta")
      assert_equal true, probe.fetch("errors_present")
      refute_empty probe.fetch("errors")
      assert_equal true, probe.fetch("matched")
      assert_equal true, probe.fetch("rolled_back")
    end
  end

  def test_dependent_nullify_probe_matches_nullable_fk_and_restores_original_fk
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~'APP'
          class NullifyParent < ActiveRecord::Base
            self.table_name = "nullify_parents"
            validates :name, presence: true
            has_many :nullify_children, class_name: "NullifyChild", foreign_key: :nullify_parent_id,
                     dependent: :nullify
          end
          class NullifyChild < ActiveRecord::Base
            self.table_name = "nullify_children"
            belongs_to :nullify_parent, class_name: "NullifyParent", foreign_key: :nullify_parent_id
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts <<~'SCHEMA'
          ActiveRecord::Schema.define do
            create_table :nullify_parents do |t|
              t.string :name, null: false
            end
            create_table :nullify_children do |t|
              t.integer :nullify_parent_id
              t.string :label
            end
          end
        SCHEMA
      end

      out, err, status = run_model(dir, "NullifyParent", { "name" => "parent" })
      assert_equal 0, status.exitstatus, "#{err}\n#{out}"
      report = JSON.parse(out)
      assert_equal "matched_on_probes", report.fetch("status"), report.inspect
      probes = report.fetch("association_deletion_probes")
      assert_equal 1, probes.length
      probe = probes.first
      assert_equal "nullify_children", probe.fetch("association")
      assert_equal "nullify", probe.fetch("policy")
      assert_equal "matched", probe.fetch("status")
      assert_equal true, probe.fetch("matched")
      assert_equal true, probe.fetch("accepted")
      assert_equal(-1, probe.fetch("parent_count_delta"))
      assert_equal 0, probe.fetch("child_count_delta")
      assert_equal "nullify_parent_id", probe.fetch("child_foreign_key")
      assert_equal true, probe.fetch("child_foreign_key_nullable")
      refute_nil probe.fetch("child_foreign_key_before")
      assert_nil probe.fetch("child_foreign_key_after")
      assert_equal true, probe.fetch("child_foreign_key_nullified")
      assert_equal true, probe.fetch("rolled_back")
      assert_equal probe.fetch("frame_restored").keys.sort, probe.fetch("frame_before").keys.sort
    end
  end

  def test_dependent_delete_all_probe_matches_and_bypasses_child_destroy_callbacks
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~'APP'
          class DeleteAllParent < ActiveRecord::Base
            self.table_name = "delete_all_parents"
            validates :name, presence: true
            has_many :delete_all_children, class_name: "DeleteAllChild", foreign_key: :delete_all_parent_id,
                     dependent: :delete_all
          end
          class DeleteAllChild < ActiveRecord::Base
            self.table_name = "delete_all_children"
            belongs_to :delete_all_parent, class_name: "DeleteAllParent", foreign_key: :delete_all_parent_id
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts <<~'SCHEMA'
          ActiveRecord::Schema.define do
            create_table :delete_all_parents do |t|
              t.string :name, null: false
            end
            create_table :delete_all_children do |t|
              t.integer :delete_all_parent_id, null: false
              t.string :label
            end
          end
        SCHEMA
      end

      out, err, status = run_model(dir, "DeleteAllParent", { "name" => "parent" })
      assert_equal 0, status.exitstatus, "#{err}\n#{out}"
      report = JSON.parse(out)
      assert_equal "matched_on_probes", report.fetch("status"), report.inspect
      probes = report.fetch("association_deletion_probes")
      assert_equal 1, probes.length
      probe = probes.first
      assert_equal "delete_all_children", probe.fetch("association")
      assert_equal "delete_all", probe.fetch("policy")
      assert_equal "matched", probe.fetch("status")
      assert_equal true, probe.fetch("matched")
      assert_equal true, probe.fetch("accepted")
      assert_equal(-1, probe.fetch("parent_count_delta"))
      assert_equal(-1, probe.fetch("child_count_delta"))
      assert_equal(-probe.fetch("child_count_before"), probe.fetch("child_count_delta"))
      assert_equal true, probe.fetch("bypasses_child_destroy_callbacks")
      assert_equal true, probe.fetch("rolled_back")
    end
  end

  def test_dependent_restrict_with_exception_probe_matches_and_rolls_back
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~'APP'
          class ExceptionParent < ActiveRecord::Base
            self.table_name = "exception_parents"
            validates :name, presence: true
            has_many :exception_children, class_name: "ExceptionChild", foreign_key: :exception_parent_id,
                     dependent: :restrict_with_exception
          end
          class ExceptionChild < ActiveRecord::Base
            self.table_name = "exception_children"
            belongs_to :exception_parent, class_name: "ExceptionParent", foreign_key: :exception_parent_id
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts <<~'SCHEMA'
          ActiveRecord::Schema.define do
            create_table :exception_parents do |t|
              t.string :name, null: false
            end
            create_table :exception_children do |t|
              t.integer :exception_parent_id, null: false
              t.string :label
            end
          end
        SCHEMA
      end

      out, err, status = run_model(dir, "ExceptionParent", { "name" => "parent" })
      assert_equal 0, status.exitstatus, "#{err}\n#{out}"
      report = JSON.parse(out)
      assert_equal "matched_on_probes", report.fetch("status"), report.inspect
      probes = report.fetch("association_deletion_probes")
      assert_equal 1, probes.length
      probe = probes.first
      assert_equal "exception_children", probe.fetch("association")
      assert_equal "has_many", probe.fetch("macro")
      assert_equal "restrict_with_exception", probe.fetch("policy")
      assert_equal "matched", probe.fetch("status")
      assert_equal false, probe.fetch("accepted")
      assert_equal "ActiveRecord::DeleteRestrictionError", probe.fetch("destroy_exception")
      assert_equal 0, probe.fetch("parent_count_delta")
      assert_equal 0, probe.fetch("child_count_delta")
      assert_equal true, probe.fetch("matched")
      assert_equal true, probe.fetch("rolled_back")
    end
  end

  def test_dependent_custom_proc_and_unmodeled_policy_stay_unsupported
    association = Struct.new(:name, :options, :macro)
    replay = RailsFormal::ActiveRecordRuleReplay.allocate
    fake_proc = association.new(:custom_children, { dependent: ->(_owner) {} }, :has_many)
    custom = replay.send(:association_deletion_probe, fake_proc)
    assert_equal "custom_children", custom.fetch("association")
    assert_equal "has_many", custom.fetch("macro")
    assert_equal "custom_proc", custom.fetch("policy")
    assert_equal "unsupported", custom.fetch("status")
    assert_equal "unmodeled_dependent_policy", custom.fetch("reason")
    refute custom.key?("matched")

    fake_unmodeled = association.new(:async_children, { dependent: :destroy_async }, :has_many)
    unmodeled = replay.send(:association_deletion_probe, fake_unmodeled)
    assert_equal "async_children", unmodeled.fetch("association")
    assert_equal "has_many", unmodeled.fetch("macro")
    assert_equal "destroy_async", unmodeled.fetch("policy")
    assert_equal "unsupported", unmodeled.fetch("status")
    assert_equal "unmodeled_dependent_policy", unmodeled.fetch("reason")
    refute unmodeled.key?("matched")
  end

  def test_has_one_destroy_probe_matches_and_rolls_back
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~'APP'
          class OneParent < ActiveRecord::Base
            self.table_name = "one_parents"
            validates :name, presence: true
            has_one :one_child, class_name: "OneChild", foreign_key: :one_parent_id,
                    dependent: :destroy
          end
          class OneChild < ActiveRecord::Base
            self.table_name = "one_children"
            belongs_to :one_parent, class_name: "OneParent", foreign_key: :one_parent_id
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts <<~'SCHEMA'
          ActiveRecord::Schema.define do
            create_table :one_parents do |t|
              t.string :name, null: false
            end
            create_table :one_children do |t|
              t.integer :one_parent_id, null: false
              t.string :label
            end
          end
        SCHEMA
      end

      out, err, status = run_model(dir, "OneParent", { "name" => "parent" })
      assert_equal 0, status.exitstatus, "#{err}\n#{out}"
      report = JSON.parse(out)
      assert_equal "matched_on_probes", report.fetch("status"), report.inspect
      probes = report.fetch("association_deletion_probes")
      assert_equal 1, probes.length
      probe = probes.first
      assert_equal "one_child", probe.fetch("association")
      assert_equal "has_one", probe.fetch("macro")
      assert_equal "destroy", probe.fetch("policy")
      assert_equal "matched", probe.fetch("status")
      assert_equal true, probe.fetch("accepted")
      assert_equal(-1, probe.fetch("parent_count_delta"))
      assert_equal(-1, probe.fetch("child_count_delta"))
      assert_equal true, probe.fetch("matched")
      assert_equal true, probe.fetch("rolled_back")
    end
  end

  def test_has_one_nullify_probe_matches_nullable_fk
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~'APP'
          class OneNullifyParent < ActiveRecord::Base
            self.table_name = "one_nullify_parents"
            validates :name, presence: true
            has_one :one_nullify_child, class_name: "OneNullifyChild", foreign_key: :one_nullify_parent_id,
                    dependent: :nullify
          end
          class OneNullifyChild < ActiveRecord::Base
            self.table_name = "one_nullify_children"
            belongs_to :one_nullify_parent, class_name: "OneNullifyParent", foreign_key: :one_nullify_parent_id
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts <<~'SCHEMA'
          ActiveRecord::Schema.define do
            create_table :one_nullify_parents do |t|
              t.string :name, null: false
            end
            create_table :one_nullify_children do |t|
              t.integer :one_nullify_parent_id
              t.string :label
            end
          end
        SCHEMA
      end

      out, err, status = run_model(dir, "OneNullifyParent", { "name" => "parent" })
      assert_equal 0, status.exitstatus, "#{err}\n#{out}"
      report = JSON.parse(out)
      assert_equal "matched_on_probes", report.fetch("status"), report.inspect
      probes = report.fetch("association_deletion_probes")
      assert_equal 1, probes.length
      probe = probes.first
      assert_equal "one_nullify_child", probe.fetch("association")
      assert_equal "has_one", probe.fetch("macro")
      assert_equal "nullify", probe.fetch("policy")
      assert_equal "matched", probe.fetch("status")
      assert_equal true, probe.fetch("accepted")
      assert_equal(-1, probe.fetch("parent_count_delta"))
      assert_equal 0, probe.fetch("child_count_delta")
      assert_equal true, probe.fetch("child_foreign_key_nullified")
      assert_nil probe.fetch("child_foreign_key_after")
      assert_equal true, probe.fetch("rolled_back")
    end
  end

  def test_has_one_restrict_with_error_probe_rejects_and_preserves_rows
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~'APP'
          class OneRestrictedParent < ActiveRecord::Base
            self.table_name = "one_restricted_parents"
            validates :name, presence: true
            has_one :one_restricted_child, class_name: "OneRestrictedChild",
                    foreign_key: :one_restricted_parent_id, dependent: :restrict_with_error
          end
          class OneRestrictedChild < ActiveRecord::Base
            self.table_name = "one_restricted_children"
            belongs_to :one_restricted_parent, class_name: "OneRestrictedParent",
                       foreign_key: :one_restricted_parent_id
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts <<~'SCHEMA'
          ActiveRecord::Schema.define do
            create_table :one_restricted_parents do |t|
              t.string :name, null: false
            end
            create_table :one_restricted_children do |t|
              t.integer :one_restricted_parent_id, null: false
              t.string :label
            end
          end
        SCHEMA
      end

      out, err, status = run_model(dir, "OneRestrictedParent", { "name" => "parent" })
      assert_equal 0, status.exitstatus, "#{err}\n#{out}"
      report = JSON.parse(out)
      assert_equal "matched_on_probes", report.fetch("status"), report.inspect
      probes = report.fetch("association_deletion_probes")
      assert_equal 1, probes.length
      probe = probes.first
      assert_equal "one_restricted_child", probe.fetch("association")
      assert_equal "has_one", probe.fetch("macro")
      assert_equal "restrict_with_error", probe.fetch("policy")
      assert_equal "matched", probe.fetch("status")
      assert_equal false, probe.fetch("accepted")
      assert_equal 0, probe.fetch("parent_count_delta")
      assert_equal 0, probe.fetch("child_count_delta")
      assert_equal true, probe.fetch("errors_present")
      assert_equal true, probe.fetch("rolled_back")
    end
  end

  def test_anchored_format_exact_literal_validator_replays_and_rejects_complex
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~'APP'
          class ExactFormatRecord < ActiveRecord::Base
            self.table_name = "exact_format_records"
            validates :code, format: { with: /\AOK_1\z/ }
            validates :blank_code, format: { with: /\AOK\z/, allow_blank: true }
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts <<~'SCHEMA'
          ActiveRecord::Schema.define do
            create_table :exact_format_records do |t|
              t.string :code, null: false
              t.string :blank_code
            end
          end
        SCHEMA
      end
      report, code = discover(dir)
      row = report.fetch("models").find { |model| model["model"] == "ExactFormatRecord" }
      assert_equal 0, code, row.inspect
      assert_equal "matched_on_probes", row.fetch("status"), row.inspect
      assert_empty row.fetch("unsupported")
      rules = row.fetch("rules").select { |rule| rule["kind"] == "anchored_format" }
      assert_equal %w[blank_code code], rules.map { |rule| rule["attribute"] }.sort
      code_rule = rules.find { |rule| rule["attribute"] == "code" }
      assert_equal "OK_1", code_rule.fetch("exact")
      refute code_rule.key?("prefix")
      refute code_rule.key?("suffix")

      code_probes = row.fetch("probes").select { |probe| probe["attribute"] == "code" }
                        .to_h { |probe| [probe["input"], probe["saved"]] }
      assert_equal false, code_probes.fetch(nil)
      assert_equal false, code_probes.fetch("")
      assert_equal true, code_probes.fetch("OK_1")
      assert_equal false, code_probes.fetch("OK_1!")
      assert_equal false, code_probes.fetch("xOK_1")
      assert_empty row.fetch("probes").select { |probe| probe["saved"] != probe["predicted"] }

      blank_probes = row.fetch("probes").select { |probe| probe["attribute"] == "blank_code" }
                         .to_h { |probe| [probe["input"], probe["saved"]] }
      assert_equal true, blank_probes.fetch(nil)
      assert_equal true, blank_probes.fetch("")
      assert_equal true, blank_probes.fetch("OK")
      assert_equal false, blank_probes.fetch("OK!")
      assert_equal false, blank_probes.fetch("xOK")
    end

    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~'APP'
          class ComplexExactFormatRecord < ActiveRecord::Base
            self.table_name = "complex_exact_format_records"
            validates :alternation_code, format: { with: /\A(foo|bar)\z/ }
            validates :case_code, format: { with: /\AOK\z/i }
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts <<~'SCHEMA'
          ActiveRecord::Schema.define do
            create_table :complex_exact_format_records do |t|
              t.string :alternation_code
              t.string :case_code
            end
          end
        SCHEMA
      end
      report, code = discover(dir)
      row = report.fetch("models").find { |model| model["model"] == "ComplexExactFormatRecord" }
      assert_equal 1, code, row.inspect
      assert_equal "unsupported", row.fetch("status")
      assert_equal %w[alternation_code case_code],
                   row.fetch("unsupported").map { |entry| entry["attribute"] }.sort
      assert row.fetch("unsupported").all? { |entry| entry["kind"] == "format" }
      refute row.fetch("rules").any? { |rule| rule["kind"] == "anchored_format" }
    end
  end

  def test_has_one_restrict_with_exception_probe_raises_and_accepts_without_child
    with_app do |dir|
      File.open(File.join(dir, "config/environment.rb"), "a") do |file|
        file.puts <<~'APP'
          class OneExceptionParent < ActiveRecord::Base
            self.table_name = "one_exception_parents"
            validates :name, presence: true
            has_one :one_exception_child, class_name: "OneExceptionChild",
                    foreign_key: :one_exception_parent_id, dependent: :restrict_with_exception
          end
          class OneExceptionChild < ActiveRecord::Base
            self.table_name = "one_exception_children"
            belongs_to :one_exception_parent, class_name: "OneExceptionParent",
                       foreign_key: :one_exception_parent_id
          end
        APP
      end
      File.open(File.join(dir, "db/schema.rb"), "a") do |file|
        file.puts <<~'SCHEMA'
          ActiveRecord::Schema.define do
            create_table :one_exception_parents do |t|
              t.string :name, null: false
            end
            create_table :one_exception_children do |t|
              t.integer :one_exception_parent_id, null: false
              t.string :label
            end
          end
        SCHEMA
      end

      out, err, status = run_model(dir, "OneExceptionParent", { "name" => "parent" })
      assert_equal 0, status.exitstatus, "#{err}\n#{out}"
      report = JSON.parse(out)
      assert_equal "matched_on_probes", report.fetch("status"), report.inspect
      probes = report.fetch("association_deletion_probes")
      assert_equal 1, probes.length
      probe = probes.first
      assert_equal "one_exception_child", probe.fetch("association")
      assert_equal "has_one", probe.fetch("macro")
      assert_equal "restrict_with_exception", probe.fetch("policy")
      assert_equal "matched", probe.fetch("status")
      assert_equal false, probe.fetch("accepted")
      assert_equal "ActiveRecord::DeleteRestrictionError", probe.fetch("destroy_exception")
      assert_equal 0, probe.fetch("parent_count_delta")
      assert_equal 0, probe.fetch("child_count_delta")
      assert_equal true, probe.fetch("matched")
      assert_equal true, probe.fetch("rolled_back")

      without_child = probe.fetch("without_child")
      assert_equal "matched", without_child.fetch("status")
      assert_equal true, without_child.fetch("matched")
      assert_equal true, without_child.fetch("accepted")
      assert_nil without_child.fetch("destroy_exception")
      assert_equal(-1, without_child.fetch("parent_count_delta"))
      assert_equal true, probe.fetch("rolled_back")
    end
  end

  def test_w168d_model_validation_lean_axioms
    build, build_status = Open3.capture2e("lake", "build", "Rails.ModelValidation", chdir: ROOT)
    assert build_status.success?, build
    names = %w[
      format_prefix_and_suffix_accepts_iff
      format_exact_literal_accepts_iff
      has_one_restrict_with_error_rejects_with_child
      has_one_restrict_with_error_accepts_without_child
      has_one_restrict_with_exception_raises_with_child
      has_one_restrict_with_exception_accepts_without_child
      exclusion_rejects_member
      exclusion_accepts_nonmember
      exclusion_allow_nil_accepts_none
    ]
    source = "import Rails.ModelValidation\n" + names.map do |name|
      "#print axioms Rails.ModelValidation.#{name}\n"
    end.join
    output, err, status = Open3.capture3("lake", "env", "lean", "--stdin", chdir: ROOT, stdin_data: source)
    combined = [output, err].join
    assert status.success?, "#{err}\n#{combined}"
    refute_includes combined, "sorryAx"
    refute_includes combined, "Lean.ofReduceBool"
    refute_includes combined, "Lean.trustCompiler"
    names.each do |name|
      full = "Rails.ModelValidation.#{name}"
      match = combined.match(/'#{Regexp.escape(full)}' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)/m)
      assert match, "#{name} axiom output missing:\n#{combined}"
      next unless match[1]

      axioms = match[1].split(",").map(&:strip)
      assert_empty axioms - %w[propext Classical.choice Quot.sound], "#{name}: #{axioms.inspect}"
    end
  end
end
