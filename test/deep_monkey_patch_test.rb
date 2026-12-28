# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/deep_monkey_patch"

class DeepMonkeyPatchTest < Minitest::Test
  MODULE = RailsFormal::DeepMonkeyPatch

  def assert_always_unknown(report)
    MODULE::ALWAYS_UNKNOWN.each do |key, value|
      assert_equal value, report[key], "Boundary #{key} must stay unknown"
      assert_equal "unknown", report[key]
    end
  end

  def assert_no_checked_or_proved(value)
    case value
    when Hash
      value.each_value { |child| assert_no_checked_or_proved(child) }
    when Array
      value.each { |child| assert_no_checked_or_proved(child) }
    when String
      refute_equal "checked", value
      refute_equal "proved", value
    end
  end

  def assert_valid_certificate(report, output_dir)
    cert = report.fetch("certificate")
    assert_equal "proved", cert["status"], cert.inspect
    cert_path = File.join(output_dir, cert.fetch("file"))
    assert File.file?(cert_path), "missing certificate #{cert_path}"
    text = File.read(cert_path, encoding: "UTF-8")
    assert_equal Digest::SHA256.hexdigest(text), cert["sha256"]
    assert text.ascii_only?, "certificate must be ASCII-only"
    refute_match(/\b(?:sorry|admit|axiom|native_decide|partial)\b/, text)
    assert_includes text, "namespace DeepMonkeyPatch"
    text
  end

  def test_live_cruby_version_is_3_4_13
    assert_equal MODULE::RUBY_REQUIREMENT, RUBY_VERSION
  end

  def test_base_lean_file_compiles_with_zero_warnings_and_required_theorems
    lean_file = File.join(MODULE.repo_root, "Rails/DeepMonkeyPatch.lean")
    text = File.read(lean_file, encoding: "UTF-8")
    assert text.ascii_only?, "Rails/DeepMonkeyPatch.lean must be ASCII-only"
    refute_match(/\b(?:sorry|admit|axiom|native_decide|partial)\b/, text)
    required = %w[
      mro_precedence_singleton_prepend_class_include
      alias_method_preserves_old_impl_after_reopen
      inline_cache_invalidated_on_monkeypatch
      bop_fastpath_sound_when_intact
      bop_redefinition_invalidates_fastpath_witness
      unbounded_external_eval_patch_fails_closed
    ]
    required.each { |name| assert_includes text, "theorem #{name}" }

    stdout, stderr, status = Open3.capture3("lean", lean_file, chdir: MODULE.repo_root)
    assert_equal 0, status.exitstatus, stdout + stderr
    assert_equal "", stdout.strip, "lean emitted stdout: #{stdout}"
    assert_equal "", stderr.strip, "lean emitted stderr: #{stderr}"
  end

  def test_scenario_mro_precedence_hierarchy_live_and_lean_certificate
    Dir.mktmpdir do |root|
      out = File.join(root, "mro")
      report = MODULE.evaluate({"scenario" => "mro_precedence_hierarchy"}, out)
      assert_equal "checked", report["status"], report.inspect
      assert_equal "verified", report["reason"]
      assert_equal "mro_precedence_hierarchy", report["family"]
      assert_equal "verified", report.dig("runtime", "status")
      assert_equal "CRuby #{RUBY_VERSION}", report.dig("runtime", "engine")
      assert_always_unknown(report)

      witness = report.fetch("witness")
      assert_equal({
        "singleton" => "singleton_impl",
        "prepend" => "prepend_impl",
        "class" => "class_impl",
        "include" => "include_impl",
        "superclass" => "super_impl"
      }, witness["levels"])
      assert_equal "prepend_impl", witness["after_remove_singleton"]
      assert_equal true, witness["ancestor_order_strict"]
      positions = witness.fetch("ancestors_index")
      assert_equal [0, 1, 2, 3, 4], %w[
        singleton_class prepended_module class included_module superclass
      ].map { |key| positions[key] }

      cert_text = assert_valid_certificate(report, out)
      assert_includes cert_text, "theorem certificate_mro_precedence"
    end
  end

  def test_scenario_alias_and_reopen_monkeypatch_live_and_lean_certificate
    Dir.mktmpdir do |root|
      out = File.join(root, "alias")
      report = MODULE.evaluate({"scenario" => "alias_and_reopen_monkeypatch"}, out)
      assert_equal "checked", report["status"], report.inspect
      assert_equal "verified", report["reason"]
      assert_equal "alias_and_reopen_monkeypatch", report["family"]
      assert_equal "verified", report.dig("runtime", "status")
      assert_always_unknown(report)

      witness = report.fetch("witness")
      assert_equal "old_impl", witness["orig_result"]
      assert_equal "new_impl", witness["target_result"]
      assert_equal true, witness["preserved"]

      cert_text = assert_valid_certificate(report, out)
      assert_includes cert_text, "theorem certificate_alias_reopen"
    end
  end

  def test_scenario_inline_cache_invalidation_on_patch_live_and_lean_certificate
    Dir.mktmpdir do |root|
      out = File.join(root, "inline_cache")
      report = MODULE.evaluate({"scenario" => "inline_cache_invalidation_on_patch"}, out)
      assert_equal "checked", report["status"], report.inspect
      assert_equal "verified", report["reason"]
      assert_equal "inline_cache_invalidation_on_patch", report["family"]
      assert_equal "verified", report.dig("runtime", "status")
      assert_always_unknown(report)

      witness = report.fetch("witness")
      assert_equal "old_impl", witness["before"]
      assert_equal "new_impl", witness["after"]
      assert_equal true, witness["patch_reflected"]
      assert_equal %w[cached_op cached_op], witness["method_added_events"]
      assert_equal 1, witness["method_added_delta"]
      assert_equal 2, witness["trace_event_count"]
      assert witness.fetch("rubyvm_stat_before").fetch("stat_keys").include?("constant_cache_invalidations")
      assert witness.fetch("rubyvm_stat_after").fetch("stat_keys").include?("constant_cache_invalidations")
      assert_includes witness.fetch("rubyvm_stat_before").keys, "global_constant_state_requested_supported"
      assert_includes witness.fetch("rubyvm_stat_before").keys, "global_constant_state"

      cert_text = assert_valid_certificate(report, out)
      assert_includes cert_text, "theorem certificate_inline_cache_invalidation"
    end
  end

  def test_scenario_bop_integer_plus_redefinition_witness_isolated_child
    assert_equal 5, 2 + 3
    owner_before = Integer.instance_method(:+).owner
    source_before = Integer.instance_method(:+).source_location

    Dir.mktmpdir do |root|
      out = File.join(root, "bop")
      report = MODULE.evaluate({"scenario" => "bop_integer_plus_redefinition_witness"}, out)
      assert_equal "checked", report["status"], report.inspect
      assert_equal "verified", report["reason"]
      assert_equal "bop_integer_plus_redefinition_witness", report["family"]
      assert_equal "verified", report.dig("runtime", "status")
      assert_always_unknown(report)

      witness = report.fetch("witness")
      assert_equal 5, witness["fast_path_before"]
      assert_equal 105, witness["slow_path_patched"]
      assert_equal true, witness["diverges"]
      assert_equal 5, witness["direct_alias_result"]
      assert_equal 130, witness["secondary_patched"]
      assert_equal "Integer", witness["plus_owner"]
      assert_equal "Integer", witness["alias_owner"]
      assert_equal "3.4.13", witness["ruby"]
      refute_equal Process.pid, witness["child_pid"]
      assert_equal Process.pid, witness["parent_pid"]
      assert_equal 0, witness["child_exit_status"]
      assert_equal true, witness["parent_integer_plus_intact"]
      assert_equal "Integer", witness["parent_plus_owner"]

      cert_text = assert_valid_certificate(report, out)
      assert_includes cert_text, "theorem certificate_bop_redefinition_witness"
      assert_includes cert_text, ".offset 100"
    end

    assert_equal 5, 2 + 3, "parent process Integer#+ must not be polluted by child"
    assert_equal owner_before, Integer.instance_method(:+).owner
    if source_before.nil?
      assert_nil Integer.instance_method(:+).source_location
    else
      assert_equal source_before, Integer.instance_method(:+).source_location
    end
  end

  def test_scenario_external_eval_patch_fail_closed
    Dir.mktmpdir do |root|
      inputs = [
        {
          "scenario" => "external_eval_patch_fail_closed",
          "source" => "class_eval { eval('def x; 1; end') }",
          "has_external_eval_patch" => true
        },
        {
          "scenario" => "external_eval_patch_fail_closed",
          "source" => "class Foo; def x; eval('1 + 1'); end; end"
        }
      ]
      inputs.each_with_index do |input, idx|
        out = File.join(root, "external_#{idx}")
        report = MODULE.evaluate(input, out)
        assert_equal "unknown", report["status"], report.inspect
        assert_equal "external_eval_patch_fail_closed", report["family"]
        assert_equal true, report["fail_closed"]
        assert_nil report["certificate"]
        assert_equal "unknown", report.dig("observations", "closed_world_static_result")
        refute_empty report["boundaries"]
        assert_includes report["reason"], "external_eval"
        assert_always_unknown(report)
        assert_no_checked_or_proved(report)
      end
    end
  end

  def test_tampered_lean_certificate_is_rejected
    valid = MODULE.mro_certificate_text
    assert_includes valid, "lookupMethod certMroAll \"probe\" = some \"singleton_impl\""
    tampered = valid.sub(
      "lookupMethod certMroAll \"probe\" = some \"singleton_impl\"",
      "lookupMethod certMroAll \"probe\" = some \"tampered_impl\""
    )
    refute_equal valid, tampered
    Dir.mktmpdir do |dir|
      result = MODULE.verify_certificate(dir, "tampered_mro.lean", tampered)
      refute_equal "proved", result["status"], result.inspect
      assert_includes %w[unknown blocked refuted], result["status"]
      assert File.file?(File.join(dir, "tampered_mro.lean"))

      forbidden = valid + "\ntheorem tampered_sorry : False := by sorry\n"
      result2 = MODULE.verify_certificate(dir, "tampered_sorry.lean", forbidden)
      refute_equal "proved", result2["status"], result2.inspect
      assert_equal "unknown", result2["status"]
      assert_equal "forbidden_lean_token", result2["reason"]
    end
  end

  def test_cli_exit_codes_and_report_output
    tool = File.expand_path("../tools/deep_monkey_patch.rb", __dir__)
    Dir.mktmpdir do |root|
      checked_json = File.join(root, "checked.json")
      File.write(checked_json, JSON.generate({"scenario" => "mro_precedence_hierarchy"}))
      checked_out = File.join(root, "checked_out")
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, tool, checked_json, checked_out)
      assert_equal 0, status.exitstatus, "stdout=#{stdout}\nstderr=#{stderr}"
      summary = JSON.parse(stdout)
      assert_equal "mro_precedence_hierarchy", summary["scenario"]
      assert_equal "checked", summary["status"]
      assert_equal "proved", summary["certificate"]

      report_path = File.join(checked_out, "report.json")
      assert File.file?(report_path)
      file_report = JSON.parse(File.read(report_path, encoding: "UTF-8"))
      assert_equal "checked", file_report["status"]
      assert_equal "proved", file_report.dig("certificate", "status")
      assert File.file?(File.join(checked_out, file_report.dig("certificate", "file")))

      unknown_json = File.join(root, "unknown.json")
      File.write(unknown_json, JSON.generate({
        "scenario" => "external_eval_patch_fail_closed",
        "source" => "eval('patch')",
        "has_external_eval_patch" => true
      }))
      unknown_out = File.join(root, "unknown_out")
      stdout2, stderr2, status2 = Open3.capture3(RbConfig.ruby, tool, unknown_json, unknown_out)
      assert_equal 1, status2.exitstatus, "stdout=#{stdout2}\nstderr=#{stderr2}"
      unknown_summary = JSON.parse(stdout2)
      assert_equal "unknown", unknown_summary["status"]
      assert_nil unknown_summary["certificate"]
      unknown_report = JSON.parse(File.read(File.join(unknown_out, "report.json"), encoding: "UTF-8"))
      assert_equal "unknown", unknown_report["status"]
      assert_nil unknown_report["certificate"]
      assert_no_checked_or_proved(unknown_report)

      _out, _err, no_args = Open3.capture3(RbConfig.ruby, tool)
      assert_equal 2, no_args.exitstatus
      _out, _err, missing = Open3.capture3(RbConfig.ruby, tool, File.join(root, "missing.json"), checked_out)
      assert_equal 2, missing.exitstatus
      bad_json = File.join(root, "bad.json")
      File.write(bad_json, "{not json")
      _out, _err, bad = Open3.capture3(RbConfig.ruby, tool, bad_json, checked_out)
      assert_equal 2, bad.exitstatus
    end
  end
end
