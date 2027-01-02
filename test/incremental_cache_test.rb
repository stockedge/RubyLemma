# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/proof_carrying"

# Regression tests for issue #61: a cache entry is reusable only when its key
# is recomputed from the actual inputs/dependencies/contracts/toolchain and
# generator/checker versions, its current-schema manifest records an unskipped
# passing result from a trusted runner, and every output still has the recorded
# digest, schema, target, and embedded success status.
class IncrementalCacheTest < Minitest::Test
  P = RailsFormal::ProofCarrying
  I = P::Incremental
  COMMIT = "d" * 40
  TOOLCHAIN = { "lean" => "4.36.0", "ruby" => "3.4.0" }.freeze
  TARGET = { "commit" => COMMIT, "property" => "leave_create", "scope" => "focused" }.freeze
  CONTRACTS = { "leave_contract" => "1" * 64 }.freeze
  INPUTS = { "spec" => "2" * 64, "dependency" => "3" * 64 }.freeze

  def write_output(path, status: "passed", target: TARGET, schema_version: 1)
    File.write(path, JSON.pretty_generate({
      "schema_version" => schema_version,
      "kind" => P::CACHE_OUTPUT_KIND,
      "status" => status,
      "target" => target
    }) + "\n")
    P.digest_file(path)
  end

  def key(inputs: INPUTS, contracts: CONTRACTS, toolchain: TOOLCHAIN,
          generator: "generator-v1", checker: "checker-v1", scope: "focused")
    I.cache_key(
      semantic_version: "ruby-import-v1", toolchain: toolchain, inputs: inputs,
      contracts: contracts, generator_version: generator, checker_version: checker, scope: scope
    )
  end

  def entry_for(path, inputs: INPUTS, contracts: CONTRACTS, toolchain: TOOLCHAIN,
                generator: "generator-v1", checker: "checker-v1", target: TARGET,
                checks: nil, status: "passed", schema_version: P::CACHE_SCHEMA_VERSION)
    digest = write_output(path, status: status, target: target)
    I.cache_manifest(
      key: key(inputs: inputs, contracts: contracts, toolchain: toolchain,
               generator: generator, checker: checker, scope: target["scope"]),
      inputs: inputs, contracts: contracts, outputs: { path => digest },
      generator_version: generator, checker_version: checker, target: target,
      runner: { "id" => "ci-verifier", "provenance" => "trusted_runner" },
      checks: checks || [{ "name" => "focused_suite", "status" => "passed", "exit_code" => 0, "skipped" => false }],
      toolchain: toolchain, semantic_version: "ruby-import-v1", scope: target["scope"],
      schema_version: schema_version
    )
  end

  def reusable(entry, path, **overrides)
    I.reusable?(
      entry, key,
      required_outputs: [path], expected_inputs: INPUTS, expected_contracts: CONTRACTS,
      expected_toolchain: TOOLCHAIN, expected_generator_version: "generator-v1",
      expected_checker_version: "checker-v1", expected_target: TARGET,
      expected_scope: "focused", trusted_runners: ["ci-verifier"],
      **overrides
    )
  end

  def test_conflicting_output_evidence_cannot_be_reused_even_after_rehashing
    Dir.mktmpdir do |dir|
      path = File.join(dir, "result.json")
      entry = entry_for(path)
      original = JSON.parse(File.read(path))
      variants = [
        { "skipped" => true }, { "exit_code" => 1 }, { "result" => "failed" },
        { "status" => { "result" => "passed", "skipped" => true } },
        { "errors" => 1 }, { "runs" => 0 }, { "exit_code" => "0" },
        { "target" => TARGET.except("scope") }, { "target" => TARGET.merge("scope" => "other") }
      ]
      (variants.map { |fields| original.merge(fields) } + [[], nil, 1]).each do |record|
        File.write(path, JSON.generate(record))
        entry["outputs"][path]["sha256"] = P.digest_file(path)
        refute reusable(entry, path).fetch("reusable"), record.inspect
      end
    end
  end

  def test_duplicate_output_status_keys_are_rejected_after_rehashing
    Dir.mktmpdir("incremental-cache") do |directory|
      output = File.join(directory, "create.json")
      entry = entry_for(output)
      target = JSON.generate(TARGET)
      File.write(output,
                 "{\"schema_version\":1,\"kind\":\"#{P::CACHE_OUTPUT_KIND}\"," \
                 "\"status\":\"failed\",\"status\":\"passed\",\"target\":#{target}}\n")
      entry["outputs"][output]["sha256"] = P.digest_file(output)

      result = reusable(entry, output)
      assert_equal false, result.fetch("reusable")
      assert_match(/duplicate object key|not a JSON verification result/, result.fetch("reason"))
    end
  end

  def test_escaped_duplicate_output_keys_are_rejected_after_rehashing
    Dir.mktmpdir("incremental-cache") do |directory|
      output = File.join(directory, "create.json")
      entry = entry_for(output)
      target = JSON.generate(TARGET)
      File.write(output,
                 "{\"schema_version\":1,\"kind\":\"#{P::CACHE_OUTPUT_KIND}\"," \
                 "\"status\":\"failed\",\"sta\\u0074us\":\"passed\",\"target\":#{target}}\n")
      entry["outputs"][output]["sha256"] = P.digest_file(output)

      result = reusable(entry, output)
      assert_equal false, result.fetch("reusable")
      assert_match(/duplicate object key|not a JSON verification result/, result.fetch("reason"))
    end
  end

  def test_plan_cli_rejects_duplicate_keys_in_loaded_cache_manifest
    Dir.mktmpdir("incremental-cache") do |directory|
      input = File.join(directory, "plan.json")
      File.write(input,
                 "{\"changed_paths\":[],\"mapping\":{},\"semantics\":\"ruby-import-v1\"," \
                 "\"toolchain\":{\"ruby\":\"3.4.0\"},\"contracts\":{\"leave\":\"#{'1' * 64}\"}," \
                 "\"cache\":{\"leave_create\":{\"key\":\"old\",\"key\":\"passed\"}}}")

      _stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, File.expand_path("../tools/proof_carrying.rb", __dir__),
        "plan", "--input", input
      )
      assert_equal 2, status.exitstatus
      assert_match(/duplicate|already defined/i, stderr)
    end
  end

  def test_manifest_and_check_flags_are_required_and_strictly_typed
    Dir.mktmpdir do |dir|
      path = File.join(dir, "result.json")
      %w[exit_code skipped].each do |field|
        [:missing, nil, "0", 0.0].each do |value|
          [true, false].each do |nested|
            entry = entry_for(path)
            flags = entry.fetch("status")
            flags = flags.fetch("checks").first if nested
            value == :missing ? flags.delete(field) : flags[field] = value
            refute reusable(entry, path).fetch("reusable"), flags.inspect
          end
        end
      end
    end
  end

  def test_clean_run_and_cache_hit_preserve_the_same_evidence_and_scope
    Dir.mktmpdir("incremental-cache") do |directory|
      output = File.join(directory, "create.json")
      entry = entry_for(output)
      clean_digest = P.digest_file(output)
      hit = reusable(entry, output)
      assert_equal true, hit.fetch("reusable"), hit.fetch("reason")
      assert_equal clean_digest, P.digest_file(output)
      assert_equal TARGET, hit.fetch("target")
      assert_equal "ci-verifier", hit.dig("runner", "id")
      assert_equal true, hit.fetch("output_schemas_verified")

      File.write(File.join(directory, "cache-decision.json"), JSON.pretty_generate({
        "clean_output_sha256" => clean_digest, "cache_hit" => hit,
        "reason" => hit.fetch("reason")
      }))
      audit = JSON.parse(File.read(File.join(directory, "cache-decision.json"), encoding: "utf-8"))
      assert_equal clean_digest, audit.fetch("clean_output_sha256")
      assert_equal true, audit.dig("cache_hit", "reusable")
    end
  end

  def test_failed_output_with_a_recomputed_hash_and_passed_manifest_is_rejected
    Dir.mktmpdir("incremental-cache") do |directory|
      output = File.join(directory, "create.json")
      entry = entry_for(output)

      write_output(output, status: "failed")
      tampered = JSON.parse(JSON.generate(entry))
      tampered["outputs"][output]["sha256"] = P.digest_file(output)
      result = reusable(tampered, output)
      assert_equal false, result.fetch("reusable")
      assert_match(/does not record a passed result|not record an unskipped passing/, result.fetch("reason"))
    end
  end

  def test_arbitrary_or_modified_outputs_are_rejected
    Dir.mktmpdir("incremental-cache") do |directory|
      output = File.join(directory, "create.json")
      entry = entry_for(output)

      File.write(output, "{}")
      result = reusable(entry, output)
      assert_equal false, result.fetch("reusable")
      assert_match(/modified output/, result.fetch("reason"))

      File.delete(output)
      missing = reusable(entry, output)
      assert_equal false, missing.fetch("reusable")
      assert_match(/missing output/, missing.fetch("reason"))
    end
  end

  def test_legacy_schema_and_non_success_statuses_are_rejected
    Dir.mktmpdir("incremental-cache") do |directory|
      output = File.join(directory, "create.json")
      entry = entry_for(output)

      legacy = entry.merge("schema_version" => 2)
      assert_equal false, reusable(legacy, output).fetch("reusable")
      assert_match(/legacy cache schema/, reusable(legacy, output).fetch("reason"))

      failed = entry.merge("status" => entry["status"].merge("result" => "failed"))
      assert_equal false, reusable(failed, output).fetch("reusable")

      skipped = entry.merge("status" => entry["status"].merge("skipped" => true))
      assert_equal false, reusable(skipped, output).fetch("reusable")

      skipped_check = entry.merge(
        "status" => entry["status"].merge(
          "checks" => [{ "name" => "focused", "status" => "passed", "exit_code" => 0, "skipped" => true }]
        )
      )
      assert_equal false, reusable(skipped_check, output).fetch("reusable")
    end
  end

  def test_input_contract_toolchain_version_scope_and_target_changes_invalidate
    Dir.mktmpdir("incremental-cache") do |directory|
      output = File.join(directory, "create.json")
      entry = entry_for(output)

      {
        expected_inputs: INPUTS.merge("spec" => "f" * 64),
        expected_contracts: { "leave_contract" => "f" * 64 },
        expected_toolchain: TOOLCHAIN.merge("lean" => "4.35.0"),
        expected_generator_version: "generator-v2",
        expected_checker_version: "checker-v2",
        expected_scope: "full",
        expected_target: TARGET.merge("commit" => "e" * 40)
      }.each do |field, value|
        result = reusable(entry, output, **{ field => value })
        assert_equal false, result.fetch("reusable"), "#{field} must be a cache miss: #{result.inspect}"
      end
    end
  end

  def test_fake_generator_version_and_recomputed_key_mismatch_are_rejected
    Dir.mktmpdir("incremental-cache") do |directory|
      output = File.join(directory, "create.json")
      entry = entry_for(output)

      fake = entry.merge("generator_version" => "generator-v9")
      assert_equal false, reusable(fake, output).fetch("reusable")
      assert_match(/generator version changed/, reusable(fake, output).fetch("reason"))

      # The manifest key was computed for different inputs, then the inputs
      # were changed without recomputing the key.
      changed_inputs = INPUTS.merge("spec" => "f" * 64)
      mismatched = entry.merge("inputs" => changed_inputs)
      result = reusable(mismatched, output, expected_inputs: changed_inputs)
      assert_equal false, result.fetch("reusable")
      assert_match(/key does not match the actual inputs/, result.fetch("reason"))
    end
  end

  def test_unmapped_or_missing_mapping_forces_full_verification
    Dir.mktmpdir("incremental-cache") do |directory|
      output = File.join(directory, "create.json")
      entry = entry_for(output)
      missing_mapping = I.plan(
        changed_paths: ["app/controllers/requests.rb"], mapping: {},
        semantics: "ruby-import-v1", toolchain: TOOLCHAIN, contracts: CONTRACTS,
        cache: { "leave_create" => entry },
        outputs: { "leave_create" => INPUTS },
        generator_version: "generator-v1", checker_version: "checker-v1", scope: "focused",
        targets: { "leave_create" => TARGET }, trusted_runners: ["ci-verifier"]
      )
      assert_equal "fallback_full", missing_mapping.fetch("status")
      assert_equal true, missing_mapping.dig("decisions", "leave_create", "required")
      assert_equal ["app/controllers/requests.rb"], missing_mapping.dig("affected", "unmapped")
    end
  end

  def test_untrusted_runner_and_other_target_artifacts_are_rejected
    Dir.mktmpdir("incremental-cache") do |directory|
      output = File.join(directory, "create.json")
      entry = entry_for(output)

      untrusted = entry.merge("runner" => { "id" => "random-agent", "provenance" => "trusted_runner" })
      assert_equal false, reusable(untrusted, output).fetch("reusable")
      assert_match(/not trusted/, reusable(untrusted, output).fetch("reason"))

      other_target = entry_for(output, target: TARGET.merge("property" => "another_property"))
      assert_equal false, reusable(other_target, output).fetch("reusable")
      assert_match(/target property changed/, reusable(other_target, output).fetch("reason"))
    end
  end
end
