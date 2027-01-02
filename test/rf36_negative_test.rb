# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/verification_portfolio"

class Rf36NegativeTest < Minitest::Test
  P = RailsFormal::VerificationPortfolio
  ROOT = File.expand_path("..", __dir__)

  def with_root
    Dir.mktmpdir("rf36-negative-") do |root|
      yield root
    end
  end

  def write_file(root, relative, content)
    path = File.join(root, relative)
    FileUtils.mkdir_p(File.dirname(path))
    File.binwrite(path, content)
    path
  end

  def execution_for(root, target_path:, artifact_path:, commit: "expected-commit")
    artifact = File.join(root, artifact_path)
    target = File.join(root, target_path)
    {
      "adapter" => "json",
      "command" => ["ruby", "oracle.rb"],
      "exit_status" => 0,
      "duration_seconds" => 0.01,
      "environment" => { "runner" => "caller-asserted-runner" },
      "output_sha256" => Digest::SHA256.file(artifact).hexdigest,
      "artifact" => {
        "path" => artifact_path,
        "sha256" => Digest::SHA256.file(artifact).hexdigest
      },
      "target_sha256" => Digest::SHA256.file(target).hexdigest,
      "commit" => commit
    }
  end

  def property_with_recorded_evidence(root, commit: "expected-commit", same_artifact: true)
    write_file(root, "targets/a.rb", "puts 1\n")
    write_file(root, "targets/b.rb", "puts 1\n")
    write_file(root, "logs/a.json", "{\"value\":1}\n")
    write_file(root, "logs/b.json", "{ \"value\": 1 }\n") unless same_artifact
    {
      "id" => "rf36-recorded-evidence",
      "expectation" => 1,
      "expectation_source" => "independent_spec",
      "_expected_commit" => commit,
      "oracles" => {
        "ruby_a" => {
          "kind" => "implementation", "target" => "targets/a.rb",
          "observation" => { "status" => "ok", "value" => 1 },
          "execution" => execution_for(root, target_path: "targets/a.rb", artifact_path: "logs/a.json", commit: commit)
        },
        "ruby_b" => {
          "kind" => "model", "target" => "targets/b.rb",
          "observation" => { "status" => "ok", "value" => 1 },
          "execution" => execution_for(root, target_path: "targets/b.rb",
                                       artifact_path: same_artifact ? "logs/a.json" : "logs/b.json", commit: commit)
        }
      }
    }
  end

  def test_hand_written_values_without_execution_are_not_agreement
    report = P.oracle_report({"properties" => [{
      "id" => "rf36-no-execution",
      "expectation" => 1,
      "expectation_source" => "independent_spec",
      "oracles" => {
        "ruby" => { "kind" => "implementation", "status" => "ok", "value" => 1 },
        "model" => { "kind" => "model", "status" => "ok", "value" => 1 }
      }
    }]}, require_execution: true)

    assert_equal "incomplete", report.fetch("status")
    assert_includes report.dig("properties", 0, "evidence_problems").join(" "), "no adapter execution evidence"
  end

  def test_oracle_cli_requires_private_live_execution_even_when_json_opts_out
    with_root do |root|
      input = File.join(root, "oracles.json")
      output = File.join(root, "report.json")
      document = {
        "require_execution" => false,
        "properties" => [{
          "id" => "rf36-self-reported",
          "expectation" => true,
          "oracles" => {
            "ruby" => { "kind" => "implementation", "status" => "ok", "value" => true },
            "lean" => { "kind" => "proof", "status" => "ok", "value" => true }
          }
        }]
      }
      File.write(input, JSON.generate(document))
      _stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, File.join(ROOT, "tools/verification_portfolio.rb"),
        "oracles", "--input", input, "--output", output, chdir: ROOT
      )
      assert_equal 3, status.exitstatus
      assert_equal "", stderr
      report = JSON.parse(File.read(output))
      assert_equal true, report.fetch("execution_required")
      assert_equal "incomplete", report.fetch("status")
      assert_includes report.dig("properties", 0, "evidence_problems").join(" "),
                      "no adapter execution evidence"
    end
  end

  def test_serialized_claims_cannot_supply_live_results_or_disable_execution_checks
    with_root do |root|
      property = property_with_recorded_evidence(root, same_artifact: false)
      document = JSON.parse(JSON.generate("properties" => [property], "require_execution" => false,
                                          "live_results" => property.fetch("oracles")))
      report = P.oracle_report(document, root: root)
      assert_equal true, report.fetch("execution_required")
      assert_equal "error", report.fetch("status")
      assert_includes report.dig("properties", 0, "evidence_problems").join(" "), "live adapter"
    end
  end

  def test_single_hash_call_keeps_the_execution_requirement
    report = P.oracle_report("properties" => [{
      "id" => "no-run", "expectation" => 1,
      "oracles" => { "ruby" => { "status" => "ok", "value" => 1 },
                     "model" => { "status" => "ok", "value" => 1 } }
    }], require_execution: true)
    assert_equal "incomplete", report.fetch("status")
  end

  def test_forged_json_execution_claims_do_not_create_agreement
    with_root do |root|
      property = property_with_recorded_evidence(root, same_artifact: false)
      report = P.oracle_report({"properties" => [property]}, root: root, require_execution: true)

      assert_includes report.dig("properties", 0, "evidence_problems").join(" "), "live adapter"
      refute_equal "agree", report.fetch("status"),
                   "input JSON must not be able to self-assert an execution runner and matching digests"
    end
  end

  def test_direct_evaluator_rejects_caller_supplied_live_results_even_with_local_runner_metadata
    with_root do |root|
      property = property_with_recorded_evidence(root, same_artifact: false)
      %w[caller-asserted-runner local_process].each do |runner|
        property.fetch("oracles").each_value do |oracle|
          oracle["execution"]["environment"] = { "runner" => runner, "platform" => RUBY_PLATFORM, "ruby" => RUBY_VERSION }
        end
        [true, false].each do |required|
          report = P.evaluate_oracle_property(property, root: root, require_execution: required,
                                              live_results: property.fetch("oracles"))
          assert_equal "error", report.fetch("status"), runner
          assert_equal 2, report.fetch("evidence_problems").grep(/no live adapter result/).size
        end
      end
      assert_equal "error", P.evaluate_oracle_property(property, root: root).fetch("status")
    end
  end

  def test_execution_evidence_from_another_commit_is_rejected
    with_root do |root|
      property = property_with_recorded_evidence(root, commit: "different-commit", same_artifact: false)
      property["_expected_commit"] = "expected-commit"
      report = P.oracle_report({"properties" => [property]}, root: root, require_execution: true)

      refute_equal "agree", report.fetch("status")
      assert_includes report.dig("properties", 0, "evidence_problems").join(" "), "expected commit"
    end
  end

  def test_identical_execution_result_under_distinct_oracle_names_is_rejected
    with_root do |root|
      property = property_with_recorded_evidence(root, same_artifact: true)
      report = P.oracle_report({"properties" => [property]}, root: root, require_execution: true)

      assert_includes report.dig("properties", 0, "evidence_problems").join(" "), "same execution result"
      refute_equal "agree", report.fetch("status"),
                   "different oracle names must not reuse the same execution result"
    end
  end
end
