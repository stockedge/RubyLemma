# frozen_string_literal: true

require "digest"
require "json"
require "fileutils"
require_relative "../../lib/rails_formal/ml50_ci"

module ML50CIFixture
  C = RailsFormal::ML50CI
  COMMIT = "a" * 40
  SOURCE_DIGEST = "b" * 64
  CONTRACT_DIGEST = "c" * 64

  module_function

  def plan
    {
      "schema_version" => 1,
      "kind" => "rails_formal_ml50_ci_plan",
      "generator_version" => "ml50-ci-fixture-v1",
      "toolchains" => [
        { "id" => "lean4", "version" => "4.36.0", "pin_sha256" => "d" * 64 },
        { "id" => "ruby", "version" => "3.4.5", "pin_sha256" => "e" * 64 }
      ],
      "languages" => {
        "ruby" => {
          "runtime" => "ruby", "toolchain_ids" => %w[lean4 ruby],
          "supported_directions" => %w[source_to_model model_to_source]
        }
      },
      "matrix" => [
        {
          "id" => "ruby-s2m", "language" => "ruby", "direction" => "source_to_model",
          "platform" => "ubuntu-24.04", "profile" => "ml50-p0",
          "toolchain_ids" => %w[lean4 ruby], "required" => true
        },
        {
          "id" => "ruby-m2s", "language" => "ruby", "direction" => "model_to_source",
          "platform" => "ubuntu-24.04", "profile" => "ml50-p0",
          "toolchain_ids" => %w[lean4 ruby], "required" => true
        }
      ],
      "cache" => {
        "namespace" => "ml50-evidence-v1",
        "generator_version" => "ml50-cache-v1",
        "key_inputs" => %w[
          namespace generator_version language direction platform toolchains profile
          source_digest contract_digest
        ],
        "invalidation_inputs" => %w[toolchains profile source_digest contract_digest],
        "restore_keys" => ["ml50-evidence-v1-${os}-"]
      },
      "jobs" => [
        {
          "id" => "evidence-ruby", "required" => true, "matrix" => %w[ruby-s2m ruby-m2s],
          "produces" => ["ml50/evidence/ruby.json"],
          "command" => ["ruby", "scripts/check_ml50_evidence.rb"], "timeout_minutes" => 60
        },
        {
          "id" => "license-scan", "required" => true, "scan" => "license",
          "produces" => ["ml50/evidence/license.json"],
          "command" => ["ruby", "scripts/scan_ml50_licenses.rb"], "timeout_minutes" => 15
        },
        {
          "id" => "sbom-generation", "required" => true, "scan" => "sbom",
          "produces" => ["ml50/evidence/sbom.json"],
          "command" => ["ruby", "scripts/generate_ml50_sbom.rb"], "timeout_minutes" => 15
        },
        {
          "id" => "secret-scan", "required" => true, "scan" => "secret",
          "produces" => ["ml50/evidence/secret.json"],
          "command" => ["ruby", "scripts/check_ml50_ci_plan.rb"], "timeout_minutes" => 15
        },
        {
          "id" => "reproducibility", "required" => true,
          "produces" => ["ml50/evidence/reproducibility.json"],
          "command" => ["ruby", "scripts/compare_ml50_reproducibility.rb"], "timeout_minutes" => 20
        },
        {
          "id" => "assurance-release", "required" => true,
          "produces" => ["ml50/evidence/release.json"],
          "command" => ["ruby", "scripts/check_ml50_ci_plan.rb"], "timeout_minutes" => 20
        }
      ],
      "release_gate" => {
        "required_jobs" => %w[evidence-ruby license-scan sbom-generation secret-scan reproducibility assurance-release],
        "required_artifacts" => %w[
          ml50/evidence/ruby.json ml50/evidence/license.json ml50/evidence/sbom.json
          ml50/evidence/secret.json ml50/evidence/reproducibility.json ml50/evidence/release.json
        ].map { |path| { "path" => path } },
        "scans" => [
          { "id" => "license", "job" => "license-scan" },
          { "id" => "sbom", "job" => "sbom-generation" },
          { "id" => "secret", "job" => "secret-scan" }
        ]
      },
      "license_policy" => {
        "allow" => %w[MIT Apache-2.0 BSD-3-Clause ISC],
        "deny" => %w[GPL-3.0-only AGPL-3.0-only]
      },
      "sbom_policy" => {
        "format" => "spdx-json", "require_license" => true, "require_versions" => true
      }
    }
  end

  def run(root, plan, mode: "miss", skip_job: nil, source_digest: SOURCE_DIGEST,
          contract_digest: CONTRACT_DIGEST, cache_key: nil, cache_output: "ml50/evidence/ruby.json")
    write_artifacts(root, plan)
    row = plan.fetch("matrix").first
    key = cache_key || C.cache_key(
      plan: plan, row: row, source_digest: source_digest, contract_digest: contract_digest
    )
    jobs = plan.fetch("jobs").map do |job|
      conclusion = job["id"] == skip_job ? "skipped" : "success"
      artifacts = job.fetch("produces").map do |path|
        { "path" => path, "sha256" => C.digest_file(File.join(root, path)) }
      end
      {
        "id" => job.fetch("id"),
        "conclusion" => conclusion,
        "steps" => [{ "name" => "run", "conclusion" => conclusion == "success" ? "success" : "skipped" }],
        "artifacts" => artifacts
      }
    end
    {
      "schema_version" => 1,
      "kind" => "rails_formal_ml50_ci_run",
      "run_id" => "run-#{mode}",
      "commit" => COMMIT,
      "matrix" => row,
      "toolchain" => { "lean4" => "4.36.0", "ruby" => "3.4.5" },
      "profile" => "ml50-p0",
      "source_digest" => source_digest,
      "contract_digest" => contract_digest,
      "cache" => {
        "mode" => mode,
        "key" => key,
        "outputs" => [{ "path" => cache_output,
                        "sha256" => C.digest_file(File.join(root, cache_output)) }]
      },
      "jobs" => jobs,
      "artifacts" => []
    }
  end

  def write_artifacts(root, plan)
    plan.fetch("jobs").each do |job|
      job.fetch("produces").each do |path|
        absolute = File.join(root, path)
        FileUtils.mkdir_p(File.dirname(absolute))
        next if File.file?(absolute)

        document = job["scan"] == "sbom" ? sbom : { "producer" => job.fetch("id"), "path" => path }
        File.write(absolute, JSON.generate(document) + "\n",
                   encoding: "utf-8")
      end
    end
  end

  def sbom(license: "MIT", version: "1.0.0")
    {
      "schema_version" => 1,
      "kind" => "rails_formal_ml50_sbom",
      "format" => "spdx-json",
      "components" => [
        { "name" => "ml50-fixture", "version" => version, "license" => [license] }
      ]
    }
  end
end
