#!/usr/bin/env ruby
# frozen_string_literal: true

require "base64"
require "digest"
require "fileutils"
require "json"
require "open3"
require "optparse"
require "pathname"
require_relative "../lib/rails_formal/assurance"

# Create and use the detached attestations that bind an assurance run record to
# a trusted runner key. The private key is never part of the repository; only
# the public key in `trusted_runners.json` is checked in. A hand-written run
# JSON with a matching SHA-256 therefore cannot satisfy the assurance gate.
module AssuranceAttestCLI
  A = RailsFormal::Assurance
  module_function

  def digest_file(path)
    RailsFormal::ProofCarrying.digest_file(path)
  end

  def relative(root, path)
    Pathname.new(File.expand_path(path, root)).relative_path_from(Pathname.new(File.expand_path(root))).to_s.tr("\\", "/")
  end

  def signature_payload(attestation)
    JSON.generate(A.deep_sort(attestation.fetch("payload")))
  end

  def attestation_for(root, artifact, runner_id, signing_key)
    path = relative(root, artifact)
    absolute = File.expand_path(path, root)
    raise "artifact is missing: #{artifact}" unless File.file?(absolute)

    record = JSON.parse(File.read(absolute, encoding: "utf-8"))
    payload = {
      "artifact_path" => path,
      "artifact_sha256" => digest_file(absolute),
      "artifact_kind" => record["kind"],
      "issued_at" => Time.now.utc.iso8601
    }
    case record["kind"]
    when "rails_formal_run_evidence"
      payload.merge!(
        "command" => record["command"],
        "commit" => record["commit"],
        "exit_code" => record["exit_code"],
        "input" => record["input"],
        "input_sha256" => record["input_sha256"],
        "binding_sha256" => record["binding_sha256"],
        "equivalence_claim_sha256" => record["equivalence_claim_sha256"],
        "expected_proposition_sha256" => record["expected_proposition_sha256"],
        "dependencies" => record["dependencies"],
        "environment_artifacts" => record["environment_artifacts"],
        "dirty_worktree" => record["dirty_worktree"],
        "structured_result" => A.structured_result(record)
      )
    when "rails_formal_hosted_run"
      payload.merge!(
        "provider" => record["provider"],
        "run_id" => record["run_id"],
        "commit" => record["head_sha"],
        "conclusion" => record["conclusion"],
        "verification_manifest_sha256" => record.dig("verification_manifest", "sha256")
      )
    when "rails_formal_theorem_evidence"
      payload.merge!(
        "toolchain" => record["toolchain"],
        "theorem_count" => Array(record["theorems"]).length,
        "theorems_sha256" => Digest::SHA256.hexdigest(
          JSON.generate(A.deep_sort(Array(record["theorems"])))
        )
      )
    else
      raise "unsupported artifact kind: #{record['kind'].inspect}"
    end

    key = OpenSSL::PKey.read(File.read(signing_key, encoding: "utf-8"))
    signature = key.sign(nil, JSON.generate(A.deep_sort(payload)))
    {
      "schema_version" => A::ATTESTATION_SCHEMA_VERSION,
      "kind" => "rails_formal_run_attestation",
      "runner_id" => runner_id,
      "artifact_path" => path,
      "artifact_sha256" => payload["artifact_sha256"],
      "payload" => payload,
      "signature" => Base64.strict_encode64(signature)
    }
  end

  def write_attestation(root, attestation, output: nil)
    # Preserve the run namespace (local/clean) in the filename. Using only the
    # basename made local and clean records with the same name overwrite each
    # other, silently dropping one attestation.
    name = attestation.fetch("artifact_path")
                          .sub(%r{\Arails_formal/assurance/runs/}, "")
                          .gsub("/", "_")
    path = output || File.join(root, "rails_formal/assurance/attestations", name)
    FileUtils.mkdir_p(File.dirname(path)) unless Dir.exist?(File.dirname(path))
    File.write(path, JSON.pretty_generate(attestation) + "\n")
    path
  end

  def keygen(private_path:, public_path:, runner_id:)
    require "fileutils"
    key = OpenSSL::PKey.generate_key("ED25519")
    FileUtils.mkdir_p(File.dirname(private_path))
    File.write(private_path, key.private_to_pem)
    FileUtils.mkdir_p(File.dirname(public_path))
    File.write(public_path, key.public_to_pem)
    puts "runner_id=#{runner_id}"
    puts "private_key=#{private_path}"
    puts "public_key=#{public_path}"
  end

  def sign(root, artifact, runner_id, signing_key, output)
    attestation = attestation_for(root, artifact, runner_id, signing_key)
    path = write_attestation(root, attestation, output: output)
    puts "attested #{attestation.fetch('artifact_path')} -> #{path}"
  end

  def sign_all(root, runner_id, signing_key)
    require "fileutils"
    catalog = A.catalog(File.join(root, "rails_formal/assurance/issues.json"))
    resolution = A.resolution(File.join(root, "rails_formal/assurance/resolution.json"))
    artifacts = []
    extraction_paths = []
    resolution.fetch("issues").each_value do |entry|
      entry.fetch("evidence").each do |item|
        if item["execution"]
          artifacts << item.dig("execution", "path")
        elsif item["run"].is_a?(Hash)
          artifacts << item["path"]
        elsif item["kind"] == "proof" && item.dig("theorem", "extraction")
          extraction_paths << item.dig("theorem", "extraction", "path")
        end
      end
    end
    artifacts = (artifacts + extraction_paths).compact.uniq
    artifacts.each do |artifact|
      absolute = File.expand_path(artifact, root)
      next unless File.file?(absolute)

      attestation = attestation_for(root, absolute, runner_id, signing_key)
      write_attestation(root, attestation)
    end
    puts "signed #{artifacts.length} artifacts"
  end

  def run(argv)
    command = argv.shift
    case command
    when "keygen"
      options = { private: nil, public: nil, runner_id: "local-assurance-runner" }
      OptionParser.new do |parser|
        parser.on("--private PATH") { |value| options[:private] = File.expand_path(value) }
        parser.on("--public PATH") { |value| options[:public] = File.expand_path(value) }
        parser.on("--runner-id ID") { |value| options[:runner_id] = value }
      end.parse!(argv)
      raise "Usage: assurance_attest.rb keygen --private PATH --public PATH" unless options[:private] && options[:public]

      keygen(private_path: options[:private], public_path: options[:public], runner_id: options[:runner_id])
    when "sign"
      options = { root: File.expand_path("..", __dir__), runner_id: nil, signing_key: nil, output: nil }
      OptionParser.new do |parser|
        parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
        parser.on("--artifact PATH") { |value| options[:artifact] = value }
        parser.on("--runner-id ID") { |value| options[:runner_id] = value }
        parser.on("--signing-key PATH") { |value| options[:signing_key] = value }
        parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
      end.parse!(argv)
      raise "Usage: assurance_attest.rb sign --artifact PATH --runner-id ID --signing-key PATH" unless
        options[:artifact] && options[:runner_id] && options[:signing_key]

      sign(options[:root], options[:artifact], options[:runner_id], options[:signing_key], options[:output])
    when "sign-all"
      options = { root: File.expand_path("..", __dir__), runner_id: nil, signing_key: nil }
      OptionParser.new do |parser|
        parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
        parser.on("--runner-id ID") { |value| options[:runner_id] = value }
        parser.on("--signing-key PATH") { |value| options[:signing_key] = value }
      end.parse!(argv)
      raise "Usage: assurance_attest.rb sign-all --runner-id ID --signing-key PATH" unless
        options[:runner_id] && options[:signing_key]

      sign_all(options[:root], options[:runner_id], options[:signing_key])
    else
      warn "Usage: assurance_attest.rb {keygen|sign|sign-all} [options]"
      exit 2
    end
    0
  end
end

exit(AssuranceAttestCLI.run(ARGV) || 0) if $PROGRAM_NAME == __FILE__
