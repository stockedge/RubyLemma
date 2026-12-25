#!/usr/bin/env ruby
# frozen_string_literal: true

require "tmpdir"
require "fileutils"
require "open3"
require "rbconfig"
require_relative "../lib/rails_formal/ml50_ci"

# Exercise a real, isolated cache for the three supply-chain checks. A hit
# must match both the cold bytes and a second independent generation.
module ReplayML50Scans
  extend self
  CI = RailsFormal::ML50CI
  ROOT = File.expand_path("..", __dir__)
  SOURCES = %w[
    lib/ml50/**/*.rb lib/rails_formal/ml50*.rb lib/rails_formal/stable_digest.rb
    scripts/*ml50*.rb tools/ml50*.rb tools/ml50*.lean ml50/**/*.json
    formal/ML50.lean formal/ML50/**/*.lean adapters/ml50/*/adapter.*
    .github/workflows/ml50-profiles.yml
    rails_example/Gemfile.lock vendor/ruby-lean/Gemfile.lock tools/quint/package-lock.json
  ].freeze
  OUTPUTS = %w[sbom.json licenses.json secrets.json locked.spdx.json].freeze

  def command(*args)
    out, err, status = Open3.capture3(*args, chdir: ROOT)
    raise "failed #{args.first}: #{err[0, 200]}" unless status.success?
    out.strip
  end

  def generate(dir, files)
    sbom, licenses, secrets, locked = OUTPUTS.map { |name| File.join(dir, name) }
    command(RbConfig.ruby, "scripts/generate_ml50_sbom.rb", "--locked", "--output", locked)
    raise "locked SPDX drift" unless CI.run_file(locked) == CI.run_file("ml50/locked.spdx.json")
    command(RbConfig.ruby, "scripts/generate_ml50_sbom.rb", "--output", sbom)
    document = CI.run_file(sbom)
    raise "checked-in inventory differs" unless document == CI.run_file("ml50/sbom.spdx.json")
    command(RbConfig.ruby, "scripts/scan_ml50_licenses.rb", "--sbom", sbom, "--output", licenses)
    command(RbConfig.ruby, "scripts/scan_ml50_secrets.rb", *files.flat_map { |path| ["--file", path] },
            "--output", secrets)
    [licenses, secrets].each { |file| raise "failed scan" unless CI.run_file(file)["status"] == "passed" }
    document.fetch("components").size
  end

  def digests(dir)
    OUTPUTS.to_h do |name|
      path = CI.artifact_path(dir, name)
      raise "missing cache output #{name}" unless path && File.size?(path)
      [name, CI.digest_file(path)]
    end
  end

  def restore(cache, target, manifest)
    return false unless digests(cache) == manifest
    OUTPUTS.each { |name| FileUtils.copy_file(File.join(cache, name), File.join(target, name)) }
    digests(target) == manifest
  end

  def run
    files = SOURCES.flat_map do |pattern|
      paths = Dir.glob(pattern)
      raise "missing scan scope #{pattern}" if paths.empty?
      paths
    end.uniq.sort
    sources = files.to_h { |path| [path, CI.digest_file(path)] }
    plan = CI.plan_file("ml50/ci_plan.json")
    raise "invalid CI plan" unless CI.validate_plan!(plan).fetch("ok")
    source_hash = Digest::SHA256.hexdigest(CI.canonical_json(sources))
    pins = { "sources" => source_hash, "ruby" => RUBY_DESCRIPTION, "epoch" => ENV["SOURCE_DATE_EPOCH"],
             "plan" => CI.plan_digest(plan), "schema" => "scan-cache/1" }
    key = Digest::SHA256.hexdigest(CI.canonical_json(pins))
    Dir.mktmpdir("ml50-scans") do |dir|
      cache = File.join(dir, key)
      raise "expected cold miss" if File.exist?(cache)
      Dir.mkdir(cache)
      count = generate(cache, files)
      cold = digests(cache)
      restored = Dir.mktmpdir("restored", dir)
      raise "expected warm hit" unless restore(cache, restored, cold)
      warm = digests(restored)
      rebuilt = Dir.mktmpdir("rebuild", dir)
      generate(rebuilt, files)
      raise "scan result drift" unless cold == warm && warm == digests(rebuilt)
      raise "inputs changed during replay" unless sources.all? { |path, sha| CI.digest_file(path) == sha }
      File.open(File.join(cache, OUTPUTS.first), "ab") { |io| io.write("altered") }
      raise "cache mutation undetected" if restore(cache, restored, cold)
      { commit: command("git", "rev-parse", "HEAD"), command: "ruby scripts/replay_ml50_scans.rb",
        scope: "toolchain license seed, locked inventory reproduction and ML50 implementation",
        components: count, scanned_files: files,
        inputs: pins, key: key, outputs: cold, cache: %w[miss hit independent_rebuild tamper_detected],
        limitations: %w[locked_license_policy_evaluated_separately no_release_attestation] }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  Dir.chdir(ReplayML50Scans::ROOT) { puts JSON.pretty_generate(ReplayML50Scans.run) }
end
