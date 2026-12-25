# frozen_string_literal: true

require "json"
require "digest"
require "base64"

module RailsFormal
  module ML50Inventory
    ROOT = File.expand_path("../..", __dir__)
    METADATA = File.join(ROOT, "ml50/rubygems-metadata.json")
    LOCKS = %w[rails_example/Gemfile.lock vendor/ruby-lean/Gemfile.lock].freeze
    NPM = "tools/quint/package-lock.json"
    module_function

    def read(path)
      File.binread(File.join(ROOT, path)).gsub("\r\n", "\n")
    end

    def gem_specs(text, path)
      raise "unsupported gem source in #{path}" unless text.start_with?("GEM\n  remote: https://rubygems.org/\n  specs:\n") &&
        text.scan(/^  remote: /).size == 1 && !text.match?(/^(?:GIT|PATH|PLUGIN SOURCE)$/)
      specs = text.split("  specs:\n", 2).last.split("\n\n", 2).first.lines(chomp: true).reject { |line| line.start_with?("      ") }
      raise "empty lock #{path}" if specs.empty?
      bundler = text.match(/^BUNDLED WITH\n +([\d.]+)$/) or raise "missing Bundler version"
      specs << "    bundler (#{bundler[1]})"
      checksums = text.scan(/^  (\S+ \([^)]+\)) sha256=([0-9a-f]{64})$/).to_h
      specs.map do |line|
        match = line.match(/\A    ([\w.-]+) \(([\w.]+)(?:-([\w.-]+))?\)\z/) or raise "unsupported spec #{line}"
        name, version, platform = match.captures
        platform ||= "ruby"
        checksum = checksums[line.strip]
        raise "missing checksum for #{line}" if text.include?("\nCHECKSUMS\n") && !checksum
        { "name" => name, "version" => version, "platform" => platform, "lockfile" => path,
          "registry" => "https://rubygems.org/api/v2/rubygems/#{name}/versions/#{version}.json?platform=#{platform}",
          "locked_sha256" => checksum }.compact
      end
    end

    def gems
      LOCKS.flat_map { |path| gem_specs(read(path), path) }
    end

    def gem_components(records = JSON.parse(File.binread(METADATA)))
      specs = gems
      raise "stale RubyGems record set" unless records.keys.sort == specs.map { |s| s["registry"] }.uniq.sort
      specs.map do |entry|
        meta = records.fetch(entry.fetch("registry"))
        unless meta.values_at("name", "version", "platform") == entry.values_at("name", "version", "platform") &&
               meta["sha"].to_s.match?(/\A[0-9a-f]{64}\z/) && (!entry["locked_sha256"] || entry["locked_sha256"] == meta["sha"])
          raise "registry identity or checksum mismatch: #{entry['registry']}"
        end
        entry.merge("scope" => "gem", "license" => meta.fetch("licenses"), "sha256" => meta.fetch("sha"))
      end
    end

    def npm_components(document = JSON.parse(read(NPM)))
      raise "unsupported npm lock" unless document["lockfileVersion"] == 3
      packages = document.fetch("packages")
      raise "empty npm lock" unless packages.key?("") && packages.size > 1
      packages.filter_map do |path, spec|
        next if path.empty?
        name = path.split("node_modules/").last
        version = spec.fetch("version")
        url = spec.fetch("resolved")
        unless name.match?(%r{\A(?:@[\w.-]+/)?[\w.-]+\z}) && version.match?(/\A[\w.-]+\z/) &&
               url == "https://registry.npmjs.org/#{name}/-/#{name.split('/').last}-#{version}.tgz"
          raise "unexpected npm package source for #{path}"
        end
        algorithm, digest = spec.fetch("integrity").split("-", 2)
        bytes = Base64.strict_decode64(digest.to_s)
        raise "invalid integrity for #{path}" unless algorithm == "sha512" && bytes.bytesize == 64
        label = spec.fetch("license")
        { "name" => name, "version" => version, "scope" => "npm", "lockfile" => NPM,
          "path" => path, "download" => url, "sha512" => bytes.unpack1("H*"),
          "declared" => label, "license" => [label == "Apache 2.0" ? "Apache-2.0" : label] }
      end
    end

    def components
      tools = JSON.parse(read("ml50/dependencies.json")).fetch("components")
      tools + gem_components + npm_components
    end

    def package(entry)
      licenses = entry.fetch("license")
      raise "invalid license metadata" unless licenses.is_a?(Array) && !licenses.empty? &&
        licenses.all? { |name| name.is_a?(String) && name.match?(/\A[\w.-]+\z/) }
      identity = entry.values_at("scope", "lockfile", "path", "name", "version", "platform")
      id = Digest::SHA256.hexdigest(JSON.generate(identity))
      record = {
        "SPDXID" => "SPDXRef-Package-#{id}", "name" => entry.fetch("name"),
        "versionInfo" => entry.fetch("version"), "downloadLocation" => entry.fetch("download", "NOASSERTION"),
        "filesAnalyzed" => false, "licenseConcluded" => "NOASSERTION",
        "licenseDeclared" => licenses.size == 1 ? licenses.first : "NOASSERTION",
        "copyrightText" => "NOASSERTION",
        "sourceInfo" => JSON.generate(entry.slice("scope", "lockfile", "path", "platform", "registry", "declared", "license"))
      }
      %w[sha256 sha512].each do |key|
        next unless entry[key]
        record["checksums"] = [{ "algorithm" => key.upcase, "checksumValue" => entry.fetch(key) }]
      end
      record
    end

    def spdx
      packages = components.map { |entry| package(entry) }
      ids = packages.map { |entry| entry.fetch("SPDXID") }
      raise "duplicate package identity" unless ids.uniq == ids
      inputs = (LOCKS + [NPM, "ml50/dependencies.json", "ml50/rubygems-metadata.json"]).to_h do |path|
        [path, Digest::SHA256.hexdigest(read(path))]
      end
      digest = Digest::SHA256.hexdigest(JSON.generate([inputs, packages]))
      {
        "spdxVersion" => "SPDX-2.3", "dataLicense" => "CC0-1.0", "SPDXID" => "SPDXRef-DOCUMENT",
        "name" => "lean-ruby-transpiler-locked-dependencies",
        "documentNamespace" => "https://github.com/stockedge/lean-ruby-transpiler/spdx/#{digest}",
        "creationInfo" => { "created" => "2026-12-13T15:05:54Z", "creators" => ["Tool: ml50-inventory-1"] },
        "comment" => JSON.generate(inputs), "documentDescribes" => ids, "packages" => packages
      }
    end
  end
end
