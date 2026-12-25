#!/usr/bin/env ruby
# frozen_string_literal: true

require "net/http"
require "rubygems/package"
require "stringio"
require "zlib"
require_relative "../lib/rails_formal/ml50_inventory"

module ML50LicenseSources
  extend self

  def fetch(url)
    uri = URI(url)
    raise "unsupported package host" unless %w[rubygems.org registry.npmjs.org].include?(uri.host) && uri.scheme == "https"
    response = Net::HTTP.get_response(uri)
    raise "#{uri} returned #{response.code}" unless response.is_a?(Net::HTTPSuccess)
    response.body.b
  end

  def member(io, path)
    matches = []
    Gem::Package::TarReader.new(io) do |archive|
      archive.each do |file|
        next unless file.full_name == path && file.file?
        matches << file.read
      end
    end
    raise "expected one #{path}" unless matches.one?
    matches.first
  end

  def verify(entry)
    name, version = entry.values_at("name", "version")
    if entry.fetch("scope") == "gem"
      archive = "#{name}-#{version}.gem"
      url = "https://rubygems.org/gems/#{archive}"
      local = Gem.path.map { |path| File.join(path, "cache", archive) }.find { |path| File.file?(path) }
      bytes = local ? File.binread(local) : fetch(url)
      checksum = Digest::SHA256.hexdigest(bytes)
      raise "gem digest mismatch" unless checksum == entry.fetch("sha256")
      payload = member(StringIO.new(bytes), "data.tar.gz")
      path = { "rdoc" => "LICENSE.rdoc", "diff-lcs" => "LICENCE.md" }.fetch(name)
    else
      url = entry.fetch("download")
      payload = fetch(url)
      checksum = Digest::SHA512.hexdigest(payload)
      raise "npm digest mismatch" unless checksum == entry.fetch("sha512")
      path = "package/LICENSE.md"
    end
    text = Zlib::GzipReader.wrap(StringIO.new(payload)) { |io| member(io, path) }
    pattern = case name
              when "rdoc" then /SPDX-License-Identifier: Ruby or GPL-2\.0-only/
              when "diff-lcs" then /available under three licenses:.*or the MIT license\./m
              else /# Blue Oak Model License\s+Version 1\.0\.0/
              end
    raise "unexpected license text in #{name}" unless pattern.match?(text)
    { name: name, version: version, url: url, archive_digest: checksum,
      path: path, text_sha256: Digest::SHA256.hexdigest(text), declarations: entry.fetch("license") }
  end

  def report
    inventory = RailsFormal::ML50Inventory
    plan = JSON.parse(inventory.read("ml50/ci_plan.json"))
    policy = plan.fetch("license_policy")
    selected = inventory.components.select do |item|
      item.fetch("license").any? { |id| policy.fetch("deny").include?(id) || !policy.fetch("allow").include?(id) }
    end
    selected.map { |item| verify(item) }
  end
end

puts JSON.pretty_generate(ML50LicenseSources.report) if $PROGRAM_NAME == __FILE__
