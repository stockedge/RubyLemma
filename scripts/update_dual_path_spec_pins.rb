#!/usr/bin/env ruby
# frozen_string_literal: true

# Refresh the artifact and harness sha256 pins inside the checked-in dual-path
# reduced specs. The specs are inputs to both the runtime harnesses and the
# proof-composition same-specification check, so their pins must describe the
# current bytes.
#
#   ruby scripts/update_dual_path_spec_pins.rb --write
#   ruby scripts/update_dual_path_spec_pins.rb --check
require "json"

ROOT = File.expand_path("..", __dir__)
SPECS = %w[
  rails_formal/create_approve_spec.json
  test/fixtures/evaluation/bidirectional/authorization.json
  test/fixtures/evaluation/bidirectional/paid_leave.json
  test/fixtures/evaluation/bidirectional/policy_features.json
].freeze

def digest(path)
  data = File.binread(path)
  data = data.gsub("\r\n", "\n") if path.match?(/\.(?:rb|json|md|lean|yml|yaml|txt|rbs|sh)\z/)
  require "digest"
  Digest::SHA256.hexdigest(data)
end

write = ARGV.include?("--write")
changed = false
SPECS.each do |relative|
  path = File.join(ROOT, relative)
  next unless File.file?(path)

  document = JSON.parse(File.read(path, encoding: "utf-8"))
  before = JSON.generate(document)
  document.fetch("paths").each_value do |config|
    artifact = File.join(ROOT, config.fetch("artifact"))
    harness = File.join(ROOT, config.fetch("harness"))
    raise "#{relative}: missing artifact #{config['artifact']}" unless File.file?(artifact)
    raise "#{relative}: missing harness #{config['harness']}" unless File.file?(harness)

    config["sha256"] = digest(artifact)
    config["harness_sha256"] = digest(harness)
  end
  after = JSON.generate(document)
  next if before == after

  changed = true
  if write
    File.write(path, JSON.pretty_generate(document) + "\n")
    puts "updated #{relative}"
  else
    warn "stale pins: #{relative}"
  end
end
if !write && changed
  exit 3
elsif !changed
  puts "all dual-path spec pins are current"
end
