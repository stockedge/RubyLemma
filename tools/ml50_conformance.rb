#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/ml50/registry"
require_relative "../lib/ml50/adapter_sdk"
require_relative "../lib/ml50/adapters"
require_relative "../lib/ml50/conformance"
require_relative "../lib/ml50/assurance"

command = ARGV.shift
case command
when "validate-registry"
  data = ML50::Registry.load
  puts JSON.pretty_generate({ "status" => "valid", "language_count" => data.fetch("language_count"), "snapshot_month" => data.fetch("snapshot_month") })
when "suite"
  require_relative "../lib/ml50/profile_probe"
  output = nil
  OptionParser.new { |p| p.on("--dashboard PATH") { |v| output = v } }.parse!
  reports = []
  dashboard = ML50::Assurance.build_matrix do |report|
    probe = ML50::ProfileProbe.compare(report.fetch("profile_id"))
    report["versions"] = probe.fetch("commands").filter_map { |cmd| cmd["version"] }
    report["probe_status"] = probe.fetch("status")
    reports << report
  end
  File.binwrite(output, JSON.pretty_generate(dashboard) + "\n") if output
  expected = ML50::Adapters::LANGUAGE_PROFILES.keys.sort
  passed = reports.map { |r| r["language"] }.sort == expected && !reports.empty? &&
           reports.all? { |r| r["status"] == "passed" && r["probe_status"] == "matched" && !r["versions"].empty? }
  files = %w[tools/ml50_conformance.rb lib/ml50/conformance.rb lib/ml50/native_batch.rb lib/ml50/assurance.rb
             lib/ml50/guarded_roundtrip.rb lib/ml50/kotlin_runtime.rb adapters/ml50/kotlin/packages.sha256
             lib/ml50/jvm_runtime.rb adapters/ml50/scala/packages.sha256
             lib/ml50/adapters.rb lib/ml50/adapter_sdk.rb lib/ml50/sdk/process_runner.rb lib/ml50/profile_probe.rb]
  puts JSON.pretty_generate({
    "issue" => 91, "criteria" => %w[#91.C1 #91.C2 #91.C3 #91.C4],
    "revision" => IO.popen(%w[git rev-parse HEAD], &:read).strip,
    "command" => "ruby tools/ml50_conformance.rb suite",
    "scope" => "Registered unit/qty integer fixtures only. The 100 generated trials are additional to the boundary corpus.",
    "registered_suite_passed" => passed,
    "unsupported" => dashboard["languages"].select { |row| row["status"] == "unsupported_profile" }.map { |row| row["id"] },
    "assumptions" => ["Trusted fixtures and local compilers", "Short-lived process isolation only",
                      "No Lean equivalence or signed CI attestation", "Shrinking searches a finite candidate set"],
    "sha256" => files.to_h { |path| [path, Digest::SHA256.file(File.expand_path("../#{path}", __dir__)).hexdigest] },
    "reports" => reports
  })
  exit 1 unless passed
when "dashboard"
  out_path = nil
  OptionParser.new { |p| p.on("--output PATH") { |v| out_path = v } }.parse!
  report = ML50::Assurance.build_matrix
  json = JSON.pretty_generate(report)
  if out_path
    File.write(out_path, json + "\n")
    puts "wrote #{out_path} (#{report['total_languages']} languages, counts=#{report['counts'].inspect})"
  else
    puts json
  end
when "replay"
  lang, kind, unit, qty, digest = ARGV
  abort "Usage: ml50_conformance.rb replay LANG KIND UNIT QTY [SHA256]" unless (4..5).cover?(ARGV.length)
  spec = ML50::Assurance.default_fixture_for(lang)
  report = ML50::Conformance.replay(lang, kind, Integer(unit, 10), Integer(qty, 10), **spec, expected_digest: digest)
  puts JSON.pretty_generate(report)
  exit 1 unless report["reproduced"]
when "verify"
  lang = ARGV.shift || abort("Usage: ml50.rb verify <lang_id>")
  spec = ML50::Assurance.default_fixture_for(lang)
  report = ML50::Conformance.verify_language(lang, **spec)
  puts JSON.pretty_generate(report)
  exit 1 unless report["status"] == "passed"
else
  warn "Usage: ml50_conformance.rb {validate-registry|dashboard|suite|verify LANG|replay LANG KIND UNIT QTY}"
  exit 2
end
