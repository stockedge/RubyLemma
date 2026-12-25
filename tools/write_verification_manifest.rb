#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/verification_manifest"

options = {
  toolchain: {},
  jobs: {},
  skips: [],
  limitations: [],
  required_areas: []
}

def job_entry(options, id)
  options[:jobs][id] ||= {
    id: id, result: nil, required: true, timeout: nil, timed_out: false,
    areas: [], toolchain: {}, targets: [], skips: [], artifacts: [], diagnostics: [], cache: nil
  }
end

OptionParser.new do |parser|
  parser.banner = "Usage: write_verification_manifest.rb --workflow NAME --commit SHA [options] --output PATH"
  parser.on("--input PATH") { |value| options[:input] = value }
  parser.on("--workflow NAME") { |value| options[:workflow] = value }
  parser.on("--run-id ID") { |value| options[:run_id] = value }
  parser.on("--event NAME") { |value| options[:event] = value }
  parser.on("--commit SHA") { |value| options[:commit] = value }
  parser.on("--toolchain KEY=VALUE", "Ruby, Lean, Quint, etc.") { |value| options[:toolchain][value.split("=", 2).first] = value.split("=", 2).last }
  parser.on("--job ID=RESULT", "Repeatable; suffix /optional makes the job optional") do |value|
    id, result, flags = value.split("=", 3)
    raise ArgumentError, "invalid --job #{value.inspect}; expected ID=RESULT[/optional]" if id.to_s.empty? || result.to_s.empty?

    entry = job_entry(options, id)
    entry[:result] = result
    entry[:required] = !flags.to_s.split("/").include?("optional")
  end
  parser.on("--job-timeout JOB=MINUTES", "Required job timeout budget") do |value|
    id, minutes = value.split("=", 2)
    job_entry(options, id)[:timeout] = Integer(minutes)
  end
  parser.on("--job-timed-out JOB", "The job exceeded its timeout") { |value| job_entry(options, value)[:timed_out] = true }
  parser.on("--job-area JOB=AREA", "Repeatable; proof, quint, rubycore, rails_replay, pbt, publish_safety") do |value|
    id, area = value.split("=", 2)
    job_entry(options, id)[:areas] << area
  end
  parser.on("--job-toolchain JOB=KEY=VALUE", "Repeatable; per-job toolchain evidence") do |value|
    id, key, val = value.split("=", 3)
    raise ArgumentError, "invalid --job-toolchain #{value.inspect}" if id.to_s.empty? || key.to_s.empty? || val.to_s.empty?

    job_entry(options, id)[:toolchain][key] = val
  end
  parser.on("--target JOB=ID[=STATUS][/optional]", "Repeatable; executed target (defaults to auto: passed only if the job succeeded)") do |value|
    id, target_id, status = value.split("=", 3)
    raise ArgumentError, "invalid --target #{value.inspect}" if id.to_s.empty? || target_id.to_s.empty?

    status, flags = status.to_s.split("/", 2)
    status = status.to_s
    job_entry(options, id)[:targets] << {
      "id" => target_id, "status" => status.empty? ? "auto" : status,
      "required" => !flags.to_s.split("/").include?("optional")
    }
  end
  parser.on("--job-skip JOB=CHECK=REASON", "Repeatable; suffix /optional makes the skip non-blocking") do |value|
    id, check, reason, flags = value.split("=", 4)
    raise ArgumentError, "invalid --job-skip #{value.inspect}" if id.to_s.empty? || check.to_s.empty?

    job_entry(options, id)[:skips] << { "check" => check, "reason" => reason, "required" => !flags.to_s.split("/").include?("optional") }
  end
  parser.on("--job-artifact JOB=PATH", "Repeatable") { |value| id, path = value.split("=", 2); job_entry(options, id)[:artifacts] << path }
  parser.on("--job-diagnostic JOB=PATH", "Repeatable; diagnostic artifact left for failure triage") do |value|
    id, path = value.split("=", 2)
    job_entry(options, id)[:diagnostics] << path
  end
  parser.on("--cache JOB=MODE,key=...,components=a+b+c,inputs_sha256=...", "Record cache mode and binding evidence") do |value|
    id, spec = value.split("=", 2)
    parts = spec.to_s.split(",")
    mode = parts.shift
    record = { "mode" => mode }
    parts.each do |part|
      key, val = part.split("=", 2)
      raise ArgumentError, "invalid --cache field #{part.inspect}" if key.to_s.empty? || val.to_s.empty?

      record[key] = key == "components" ? val.split("+") : val
    end
    job_entry(options, id)[:cache] = record
  end
  parser.on("--skip CHECK=REASON", "Repeatable; suffix /optional makes the skip non-blocking") do |value|
    check, reason, flags = value.split("=", 3)
    options[:skips] << { "check" => check, "reason" => reason, "required" => !flags.to_s.split("/").include?("optional") }
  end
  parser.on("--required-area AREA", "Repeatable; defaults to every evidence area") { |value| options[:required_areas] << value }
  parser.on("--limitation TEXT", "Repeatable") { |value| options[:limitations] << value }
  parser.on("--output PATH") { |value| options[:output] = value }
  parser.on("--markdown PATH") { |value| options[:markdown] = value }
end.parse!

document = if options[:input]
  JSON.parse(File.read(options[:input], encoding: "utf-8"))
else
  raise OptionParser::MissingArgument, "--workflow is required" unless options[:workflow]
  raise OptionParser::MissingArgument, "--commit is required" unless options[:commit]
  raise OptionParser::MissingArgument, "--output is required" unless options[:output]
  jobs = options[:jobs].values.map do |job|
    raise ArgumentError, "job #{job[:id]} is missing --job ID=RESULT" if job[:result].to_s.empty?

    {
      "id" => job[:id], "result" => job[:result], "required" => job[:required],
      "timeout_minutes" => job[:timeout], "timed_out" => job[:timed_out],
      "areas" => job[:areas].uniq, "toolchain" => job[:toolchain],
      "targets" => job[:targets], "skips" => job[:skips],
      "artifacts" => job[:artifacts], "diagnostics" => job[:diagnostics],
      "cache" => job[:cache]
    }
  end
  {
    "schema_version" => RailsFormal::VerificationManifest::SCHEMA_VERSION,
    "workflow" => { "name" => options.fetch(:workflow), "commit" => options.fetch(:commit),
                    "run_id" => options[:run_id], "event" => options[:event] },
    "toolchain" => options.fetch(:toolchain),
    "required_areas" => options[:required_areas],
    "jobs" => jobs,
    "skips" => options.fetch(:skips),
    "limitations" => options.fetch(:limitations)
  }
end

manifest = RailsFormal::VerificationManifest.build(document)
if options[:output]
  File.write(options[:output], JSON.pretty_generate(manifest) + "\n")
else
  puts JSON.pretty_generate(manifest)
end
if options[:markdown]
  File.write(options[:markdown], RailsFormal::VerificationManifest.render_markdown(manifest) + "\n")
end
warn manifest.dig("summary", "message")
exit(manifest.fetch("status") == "passed" ? 0 : 1)
