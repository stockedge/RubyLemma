#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "json"
require "optparse"
require "open3"
require "tempfile"

options = { translator: File.expand_path("rspec_to_quint.rb", __dir__) }
OptionParser.new do |parser|
  parser.banner = "Usage: ruby tools/evaluate_rails_matrix.rb --target NAME=CHECKOUT[=REVISION] [--target ...] --output FILE"
  parser.on("--target SPEC", "Repeatable NAME=CHECKOUT[=REVISION]") { |value| (options[:targets] ||= []) << value }
  parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
  parser.on("--translator PATH") { |value| options[:translator] = File.expand_path(value) }
end.parse!

raise OptionParser::MissingArgument, "at least one --target is required" if options.fetch(:targets, []).empty?
raise OptionParser::MissingArgument, "--output is required" unless options[:output]

evaluator = File.expand_path("evaluate_rails_repository.rb", __dir__)
summaries = options.fetch(:targets).map do |spec|
  name, root, revision, extra = spec.split("=", 4)
  raise ArgumentError, "target must be NAME=CHECKOUT[=REVISION]: #{spec}" if name.to_s.empty? || root.to_s.empty? || extra
  root = File.expand_path(root)
  raise ArgumentError, "duplicate target name: #{name}" if options.fetch(:targets).count { |candidate| candidate.split("=", 2).first == name } > 1

  Tempfile.create(["rails-formal-matrix-", ".json"]) do |summary|
    # Close the parent handle before the child replaces the file: Windows
    # locks open files, so an atomic rename in the child would fail.
    summary.close
    command = [RbConfig.ruby, evaluator, "--root", root, "--summary", summary.path,
               "--repository", name, "--translator", options.fetch(:translator)]
    command.concat(["--revision", revision, "--require-revision"]) if revision
    stdout, stderr, status = Open3.capture3(*command)
    unless status.success?
      raise "evaluation failed for #{name} (#{status.exitstatus}): #{stderr.empty? ? stdout : stderr}"
    end
    result = JSON.parse(File.read(summary.path))
    result["repository"]["target_name"] = name
    result["evaluation_command"] = command
    result
  end
end

metric_keys = %w[selected_source_count evidence_count candidate_count extractor_supported_sources uninterpreted_construct_count]
matrix = {
  "schema_version" => 1,
  "kind" => "rails_formal_external_repository_matrix",
  "evaluator" => { "path" => "tools/evaluate_rails_repository.rb",
                   "sha256" => Digest::SHA256.file(evaluator).hexdigest,
                   "translator_sha256" => Digest::SHA256.file(options.fetch(:translator)).hexdigest },
  "target_count" => summaries.length,
  "targets" => summaries,
  "comparison" => {
    "metrics" => metric_keys.to_h do |key|
      [key, summaries.to_h do |summary|
        repository = summary.fetch("repository").fetch("target_name")
        value = key == "selected_source_count" ? summary.dig("scope", key) :
          key == "evidence_count" || key == "candidate_count" ? summary.dig("results", key) :
          key == "extractor_supported_sources" ? summary.dig("results", key) :
          summary.dig("results", key)
        [repository, value]
      end]
    end,
    "coverage_by_status" => summaries.to_h do |summary|
      [summary.dig("repository", "target_name"), summary.dig("results", "coverage_by_status")]
    end,
    "uninterpreted_constructs_by_kind" => summaries.to_h do |summary|
      [summary.dig("repository", "target_name"), summary.dig("results", "uninterpreted_constructs_by_kind")]
    end
  },
  "limitations" => [
    "The matrix compares static evidence extraction and candidate-generation coverage only.",
    "It does not establish semantic equivalence, Rails runtime refinement, property validity, or whole-repository correctness.",
    "A revision is pinned and verified only when the target is supplied as NAME=CHECKOUT=REVISION."
  ]
}

FileUtils.mkdir_p(File.dirname(options.fetch(:output)))
File.write(options.fetch(:output), JSON.pretty_generate(matrix) + "\n")
puts JSON.pretty_generate(matrix)
