#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "json"
require "optparse"
require "open3"
require_relative "../lib/rails_formal/evidence"
require_relative "../lib/rails_formal/evidence_audit"
require_relative "../lib/rails_formal/evidence_independent_verifier"
require_relative "../lib/rails_formal/governance"
require_relative "../lib/rails_formal/validation"

options = { root: Dir.pwd, translator: File.expand_path("rspec_to_quint.rb", __dir__) }
OptionParser.new do |parser|
  parser.banner = "Usage: ruby tools/evaluate_rails_repository.rb --root CHECKOUT --summary OUTPUT.json [--repository NAME] [--revision SHA]"
  parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
  parser.on("--summary PATH") { |value| options[:summary] = File.expand_path(value) }
  parser.on("--repository NAME") { |value| options[:repository] = value }
  parser.on("--revision SHA") { |value| options[:revision] = value }
  parser.on("--require-revision") { options[:require_revision] = true }
  parser.on("--evidence PATH") { |value| options[:evidence] = File.expand_path(value) }
  parser.on("--translator PATH") { |value| options[:translator] = File.expand_path(value) }
end.parse!

raise OptionParser::MissingArgument, "--summary is required" unless options[:summary]
root = options.fetch(:root)
raise ArgumentError, "repository checkout does not exist" unless File.directory?(root)

patterns = [
  "Gemfile", "Gemfile.lock", "config/application.rb", "config/routes.rb",
  "db/schema.rb", "db/structure.sql", "db/migrate/**/*.rb",
  "app/models/**/*.rb", "app/policies/**/*.rb", "app/controllers/**/*.rb", "app/services/**/*.rb",
  "app/jobs/**/*.rb", "app/helpers/**/*.rb",
  "spec/**/*_spec.rb", "test/**/*_test.rb",
  "spec/**/*_helper.rb", "spec/support/**/*.rb", "test/**/*_helper.rb", "test/support/**/*.rb",
  "sig/**/*.rbs", "app/**/*.rbs"
]
independent_scope = { "include" => patterns }
independent_inventory = RailsFormal::EvidenceIndependentVerifier.source_inventory(
  root: root, scope: independent_scope
)
relative_paths = independent_inventory.fetch("files").map { |entry| entry.fetch("path") }.sort
raise ArgumentError, "no Rails/Ruby source files found in selected repository paths" if relative_paths.empty?

git_out, _git_err, git_status = Open3.capture3("git", "-C", root, "rev-parse", "HEAD")
checkout_revision = git_status.success? ? git_out.strip : "unversioned"
if options[:revision] && checkout_revision != options[:revision]
  raise ArgumentError, "checkout revision mismatch: expected #{options[:revision]}, got #{checkout_revision}"
end
if options[:require_revision] && !options[:revision]
  raise ArgumentError, "--require-revision requires --revision SHA"
end
evidence = RailsFormal::EvidenceExtractor.new(root: root, rspec_translator_path: options.fetch(:translator)).extract(relative_paths)
RailsFormal::Validation.evidence!(evidence)
audit = RailsFormal::EvidenceAudit.audit_evidence(
  evidence, root: root, independent_inventory: independent_inventory,
  verify_git: options[:require_revision] ? true : :auto
)

coverage_counts = evidence.fetch("coverage").group_by { |item| item.fetch("status") }.transform_values(&:length)
construct_counts = evidence.fetch("coverage").flat_map { |item| item.fetch("unsupported_constructs", []) }
  .group_by { |item| item.fetch("construct") }.transform_values(&:length)
candidates = RailsFormal::Governance.candidates(evidence)
summary = {
  "schema_version" => 1,
  "kind" => "rails_formal_external_repository_evaluation",
  "repository" => { "name" => options[:repository], "revision" => options[:revision],
                     "checkout_revision" => checkout_revision,
                     "revision_verified" => options[:revision] ? checkout_revision == options[:revision] : false },
  "extractor" => { "version" => RailsFormal::EXTRACTOR_VERSION,
                    "translator_sha256" => Digest::SHA256.file(options.fetch(:translator)).hexdigest },
  "scope" => { "selected_source_count" => relative_paths.length,
               "source_paths_sha256" => Digest::SHA256.hexdigest(relative_paths.join("\n")),
               "independent_walk_origin" => independent_inventory.fetch("origin"),
               "source_classes" => { "models" => relative_paths.count { |path| path.match?(%r{\Aapp/models/}) },
                                     "controllers" => relative_paths.count { |path| path.match?(%r{\Aapp/controllers/}) },
                                     "services_and_policies" => relative_paths.count { |path| path.match?(%r{\Aapp/(services|policies)/}) },
                                     "rspec" => relative_paths.count { |path| path.match?(%r{\Aspec/.*_spec\.rb\z}) },
                                     "minitest" => relative_paths.count { |path| path.match?(%r{\Atest/.*_test\.rb\z}) },
                                     "schema_and_config" => relative_paths.count { |path| path.match?(%r{\A(db/|config/application\.rb\z|Gemfile\z)}) },
                                     "routes" => relative_paths.count { |path| path.match?(%r{\Aconfig/routes\.rb\z}) },
                                     "jobs" => relative_paths.count { |path| path.match?(%r{\Aapp/jobs/}) },
                                     "helpers" => relative_paths.count { |path| path.match?(%r{\A(?:app/helpers/|spec/support/|test/support/|(?:spec|test)/[^/]*_helper\.rb\z)}) },
                                     "migrations" => relative_paths.count { |path| path.match?(%r{\Adb/migrate/}) },
                                     "rbs" => relative_paths.count { |path| path.end_with?(".rbs") },
                                     "lockfiles" => relative_paths.count { |path| path.match?(%r{\A(?:.*/)?(?:Gemfile\.lock|gems\.locked)\z}) } } },
  "results" => { "evidence_count" => evidence.fetch("evidence").length,
                 "evidence_by_kind" => evidence.fetch("evidence").group_by { |item| item.fetch("kind") }.transform_values(&:length),
                 "coverage_by_status" => coverage_counts,
                 "uninterpreted_construct_count" => construct_counts.values.sum,
                 "uninterpreted_constructs_by_kind" => construct_counts,
                 "candidate_count" => candidates.length,
                 "extractor_supported_sources" => coverage_counts.fetch("supported", 0) },
  "verification" => {
    "kind" => "rails_formal_independent_filesystem_reconciliation",
    "origin" => independent_inventory.fetch("origin"),
    "status" => audit.fetch("status"),
    "completeness_status" => audit.fetch("completeness_status"),
    "issues" => audit.fetch("issues"),
    "denominators" => audit.fetch("denominators"),
    "source_classes" => audit.fetch("source_classes"),
    "walked_source_paths_sha256" => Digest::SHA256.hexdigest(relative_paths.join("\n"))
  },
  "limitations" => [
    "This is extractor coverage over the selected checkout paths, not whole-program semantic coverage.",
    "The independent recursive filesystem walk checks the selected file denominator, hashes, and coverage classifications against the submitted bundle.",
    "Route, job, callback, association, migration, schema, RBS, spec, helper, and lockfile inventory entries are source-span evidence, not semantic lowering.",
    "Only properties supported by the current RSpec/Quint translator become candidates; unsupported input remains fail-closed.",
    "No Lean refinement theorem or runtime Rails replay is implied by evidence extraction."
  ]
}

RailsFormal::Governance.write_json(options.fetch(:summary), summary)
RailsFormal::Governance.write_json(options[:evidence], evidence) if options[:evidence]
if audit.fetch("status") != "valid"
  warn "independent filesystem reconciliation failed: #{audit.fetch('issues').first(8).join('; ')}"
  exit 1
end
puts JSON.pretty_generate(summary)
