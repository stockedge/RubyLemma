#!/usr/bin/env ruby
# frozen_string_literal: true

# Refresh the machine-checked parts of rails_formal/proof_composition.json:
#
# * artifact sha256 pins for the manifest's layers, links, paths, and
#   comprehension evidence;
# * the same-specification file/content digests and target-property list;
# * each theorem binding's normalized #check statement, statement hash, and
#   #print axioms closure, plus verification that every input-domain witness
#   still compiles.
#
# The script intentionally does not invent statements or axioms. It asks Lean.
# Run it after editing Lean sources or manifest witnesses:
#
#   ruby scripts/update_proof_composition_manifest.rb --write
#   ruby scripts/update_proof_composition_manifest.rb --check
require "digest"
require "json"
require "open3"
require "tmpdir"

ROOT = File.expand_path("..", __dir__)
MANIFEST = File.join(ROOT, "rails_formal/proof_composition.json")
$LOAD_PATH.unshift(File.join(ROOT, "lib"))
require "rails_formal/proof_composition"

P = RailsFormal::ProofComposition
TEXT_EXTENSIONS = P::TEXT_EXTENSIONS

def digest_file(path)
  RailsFormal::StableDigest.file_sha256(
    path, normalize_newlines: TEXT_EXTENSIONS.include?(File.extname(path).downcase)
  )
end

def module_name(source)
  source.sub(/\.lean\z/, "").tr("/", ".").sub(/\A\./, "")
end

def lean_body(manifest)
  theorems = manifest.fetch("theorem_bindings").keys
  imports = manifest.fetch("theorem_bindings").values.map { |row| module_name(row.fetch("source")) }.uniq.sort
  body = +""
  body << imports.map { |name| "import #{name}\n" }.join
  body << "\n"
  theorems.each do |theorem|
    body << "#check #{theorem}\n"
    body << "#print axioms #{theorem}\n"
  end
  manifest.fetch("theorem_bindings").each do |theorem, binding|
    next unless binding["input_domain"]

    binding["input_domain"].fetch("witnesses").each do |witness|
      body << "-- input-domain witness for #{theorem}\n"
      if witness["expected"]
        body << "example : (#{witness['expr']}) = #{witness['expected']} := #{witness['proof']}\n"
      else
        body << "example : (#{witness['expr']}) := #{witness['proof']}\n"
      end
    end
  end
  [body, imports]
end

def refresh_pins!(manifest)
  manifest.fetch("layers").each do |layer|
    layer.fetch("artifacts").each do |artifact|
      absolute = File.join(ROOT, artifact.fetch("path"))
      raise "missing artifact #{artifact['path']}" unless File.file?(absolute)
      artifact["sha256"] = digest_file(absolute)
    end
  end
  manifest.fetch("link_segments").each do |link|
    Array(link["artifacts"]).each do |artifact|
      absolute = File.join(ROOT, artifact.fetch("path"))
      raise "missing artifact #{artifact['path']}" unless File.file?(absolute)
      artifact["sha256"] = digest_file(absolute)
    end
  end
  manifest.fetch("verification_paths").each_value do |path|
    { "artifact" => "sha256", "harness" => "sha256" }.each do |key, digest_key|
      absolute = File.join(ROOT, path.fetch(key).fetch("path"))
      raise "missing #{key} #{path[key]['path']}" unless File.file?(absolute)
      path.fetch(key)[digest_key] = digest_file(absolute)
    end
  end
  if (evidence = manifest.dig("comprehension", "evidence")).is_a?(Hash)
    absolute = File.join(ROOT, evidence.fetch("path"))
    raise "missing comprehension evidence" unless File.file?(absolute)
    evidence["sha256"] = digest_file(absolute)
  end
  same = manifest.fetch("same_specification")
  spec_path = File.join(ROOT, same.fetch("spec_path"))
  spec = JSON.parse(File.read(spec_path, encoding: "utf-8"))
  same["spec_id"] = spec.fetch("spec_id")
  same["spec_sha256"] = digest_file(spec_path)
  same["spec_document_sha256"] = RailsFormal::StableDigest.sha256(spec)
  properties = spec.dig("reduced_spec", "properties")
  same["property_ids"] = properties.map { |row| row.fetch("id") }
  same["property_theorems"] = properties.map { |row| row.fetch("theorem") }
  same["input_domain_sha256"] = RailsFormal::StableDigest.sha256(spec.fetch("vectors"))
end

def refresh_bindings!(manifest)
  body, imports = lean_body(manifest)
  result = P.default_binding_checker(body, root: ROOT)
  unless result.fetch("status") == "passed"
    warn result.fetch("output_tail")
    raise "Lean binding check failed: #{result['error']}"
  end
  expected_witnesses = manifest.fetch("theorem_bindings").sum do |_theorem, binding|
    binding["input_domain"] ? binding["input_domain"].fetch("witnesses").length : 0
  end
  unless result.dig("witnesses", "count") == expected_witnesses
    raise "Lean checked #{result.dig('witnesses', 'count')}/#{expected_witnesses} input-domain witnesses"
  end
  checks = result.fetch("checks")
  manifest.fetch("theorem_bindings").each do |theorem, binding|
    check = checks.fetch(theorem) { raise "Lean did not report #{theorem}" }
    statement = P.normalize_statement(check.fetch("statement"))
    binding["statement"] = statement
    binding["statement_sha256"] = Digest::SHA256.hexdigest(statement)
    binding["axioms"] = Array(check.fetch("axioms")).sort
    binding.fetch("conclusion_markers").each do |marker|
      raise "#{theorem} does not contain marker #{marker.inspect}" unless statement.include?(marker)
    end
  end
  {
    "theorems" => checks.length,
    "witnesses" => expected_witnesses,
    "imports" => imports,
    "command" => result["command"],
    "output_sha256" => result["output_sha256"]
  }
end

write = ARGV.include?("--write")
check = ARGV.include?("--check") || !write
manifest = JSON.parse(File.read(MANIFEST, encoding: "utf-8"))
before = JSON.generate(manifest)
refresh_pins!(manifest)
summary = refresh_bindings!(manifest)
after = JSON.generate(manifest)

if write
  File.write(MANIFEST, JSON.pretty_generate(manifest) + "\n")
  puts "updated #{MANIFEST}"
elsif check && before != after
  warn "manifest is stale; run: ruby scripts/update_proof_composition_manifest.rb --write"
  exit 3
end
puts JSON.generate(summary)
