#!/usr/bin/env ruby
# frozen_string_literal: true

require "fileutils"
require "tmpdir"
require_relative "../lib/rails_formal/assurance_import"

abort "Usage: ruby tools/assurance_import.rb SNAPSHOT NEW_DIRECTORY" unless ARGV.size == 2
snapshot_path, output = ARGV.map { |path| File.expand_path(path) }
abort "output already exists" if File.exist?(output) || File.symlink?(output)
root = File.expand_path("../rails_formal/assurance", __dir__)
load_json = ->(file) { JSON.parse(File.read(file, encoding: "utf-8")) }
read = ->(name) { load_json.call(File.join(root, "#{name}.json")) }
documents = RailsFormal::AssuranceImport.build(
  snapshot: load_json.call(snapshot_path), catalog: read.call("issues"), resolution: read.call("resolution"),
  contracts: read.call("criterion_contracts"), audit: read.call("audit_findings")
)
parent = File.dirname(output)
FileUtils.mkdir_p(parent)
Dir.mktmpdir("review-", parent) do |temp|
  stage = File.join(temp, "bundle")
  Dir.mkdir(stage)
  documents.each do |name, document|
    File.binwrite(File.join(stage, "#{name}.json"), JSON.pretty_generate(document) + "\n")
  end
  File.rename(stage, output)
end
puts JSON.generate(documents.fetch("import_review"))
