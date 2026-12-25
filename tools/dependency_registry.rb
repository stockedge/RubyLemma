#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/dependency_registry"

options = { root: Dir.pwd }
OptionParser.new do |parser|
  parser.banner = "Usage: dependency_registry.rb --contract CONTRACT.json --lockfile Gemfile.lock [--native NATIVE.json] [--root PATH] [--target-commit SHA] [--trust-store PATH] [--output PATH]"
  parser.on("--contract PATH") { |value| options[:contract] = File.expand_path(value) }
  parser.on("--lockfile PATH") { |value| options[:lockfile] = File.expand_path(value) }
  parser.on("--native PATH") { |value| options[:native] = File.expand_path(value) }
  parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
  parser.on("--target-commit SHA") { |value| options[:target_commit] = value }
  parser.on("--trust-store PATH") { |value| options[:trust_store] = File.expand_path(value) }
  parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
end.parse!
raise OptionParser::MissingArgument, "--contract is required" unless options[:contract]
raise OptionParser::MissingArgument, "--lockfile is required" unless options[:lockfile]

contract = JSON.parse(File.read(options.fetch(:contract), encoding: "utf-8"))
native = options[:native] ? JSON.parse(File.read(options.fetch(:native), encoding: "utf-8")) : nil
report = RailsFormal::DependencyRegistry.audit(
  contract: contract, lockfile: options.fetch(:lockfile), native_registry: native, root: options.fetch(:root),
  target_commit: options[:target_commit], trust_store: options[:trust_store]
)
if options[:output]
  File.write(options[:output], JSON.pretty_generate(report) + "\n")
else
  puts JSON.pretty_generate(report)
end
exit(report.fetch("status") == "registered" ? 0 : 3)
