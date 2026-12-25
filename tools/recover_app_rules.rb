#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/app_rule_recovery"

Encoding.default_external = Encoding::UTF_8 if Encoding.default_external == Encoding::US_ASCII

options = {}
parser = OptionParser.new do |o|
  o.banner = "Usage: ruby tools/recover_app_rules.rb --allow-execution --root APP"
  o.on("--allow-execution", "Run trusted application tests and models") { options[:allow] = true }
  o.on("--root PATH") { |v| options[:root] = File.realpath(v) }
end

begin
  parser.parse!
  raise ArgumentError, "--allow-execution required for trusted apps" unless options[:allow]
  raise ArgumentError, parser.banner unless ARGV.empty? && options[:root]
  root = options[:root]
  raise ArgumentError, "missing Gemfile" unless File.file?(File.join(root, "Gemfile"))
  bootable = File.file?(File.join(root, "config/environment.rb")) ||
             ((File.file?(File.join(root, "db/schema.rb")) || File.directory?(File.join(root, "db/migrate"))) &&
              File.directory?(File.join(root, "app/models")))
  raise ArgumentError, "missing config/environment.rb or ActiveRecord models and schema" unless bootable

  report = RailsFormal::AppRuleRecovery.recover(options[:root])
  puts JSON.pretty_generate(report)
  exit(report["status"] == "recovered_hypotheses" ? 0 : 1)
rescue OptionParser::ParseError, ArgumentError, JSON::ParserError, SystemCallError => e
  warn e.message
  exit 2
end
