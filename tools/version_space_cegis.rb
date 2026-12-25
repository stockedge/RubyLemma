#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/version_space_cegis"

options = {}
parser = OptionParser.new do |opts|
  opts.banner = "Usage: ruby tools/version_space_cegis.rb --allow-execution --spec INPUT.json --impl-file FILE --class NAME --method NAME [--rails-root APP]"
  opts.on("--allow-execution", "Execute the selected application method in an isolated Ruby subprocess") { options[:allow] = true }
  opts.on("--spec PATH", "JSON with expressions, observed rows, and optional allowed_domain/budget") { |value| options[:spec] = value }
  opts.on("--impl-file PATH", "Trusted Ruby implementation file used as the runtime oracle") { |value| options[:impl_file] = value }
  opts.on("--class NAME", "Ruby class containing the oracle method") { |value| options[:impl_class] = value }
  opts.on("--method NAME", "Boolean oracle method") { |value| options[:impl_method] = value }
  opts.on("--rails-root PATH", "Rails app root for real ActiveRecord witness checks") { |value| options[:rails_root] = value }
  opts.on("--max-rounds N", Integer, "Maximum witness executions (default 8)") { |value| options[:max_rounds] = value }
end

begin
  parser.parse!
  required = %i[allow spec impl_file impl_class impl_method]
  raise ArgumentError, parser.banner unless ARGV.empty? && required.all? { |key| options[key] }
  spec_path = File.realpath(options.fetch(:spec))
  impl_path = File.realpath(options.fetch(:impl_file))
  rails_root = File.realpath(options.fetch(:rails_root)) if options[:rails_root]
  report = RailsFormal::VersionSpaceCEGIS.run(
    spec: JSON.parse(File.read(spec_path, encoding: "utf-8")),
    impl_file: impl_path, impl_class: options.fetch(:impl_class), impl_method: options.fetch(:impl_method),
    max_rounds: options.fetch(:max_rounds, 8), rails_root: rails_root
  ).merge("input_spec_path" => spec_path)
  puts JSON.pretty_generate(report)
  exit(report.fetch("converged") ? 0 : 1)
rescue OptionParser::ParseError, ArgumentError, JSON::ParserError, SystemCallError => error
  warn "version_space_cegis: #{error.class}: #{error.message}"
  exit 2
end
