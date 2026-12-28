#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "fileutils"
require_relative "../lib/rails_formal/deep_cruby_cvm_ext"

if ARGV.length != 2
  warn "usage: ruby tools/deep_cruby_cvm_ext.rb <scenario_json> <output_dir>"
  exit 2
end

scenario_path, output_dir = ARGV
unless File.file?(scenario_path)
  warn "scenario_json not found: #{scenario_path}"
  exit 2
end

begin
  spec = JSON.parse(File.read(scenario_path, encoding: "UTF-8"))
rescue JSON::ParserError, SystemCallError => error
  warn "invalid scenario_json: #{error.message}"
  exit 2
end

unless spec.is_a?(Hash) || spec.is_a?(String) || spec.is_a?(Array)
  warn "scenario_json must be an object, array, or scenario name string"
  exit 2
end

code =
  begin
    RailsFormal::DeepCrubyCVmExt.run_cli(ARGV)
  rescue StandardError => error
    warn "error: #{error.class}: #{error.message}"
    1
  end
exit(code)
