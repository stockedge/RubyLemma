#!/usr/bin/env ruby
# frozen_string_literal: true
require "json"
require_relative "../lib/rails_formal/gen_nested_assign"

app = ARGV.first == "--matcher-app"
checker = RailsFormal::GenNestedAssign
if app
  require_relative "../lib/rails_formal/gen_nested_matcher_app"
  ARGV.shift
  checker = RailsFormal::GenNestedMatcherApp
elsif ARGV.first == "--matcher"
  require_relative "../lib/rails_formal/gen_nested_matcher"
  ARGV.shift
  checker = RailsFormal::GenNestedMatcher
end
runtime = app && ARGV.first == "--runtime"
ARGV.shift if runtime
infer = runtime && ARGV.first == "--infer"
ARGV.shift if infer
infer_models = app && !infer && ARGV.first == "--infer-models"
ARGV.shift if infer_models
expectations = (infer || infer_models) && ARGV.first == "--expectations"
ARGV.shift if expectations
abort "usage: ruby tools/gen_nested_assign.rb [--matcher|--matcher-app [--runtime [--infer] | [--runtime] --infer-models] [--expectations]] SOURCE_OR_ROOT NEW_OUTPUT_DIR" unless ARGV.size == 2
source, dir = ARGV
abort "expected directory" if app && !File.directory?(source)
input = app ? source : File.binread(source)
Dir.mkdir(dir)
report = app ? checker.check(input, dir, runtime: runtime, infer: infer, infer_models: infer_models, expectations: expectations) : checker.check(input, dir)
json = JSON.pretty_generate(report)
File.binwrite(File.join(dir, "report.json"), json + "\n")
puts json
exit(report["status"] == "proved" ? 0 : 1)
