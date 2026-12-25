#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require_relative "../lib/rails_formal/gem_closure_classifier"

app_root = ARGV[0] || File.expand_path("../rails_example", __dir__)
report = RailsFormal::GemClosureClassifier.analyze(app_root: app_root)
puts JSON.pretty_generate(report)
