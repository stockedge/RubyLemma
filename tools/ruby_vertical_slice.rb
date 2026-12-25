#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require_relative "../lib/rails_formal/ruby_vertical_slice"

root = File.expand_path("..", __dir__)
report = RailsFormal::RubyVerticalSlice.verify(repo_root: root)
puts JSON.pretty_generate(report)
exit(report["status"] == "failed" ? 1 : 0)
