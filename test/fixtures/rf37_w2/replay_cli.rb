#!/usr/bin/env ruby
# frozen_string_literal: true

# Independent subprocess replay oracle for RF37.W2 neutral fixtures.
# Usage: ruby replay_cli.rb CANDIDATE.json
require "json"
require_relative "app_oracle"

path = ARGV.fetch(0)
document = JSON.parse(File.read(path, encoding: "utf-8"))
result = RF37AppOracle.replay(
  scenario: document.fetch("scenario"),
  mode: document.fetch("mode", "buggy"),
  actions: document.fetch("actions"),
  values: document.fetch("values")
)
puts JSON.generate(result)
