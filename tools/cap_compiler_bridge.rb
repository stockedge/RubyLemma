#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/cap_compiler_bridge"

exit RailsFormal::CapCompilerBridge.cli(ARGV)
