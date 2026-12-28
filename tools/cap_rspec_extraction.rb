#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/cap_rspec_extraction"

exit RailsFormal::CapRspecExtraction.run(ARGV)
