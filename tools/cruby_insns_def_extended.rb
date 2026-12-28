#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/cruby_insns_def_extended"

exit RailsFormal::CrubyInsnsDefExtended.run_cli(ARGV)
