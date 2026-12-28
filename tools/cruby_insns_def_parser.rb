#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/cruby_insns_def_parser"

exit RailsFormal::CrubyInsnsDefParser.run_cli(ARGV)
