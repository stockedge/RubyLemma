#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/opt_track2_audit"

exit RailsFormal::OptTrack2Audit.cli(ARGV)
