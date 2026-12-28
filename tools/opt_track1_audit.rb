#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/opt_track1_audit"

exit RailsFormal::OptTrack1Audit.cli(ARGV)
