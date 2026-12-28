#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/track_ac_audit"

exit RailsFormal::TrackAcAudit.cli(ARGV)
