#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/all_a_tracks_audit"

exit RailsFormal::AllATracksAudit.cli(ARGV)
