#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/cap_rails_replay"

exit RailsFormal::CapRailsReplay.run(ARGV)
