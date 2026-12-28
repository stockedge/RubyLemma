#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/spec_to_pbt_and_stale_sync"

exit RailsFormal::SpecToPbtAndStaleSync.cli(ARGV)
