#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/open_world_audit"

exit RailsFormal::OpenWorldAudit.cli(ARGV)
