#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/frontier_audit"

exit RailsFormal::FrontierAudit.cli(ARGV)
