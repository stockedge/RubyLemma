#!/usr/bin/env ruby
# frozen_string_literal: true
require_relative "../lib/rails_formal/cap_status_audit"

exit RailsFormal::CapStatusAudit.cli(ARGV)
