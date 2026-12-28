#!/usr/bin/env ruby
# frozen_string_literal: true
require_relative "../lib/rails_formal/gen_five_pillars_audit"

exit RailsFormal::GenFivePillarsAudit.cli(ARGV)
