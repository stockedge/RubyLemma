#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/deep_verification_audit"

exit RailsFormal::DeepVerificationAudit.cli(ARGV)
