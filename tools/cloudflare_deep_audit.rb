#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/cloudflare_deep_audit"

exit RailsFormal::CloudflareDeepAudit.cli(ARGV)
