#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/zenn_rust_complete_audit"

exit RailsFormal::ZennRustCompleteAudit.cli(ARGV)
