# frozen_string_literal: true
require_relative "../lib/rails_formal/gen_audit"
exit RailsFormal::GenAudit.run(ARGV)
