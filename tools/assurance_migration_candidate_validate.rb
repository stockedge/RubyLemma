#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require_relative "../lib/rails_formal/assurance_sync"
require_relative "../lib/rails_formal/assurance_migration_candidate_validation"

if $PROGRAM_NAME == __FILE__
  begin
    unless ARGV.length == 2
      raise ArgumentError, "Usage: ruby tools/assurance_migration_candidate_validate.rb DRAFT.json SNAPSHOT.json"
    end

    draft = RailsFormal::AssuranceSync.catalog_file(ARGV.fetch(0))
    snapshot = RailsFormal::AssuranceSync.catalog_file(ARGV.fetch(1))
    report = RailsFormal::AssuranceMigrationCandidateValidation.validate!(draft, snapshot)
    puts JSON.pretty_generate(report)
    exit 1 unless report.dig("after", "blocker_count").zero?
  rescue ArgumentError, KeyError, SystemCallError, JSON::ParserError,
         RailsFormal::AssuranceSync::InvalidSnapshot => error
    warn "migration candidate validation: #{error.message}"
    exit 2
  end
end
