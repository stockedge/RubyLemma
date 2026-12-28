#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/extended_domain_ambiguity"

exit RailsFormal::ExtendedDomainAmbiguity.cli(ARGV)
