#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/ogis_llm_subsumption"

exit RailsFormal::OgisLlmSubsumption.cli(ARGV)
