#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/rspec_factory_stub_assumptions"

exit RailsFormal::RspecFactoryStubAssumptions.cli(ARGV)
