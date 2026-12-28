#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/rspec_hierarchy_request_extract"

exit RailsFormal::RspecHierarchyRequestExtract.cli(ARGV)
