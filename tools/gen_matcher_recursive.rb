#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/gen_matcher_recursive"

exit RailsFormal::GenMatcherRecursive.run(ARGV)
