#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/gen_matcher_mutual"

exit RailsFormal::GenMatcherMutual.run(ARGV)
