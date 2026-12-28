#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/compiler_higher_order_poly"

exit RailsFormal::CompilerHigherOrderPoly.cli(ARGV)
