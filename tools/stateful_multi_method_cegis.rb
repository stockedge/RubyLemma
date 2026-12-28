#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/stateful_multi_method_cegis"

exit RailsFormal::StatefulMultiMethodCegis.cli(ARGV)
