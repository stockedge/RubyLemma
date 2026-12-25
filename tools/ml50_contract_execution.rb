# frozen_string_literal: true

require_relative "../lib/rails_formal/ml50_execution"

abort "usage: ruby tools/ml50_contract_execution.rb LANGUAGE" unless ARGV.size == 1
STDOUT.binmode
print RailsFormal::ML50Execution.capture(ARGV.first)
