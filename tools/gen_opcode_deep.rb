#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/gen_opcode_deep"

exit RailsFormal::GenOpcodeDeep.run(ARGV)
