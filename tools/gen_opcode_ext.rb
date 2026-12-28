#!/usr/bin/env ruby
# frozen_string_literal: true
require_relative "../lib/rails_formal/gen_opcode_ext"

exit RailsFormal::GenOpcodeExt.run(ARGV)
