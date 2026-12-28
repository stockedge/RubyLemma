#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/multi_target_emitter"

exit RailsFormal::MultiTargetEmitter.cli(ARGV)
