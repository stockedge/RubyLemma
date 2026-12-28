#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/rust_deep_verification"

exit(RailsFormal::RustDeepVerification.cli(ARGV))
