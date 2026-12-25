#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/ml50/sdk"

exit ML50::SDK::CLI.new(ARGV, root: File.expand_path("..", __dir__)).run
