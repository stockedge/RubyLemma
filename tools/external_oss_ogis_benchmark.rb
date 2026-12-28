#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/external_oss_ogis_benchmark"

exit RailsFormal::ExternalOssOgisBenchmark.cli(ARGV)
