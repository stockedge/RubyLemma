#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/evd18_consistency"

module Evd18ConsistencyCLI
  C = RailsFormal::Evd18Consistency

  module_function

  def run(argv)
    opts = { input: nil, repo_root: nil, log_dir: nil, expected_sha: nil, require_review: false }
    parser = OptionParser.new do |o|
      o.banner = "Usage: evd18_consistency.rb (inspect|fixed-negatives) [--input PATH] [--repo-root DIR] [--log-dir DIR] [--expected-sha SHA] [--require-review]"
      o.on("--input PATH") { |v| opts[:input] = v }
      o.on("--repo-root DIR") { |v| opts[:repo_root] = v }
      o.on("--log-dir DIR") { |v| opts[:log_dir] = v }
      o.on("--expected-sha SHA") { |v| opts[:expected_sha] = v }
      o.on("--require-review") { opts[:require_review] = true }
      o.on("-h", "--help") { puts o; return 0 }
    end
    parser.parse!(argv)
    mode = argv.shift
    raise OptionParser::MissingArgument, "mode (inspect|fixed-negatives) required" unless mode

    case mode
    when "inspect"
      raise OptionParser::MissingArgument, "--input required" unless opts[:input]

      ev = JSON.parse(File.read(opts[:input], encoding: "utf-8"))
      res = C.inspect_evidence(ev, repo_root: opts[:repo_root], log_dir: opts[:log_dir],
                                   expected_target_sha: opts[:expected_sha],
                                   require_independent_review: opts[:require_review])
      puts "#{JSON.pretty_generate(res)}\n"
      res["status"] == "verified" ? 0 : 1
    when "fixed-negatives"
      res = C.verify_fixed_negatives
      puts "#{JSON.pretty_generate(res)}\n"
      res["all_rejected"] ? 0 : 1
    else
      raise OptionParser::InvalidArgument, "unknown mode #{mode.inspect}"
    end
  rescue OptionParser::ParseError => e
    warn "evd18_consistency: #{e.message}"
    2
  end
end

exit Evd18ConsistencyCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
