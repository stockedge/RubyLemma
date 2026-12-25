#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/evd18_runner"

module Evd18RunnerCLI
  R = RailsFormal::Evd18Runner

  module_function

  def run(argv)
    opts = { cwd: Dir.pwd, log_dir: nil, output: nil, plan: nil, artifact: nil, expected_sha: nil }
    parser = OptionParser.new do |o|
      o.banner = "Usage: evd18_runner.rb (run|verify) [--plan PATH] [--artifact PATH] [--cwd DIR] [--log-dir DIR] [--output PATH] [--expected-sha SHA]"
      o.on("--plan PATH") { |v| opts[:plan] = v }
      o.on("--artifact PATH") { |v| opts[:artifact] = v }
      o.on("--cwd DIR") { |v| opts[:cwd] = v }
      o.on("--log-dir DIR") { |v| opts[:log_dir] = v }
      o.on("--output PATH") { |v| opts[:output] = v }
      o.on("--expected-sha SHA") { |v| opts[:expected_sha] = v }
      o.on("-h", "--help") { puts o; return 0 }
    end
    parser.parse!(argv)
    mode = argv.shift
    raise OptionParser::MissingArgument, "mode (run|verify) required" unless mode

    case mode
    when "run"
      raise OptionParser::MissingArgument, "--plan and --log-dir required" unless opts[:plan] && opts[:log_dir]

      plan = JSON.parse(File.read(opts[:plan], encoding: "utf-8"))
      result = R.execute_plan(plan, cwd: opts[:cwd], log_dir: opts[:log_dir])
      text = "#{JSON.pretty_generate(result)}\n"
      opts[:output] ? File.write(opts[:output], text, encoding: "utf-8") : puts(text)
      %w[verified verified_tests_only_unmet_external_requirements].include?(result["status"]) ? 0 : 1
    when "verify"
      raise OptionParser::MissingArgument, "--artifact and --log-dir required" unless opts[:artifact] && opts[:log_dir]

      artifact = JSON.parse(File.read(opts[:artifact], encoding: "utf-8"))
      res = R.verify_runner_artifact(artifact, log_dir: opts[:log_dir], expected_target_sha: opts[:expected_sha])
      puts "#{JSON.pretty_generate(res)}\n"
      res["valid"] ? 0 : 1
    else
      raise OptionParser::InvalidArgument, "unknown mode #{mode.inspect}"
    end
  rescue OptionParser::ParseError => e
    warn "evd18_runner: #{e.message}"
    2
  end
end

exit Evd18RunnerCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
