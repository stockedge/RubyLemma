#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/gap_191_native_identity"

# Issue #191 appended GAP.191 CLI: real process native extension identity
# observation, lock generation, loaded-binary identity verification, and
# explicit native TCB boundary reporting.
module Gap191NativeIdentityCLI
  V = RailsFormal::Gap191NativeIdentity
  ROOT = File.expand_path("..", __dir__)

  module_function

  def usage
    <<~USAGE
      Usage:
        gap_191_native_identity.rb probe --feature NAME [--feature NAME ...] [--output PATH]
                                         [--timeout SECONDS]
        gap_191_native_identity.rb lock [--feature NAME ...] [--observation PATH]
                                        [--output PATH] [--timeout SECONDS]
        gap_191_native_identity.rb verify --lock PATH [--feature NAME ...]
                                          [--observation PATH] [--output PATH]
                                          [--timeout SECONDS]
        gap_191_native_identity.rb tcb [--observation PATH] [--output PATH]
    USAGE
  end

  def emit(report, options)
    text = "#{JSON.pretty_generate(report)}\n"
    if options[:output]
      File.write(File.expand_path(options.fetch(:output)), text, encoding: "utf-8")
    else
      STDOUT.write(text)
    end
  end

  def dispatch(mode, options)
    case mode
    when "probe"
      observation = V.probe_process(
        features: options[:features],
        root: ROOT,
        timeout: options.fetch(:timeout, 60)
      )
      [observation, 0]
    when "lock"
      observation = if options[:observation]
                      V.load_json_file(options.fetch(:observation), "observation")
                    else
                      V.probe_process(
                        features: options[:features],
                        root: ROOT,
                        timeout: options.fetch(:timeout, 60)
                      )
                    end
      lock = V.lock_from_observation(observation)
      [lock, lock["status"] == "locked" ? 0 : 1]
    when "verify"
      raise OptionParser::MissingArgument, "--lock PATH is required for verify" unless options[:lock]

      lock = V.load_json_file(options.fetch(:lock), "lock")
      if options[:observation]
        observation = V.load_json_file(options.fetch(:observation), "observation")
        report = V.verify_observation(observation: observation, lock: lock)
      else
        features = options[:features]
        if features.empty? && lock.is_a?(Hash) && lock.dig("scope", "allowed_features").is_a?(Array)
          features = lock.dig("scope", "allowed_features")
        end
        report = V.verify_process(
          features: features,
          lock: lock,
          root: ROOT,
          timeout: options.fetch(:timeout, 60)
        )
      end
      [report, report["status"] == "verified" && report["accepted"] == true ? 0 : 1]
    when "tcb"
      observation = if options[:observation]
                      V.load_json_file(options.fetch(:observation), "observation")
                    else
                      V.probe_process(
                        features: options[:features],
                        root: ROOT,
                        timeout: options.fetch(:timeout, 60)
                      )
                    end
      [V.tcb_boundary(observation: observation), 0]
    else
      raise OptionParser::InvalidArgument, "unknown mode #{mode.inspect}"
    end
  end

  def run(argv)
    args = argv.dup
    if args.include?("-h") || args.include?("--help")
      puts usage
      return 0
    end

    options = { features: [], timeout: 60 }
    parser = OptionParser.new do |opts|
      opts.banner = usage
      opts.on("--feature NAME", "Require a Ruby feature in the probed process") do |value|
        options[:features] << value
      end
      opts.on("--observation PATH", "Read a previously captured observation JSON") do |value|
        options[:observation] = value
      end
      opts.on("--lock PATH", "Read a native identity lock JSON") do |value|
        options[:lock] = value
      end
      opts.on("--output PATH", "Write JSON report to PATH") do |value|
        options[:output] = value
      end
      opts.on("--timeout SECONDS", Integer, "Probe timeout seconds") do |value|
        options[:timeout] = value
      end
      opts.on("-h", "--help") { puts usage }
    end
    parser.parse!(args)
    mode = args.shift
    raise OptionParser::MissingArgument, "mode (probe|lock|verify|tcb) is required" unless mode
    unless args.empty?
      raise OptionParser::InvalidArgument, "unexpected arguments: #{args.join(' ')}"
    end

    report, exit_code = dispatch(mode, options)
    emit(report, options)
    exit_code
  rescue OptionParser::ParseError => error
    warn "gap_191_native_identity: #{error.message}"
    2
  rescue V::MissingFile, V::InvalidInput => error
    warn "gap_191_native_identity: #{error.message}"
    2
  end
end

exit Gap191NativeIdentityCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
