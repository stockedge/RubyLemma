#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/gap_37_model_check_soundness"

module Gap37CLI
  V = RailsFormal::Gap37ModelCheckSoundness

  module_function

  def run(argv)
    options = { output: nil }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: gap_37_model_check_soundness.rb (verify|soundness|counterexamples|fairness) [--output PATH]"
      opts.on("--output PATH") { |v| options[:output] = v }
      opts.on("-h", "--help") { puts opts; return 0 }
    end
    parser.parse!(argv)
    mode = argv.shift
    raise OptionParser::MissingArgument, "mode is required" unless mode

    result = case mode
             when "verify" then V.verify
             when "soundness" then V.soundness_suite
             when "counterexamples" then V.counterexample_classification_suite
             when "fairness" then V.fairness_suite
             else raise OptionParser::InvalidArgument, "unknown mode #{mode.inspect}"
             end
    text = "#{JSON.pretty_generate(result)}\n"
    if options[:output]
      File.write(options[:output], text, encoding: "utf-8")
    else
      puts text
    end
    %w[verified passed ok].include?(result["status"].to_s) ? 0 : 1
  rescue OptionParser::ParseError => e
    warn "gap_37: #{e.message}"
    2
  end
end

exit Gap37CLI.run(ARGV) if $PROGRAM_NAME == __FILE__
