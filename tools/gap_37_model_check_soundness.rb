#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/gap_37_model_check_soundness"

# Issue #37 (GAP.37.1 / GAP.37.2) CLI for finite model-check reduction
# soundness, spurious/real counterexample classification, and weak/strong
# fairness liveness checks with unfair-schedule separation.
module Gap37ModelCheckSoundnessCLI
  V = RailsFormal::Gap37ModelCheckSoundness

  module_function

  def usage(parser)
    parser.banner = <<~USAGE
      Usage:
        gap_37_model_check_soundness.rb soundness [--output PATH]
        gap_37_model_check_soundness.rb counterexample [--output PATH]
        gap_37_model_check_soundness.rb fairness [--output PATH]
        gap_37_model_check_soundness.rb explore [--model NAME] [--max-depth N] [--output PATH]
        gap_37_model_check_soundness.rb liveness [--model NAME] [--fairness MODE] [--output PATH]
        gap_37_model_check_soundness.rb verify [--seed N] [--output PATH]
        gap_37_model_check_soundness.rb --help
      Models: double_approval, single_approval_concrete, single_approval_abstract,
              non_commutative, continuous_starvation, intermittent_starvation
      Fairness modes: #{RailsFormal::Gap37ModelCheckSoundness::FAIRNESS_MODES.join(', ')}
    USAGE
  end

  def model_by_name(name)
    case name.to_s
    when "double_approval" then V.double_approval_model
    when "single_approval_concrete" then V.single_approval_concrete_model
    when "single_approval_abstract" then V.single_approval_abstract_model
    when "non_commutative" then V.non_commutative_update_model
    when "continuous_starvation" then V.continuous_starvation_model
    when "intermittent_starvation" then V.intermittent_starvation_model
    else raise OptionParser::InvalidArgument, "unknown model #{name.inspect}"
    end
  end

  def positive_integer!(value, name)
    unless value.is_a?(Integer) && value.positive?
      raise OptionParser::InvalidArgument, "#{name} must be a positive integer"
    end

    value
  end

  def run(argv)
    options = { seed: V::DEFAULT_SEED }
    parser = OptionParser.new do |opts|
      usage(opts)
      opts.on("--model NAME", String) { |value| options[:model] = value }
      opts.on("--max-depth N", Integer) do |value|
        options[:max_depth] = positive_integer!(value, "--max-depth")
      end
      opts.on("--fairness MODE", String) { |value| options[:fairness] = value }
      opts.on("--seed N", Integer) { |value| options[:seed] = value }
      opts.on("--output PATH", String) { |value| options[:output] = value }
      opts.on("-h", "--help") do
        puts opts
        return 0
      end
    end
    parser.parse!(argv)
    mode = argv.shift
    unless mode
      raise OptionParser::MissingArgument,
            "mode (soundness|counterexample|fairness|explore|liveness|verify) is required"
    end
    raise OptionParser::InvalidArgument, "unexpected argument #{argv.first.inspect}" unless argv.empty?

    if options[:model] && !%w[explore liveness].include?(mode)
      raise OptionParser::InvalidArgument, "--model is only valid with explore or liveness"
    end
    if options[:max_depth] && mode != "explore"
      raise OptionParser::InvalidArgument, "--max-depth is only valid with explore"
    end
    if options[:fairness] && mode != "liveness"
      raise OptionParser::InvalidArgument, "--fairness is only valid with liveness"
    end
    if options[:fairness] && !V::FAIRNESS_MODES.include?(options[:fairness])
      raise OptionParser::InvalidArgument,
            "unknown fairness mode #{options[:fairness].inspect}; expected #{V::FAIRNESS_MODES.join(', ')}"
    end

    result = dispatch(mode, options)
    text = "#{JSON.pretty_generate(result)}\n"
    if options[:output]
      File.write(options.fetch(:output), text, encoding: "utf-8")
    else
      puts text
    end
    status = result["status"].to_s
    %w[rejected unsound_rejected failed error].include?(status) ? 1 : 0
  rescue OptionParser::ParseError => error
    warn "gap_37_model_check_soundness: #{error.message}"
    2
  rescue ArgumentError => error
    warn "gap_37_model_check_soundness: invalid argument: #{error.message}"
    2
  end

  def dispatch(mode, options)
    case mode
    when "soundness"
      V.soundness_suite
    when "counterexample"
      V.counterexample_classification_suite
    when "fairness"
      V.fairness_suite
    when "explore"
      model = model_by_name(options.fetch(:model, "double_approval"))
      V.explore_model(model, max_depth: options[:max_depth])
    when "liveness"
      model = model_by_name(options.fetch(:model, "intermittent_starvation"))
      V.check_liveness(model, fairness: options.fetch(:fairness, "none"))
    when "verify"
      V.verify(seed: options.fetch(:seed))
    else
      raise OptionParser::InvalidArgument, "unknown mode #{mode.inspect}"
    end
  end
end

exit Gap37ModelCheckSoundnessCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
