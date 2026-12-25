#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/gap_125_ruby_coverage"

# Issue #125 CLI: real Prism/Ripper AST checks for dynamic Ruby, RBS-vs-Ruby
# mismatches, exception/time deterministic boundaries, and denominator-complete
# neutral corpus coverage.
module Gap125RubyCoverageCLI
  V = RailsFormal::Gap125RubyCoverage
  ROOT = File.expand_path("..", __dir__)

  module_function

  def usage(parser)
    parser.banner = <<~USAGE
      Usage:
        gap_125_ruby_coverage.rb analyze --input PATH [--rbs PATH] [--output PATH]
        gap_125_ruby_coverage.rb check-rbs --ruby PATH --rbs PATH [--output PATH]
        gap_125_ruby_coverage.rb classify --input PATH [--output PATH]
        gap_125_ruby_coverage.rb coverage [--input PATH ...] [--output PATH]
    USAGE
  end

  def read_text(path, label)
    absolute = File.expand_path(path.to_s, ROOT)
    raise V::MissingFile, "missing_file: #{label} #{path}" unless File.file?(absolute)

    File.read(absolute, encoding: "utf-8")
  end

  def read_input_path(path)
    absolute = File.expand_path(path.to_s, ROOT)
    raise V::MissingFile, "missing_file: input #{path}" unless File.file?(absolute)

    [absolute, File.read(absolute, encoding: "utf-8")]
  end

  def collect_corpus(inputs)
    corpus = {}
    inputs.each do |input|
      absolute = File.expand_path(input.to_s, ROOT)
      raise V::MissingFile, "missing_file: corpus #{input}" unless File.exist?(absolute)

      paths = if File.directory?(absolute)
                Dir.glob(File.join(absolute, "**", "*.rb")).sort
              else
                [absolute]
              end
      raise V::InvalidInput, "no Ruby files found under #{input}" if paths.empty?

      paths.each do |path|
        path_slash = path.tr("\\", "/")
        root_prefix = "#{ROOT.tr('\\', '/')}/"
        display = path_slash.start_with?(root_prefix) ? path_slash.delete_prefix(root_prefix) : path_slash
        rbs_path = path.sub(/\.rb\z/, ".rbs")
        entry = { "source" => File.read(path, encoding: "utf-8") }
        if File.file?(rbs_path)
          entry["rbs"] = File.read(rbs_path, encoding: "utf-8")
          entry["rbs_path"] = display.sub(/\.rb\z/, ".rbs")
        end
        corpus[display] = entry
      end
    end
    corpus
  end

  def dispatch(mode, options)
    case mode
    when "analyze"
      input = options[:ruby] || options[:inputs].first
      raise OptionParser::MissingArgument, "--input PATH is required for analyze" unless input

      _absolute, source = read_input_path(input)
      rbs = options[:rbs] ? read_text(options[:rbs], "rbs") : nil
      V.analyze_source(
        source,
        path: V.normalize_rel(input),
        rbs: rbs,
        rbs_path: options[:rbs] ? V.normalize_rel(options[:rbs]) : nil
      )
    when "check-rbs"
      raise OptionParser::MissingArgument, "--ruby PATH is required for check-rbs" unless options[:ruby]
      raise OptionParser::MissingArgument, "--rbs PATH is required for check-rbs" unless options[:rbs]

      _absolute, source = read_input_path(options[:ruby])
      rbs = read_text(options[:rbs], "rbs")
      V.analyze_source(
        source,
        path: V.normalize_rel(options[:ruby]),
        rbs: rbs,
        rbs_path: V.normalize_rel(options[:rbs])
      )
    when "classify"
      input = options[:ruby] || options[:inputs].first
      raise OptionParser::MissingArgument, "--input PATH is required for classify" unless input

      _absolute, source = read_input_path(input)
      V.classify_boundaries(source, path: V.normalize_rel(input))
    when "coverage"
      if options[:inputs].empty?
        V.coverage
      else
        V.coverage(collect_corpus(options[:inputs]))
      end
    else
      raise OptionParser::InvalidArgument, "unknown mode #{mode.inspect}"
    end
  end

  def exit_code_for(mode, result)
    case mode
    when "analyze", "check-rbs"
      result["accepted"] == true ? 0 : 1
    when "classify"
      # Classification is an informational report; unsupported/rejected inputs
      # still return 1 so callers cannot treat them as accepted silently.
      result["accepted"] == true ? 0 : 1
    when "coverage"
      result["status"] == "measured" && result["denominator"].to_i.positive? ? 0 : 1
    else
      1
    end
  end

  def run(argv)
    options = { inputs: [] }
    parser = OptionParser.new do |opts|
      usage(opts)
      opts.on("--input PATH") { |value| options[:inputs] << value }
      opts.on("--corpus PATH") { |value| options[:inputs] << value }
      opts.on("--ruby PATH") { |value| options[:ruby] = value }
      opts.on("--rbs PATH") { |value| options[:rbs] = value }
      opts.on("--output PATH") { |value| options[:output] = value }
      opts.on("-h", "--help") do
        puts opts
        return 0
      end
    end
    parser.parse!(argv)
    mode = argv.shift
    raise OptionParser::MissingArgument, "mode (analyze|check-rbs|classify|coverage) is required" unless mode

    result = dispatch(mode, options)
    text = "#{JSON.pretty_generate(result)}\n"
    if options[:output]
      File.write(options.fetch(:output), text, encoding: "utf-8")
    else
      puts text
    end
    exit_code_for(mode, result)
  rescue OptionParser::ParseError => error
    warn "gap_125_ruby_coverage: #{error.message}"
    2
  rescue V::MissingFile, V::InvalidInput => error
    warn "gap_125_ruby_coverage: #{error.message}"
    2
  end
end

exit Gap125RubyCoverageCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
