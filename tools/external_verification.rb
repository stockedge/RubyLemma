#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/external_verification"

# USAP-18 / AXON.179.A1 CLI for the external verification inventory,
# certificate checks, TCB closure, and upstream metadata invalidation.
module ExternalVerificationCLI
  EV = RailsFormal::ExternalVerification

  module_function

  def usage(parser)
    parser.banner = <<~USAGE
      Usage:
        external_verification.rb inventory [--z3-bin PATH] [--output PATH]
        external_verification.rb verify --certificate PATH --proposition TEXT_OR_JSON [--artifact-sha SHA] [--optional] [--z3-bin PATH] [--output PATH]
        external_verification.rb closure --document PATH [--output PATH]
        external_verification.rb model --path PATH [--output PATH]
        external_verification.rb invalidate --model PATH --node ID --field FIELD --value JSON [--output PATH]
    USAGE
  end

  def parse_json_or_text(text)
    JSON.parse(text)
  rescue JSON::ParserError
    text
  end

  def load_json(path)
    JSON.parse(File.read(path, encoding: "utf-8"))
  end

  def run(argv)
    options = {}
    parser = OptionParser.new do |opts|
      usage(opts)
      opts.on("--certificate PATH") { |value| options[:certificate] = value }
      opts.on("--proposition TEXT_OR_JSON") { |value| options[:proposition] = value }
      opts.on("--artifact-sha SHA") { |value| options[:artifact_sha] = value }
      opts.on("--optional", "Allow an absent certificate as explicit external trust (never proof)") do
        options[:required] = false
      end
      opts.on("--z3-bin PATH") { |value| options[:z3_bin] = value }
      opts.on("--document PATH") { |value| options[:document] = value }
      opts.on("--path PATH") { |value| options[:path] = value }
      opts.on("--model PATH") { |value| options[:model] = value }
      opts.on("--node ID") { |value| options[:node] = value }
      opts.on("--field FIELD") { |value| options[:field] = value }
      opts.on("--value JSON") { |value| options[:value] = value }
      opts.on("--output PATH") { |value| options[:output] = value }
      opts.on("-h", "--help") do
        puts opts
        return 0
      end
    end
    parser.parse!(argv)
    mode = argv.shift
    raise OptionParser::MissingArgument, "mode (inventory|verify|closure|model|invalidate) is required" unless mode

    result = dispatch(mode, options)
    text = JSON.pretty_generate(result) + "\n"
    if options[:output]
      File.write(options.fetch(:output), text, encoding: "utf-8")
    else
      puts text
    end
    success?(mode, result) ? 0 : 1
  rescue OptionParser::ParseError, Errno::ENOENT, JSON::ParserError,
         EV::CheckError => error
    warn "external_verification: #{error.message}"
    2
  end

  def dispatch(mode, options)
    case mode
    when "inventory"
      EV.inventory(z3_bin: options[:z3_bin])
    when "verify"
      raise OptionParser::MissingArgument, "--proposition is required" unless options[:proposition]

      required = options.fetch(:required, true)
      certificate = if options[:certificate]
                      load_json(options.fetch(:certificate))
                    elsif required
                      raise OptionParser::MissingArgument, "--certificate is required"
                    end
      EV.verify_certificate(
        certificate,
        expected_proposition: parse_json_or_text(options.fetch(:proposition)),
        expected_artifact_sha256: options[:artifact_sha],
        required: required,
        z3_bin: options[:z3_bin]
      )
    when "closure"
      raise OptionParser::MissingArgument, "--document is required" unless options[:document]

      document = load_json(options.fetch(:document))
      unless document.is_a?(Hash) && document["nodes"].is_a?(Array) &&
             document.keys.all? { |key| %w[schema_version kind nodes toolchain].include?(key) }
        raise EV::CheckError.new("invalid_schema", "closure document must contain nodes and optional toolchain")
      end
      EV.compute_tcb_report(document.fetch("nodes"), toolchain: document.fetch("toolchain", []))
    when "model"
      raise OptionParser::MissingArgument, "--path is required" unless options[:path]

      document = load_json(options.fetch(:path))
      EV.build_invalidation_model(document, toolchain: options[:toolchain] || [])
    when "invalidate"
      %i[model node field value].each do |key|
        raise OptionParser::MissingArgument, "--#{key} is required" unless options[key]
      end

      model = load_json(options.fetch(:model))
      value = parse_json_or_text(options.fetch(:value))
      EV.apply_upstream_change(
        model,
        node_id: options.fetch(:node),
        field: options.fetch(:field),
        value: value
      )
    else
      raise OptionParser::InvalidArgument, "unknown mode #{mode.inspect}"
    end
  end

  def success?(mode, result)
    case mode
    when "inventory" then result.fetch("kind") == EV::INVENTORY_KIND
    when "verify"
      %w[verified countermodel_recorded].include?(result.fetch("status"))
    when "closure" then result.fetch("status") == "closed"
    when "model" then result.fetch("kind") == EV::MODEL_KIND
    when "invalidate" then result.fetch("status") == "evaluated"
    else false
    end
  end
end

exit ExternalVerificationCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
