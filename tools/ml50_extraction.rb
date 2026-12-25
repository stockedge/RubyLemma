# frozen_string_literal: true

require "fileutils"
require "json"
require "optparse"
require_relative "../lib/ml50/extraction"

options = { root: Dir.pwd }
command = ARGV.shift
OptionParser.new do |parser|
  parser.banner = <<~USAGE
    Usage: ruby tools/ml50_extraction.rb COMMAND [options]

    Commands:
      inventory   Print the independent source/dependency inventory.
      extract     Extract business-rule candidates for every detected app.
      validate    Independently re-walk sources and validate an extraction manifest.
      dependencies Audit dependency digests bound by a manifest.
  USAGE
  parser.on("--root PATH", "Repository root (default: current directory)") { |value| options[:root] = File.expand_path(value) }
  parser.on("--framework NAME", "Restrict to one supported framework") { |value| options[:frameworks] ||= []; options[:frameworks] << value }
  parser.on("--manifest PATH", "Extraction manifest for validate/dependencies") { |value| options[:manifest] = File.expand_path(value) }
  parser.on("--output PATH", "Write JSON to PATH instead of stdout") { |value| options[:output] = File.expand_path(value) }
  parser.on("--generated-at TIME", "ISO 8601 timestamp for a reproducible manifest") { |value| options[:generated_at] = value }
  parser.on("--commit SHA", "Commit recorded in the manifest") { |value| options[:commit] = value }
  parser.on("-h", "--help", "Show this help") { puts parser; exit 0 }
end.parse!

def emit(value, output)
  json = JSON.pretty_generate(value) + "\n"
  if output
    FileUtils.mkdir_p(File.dirname(output))
    File.write(output, json)
    puts output
  else
    puts json
  end
end

def read_json(path)
  JSON.parse(File.read(path, encoding: "bom|utf-8"))
end

begin
  case command
  when "inventory"
    adapters = ML50::Extraction.load_adapters
    apps = ML50::Extraction.discover_apps(root: options[:root], adapters: adapters,
                                          frameworks: options[:frameworks])
    inventory = ML50::Extraction.inventory(root: options[:root], apps: apps, adapters: adapters)
    emit({ "apps" => apps.map { |app| app.reject { |key, _value| key == "absolute_root" } },
           "inventory" => inventory }, options[:output])
  when "extract"
    manifest = ML50::Extraction.extract(
      root: options[:root], frameworks: options[:frameworks], adapters: nil,
      generated_at: options[:generated_at], commit: options[:commit]
    )
    emit(manifest, options[:output])
  when "validate"
    raise OptionParser::MissingArgument, "--manifest is required" unless options[:manifest]

    manifest = read_json(options[:manifest])
    report = ML50::Extraction.validate(manifest: manifest, root: options[:root])
    if options[:output]
      emit(report, options[:output])
    else
      emit(report, nil)
    end
    exit(report.fetch("ok") ? 0 : 3)
  when "dependencies"
    raise OptionParser::MissingArgument, "--manifest is required" unless options[:manifest]

    manifest = read_json(options[:manifest])
    audit = ML50::Extraction.dependency_audit(manifest: manifest, root: options[:root])
    emit(audit, options[:output])
    exit(audit.fetch("bound") ? 0 : 3)
  else
    warn "Unknown or missing command #{command.inspect}. Use --help."
    exit 2
  end
rescue OptionParser::ParseError, ML50::Extraction::Invalid, JSON::ParserError => error
  warn "ml50_extraction: #{error.message}"
  exit 2
end
