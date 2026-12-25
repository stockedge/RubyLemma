#!/usr/bin/env ruby
# frozen_string_literal: true

# Generates a reviewed, machine-readable ML50 SBOM seed. It only emits
# components declared in ml50/dependencies.json; it never guesses a license.
require "json"
require "optparse"
require "time"
require "fileutils"
require_relative "../lib/rails_formal/ml50_ci"

module GenerateML50SBOM
  ROOT = File.expand_path("..", __dir__)
  C = RailsFormal::ML50CI

  module_function

  # Rebuilds must be byte-identical by default. Use SOURCE_DATE_EPOCH when a
  # build system supplies it; otherwise pin to the reviewed declaration date.
  def reproducible_timestamp(source)
    epoch = ENV["SOURCE_DATE_EPOCH"]
    return Time.at(Integer(epoch)).utc.iso8601 if epoch && !epoch.empty?

    reviewed = source["reviewed_at"].to_s
    return "#{reviewed}T00:00:00Z" if reviewed.match?(/\A\d{4}-\d{2}-\d{2}\z/)

    "1970-01-01T00:00:00Z"
  rescue ArgumentError
    "1970-01-01T00:00:00Z"
  end

  def run(argv)
    options = {
      root: ROOT,
      dependencies: File.join(ROOT, "ml50/dependencies.json"),
      output: nil
    }
    OptionParser.new do |parser|
      parser.banner = "Usage: scripts/generate_ml50_sbom.rb [--root PATH] [--dependencies PATH] [--output PATH]"
      parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
      parser.on("--dependencies PATH") { |value| options[:dependencies] = File.expand_path(value) }
      parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
      parser.on("--locked", "Generate the repository SPDX 2.3 inventory") { options[:locked] = true }
    end.parse!(argv)

    if options[:locked]
      unless options[:root] == ROOT && options[:dependencies] == File.join(ROOT, "ml50/dependencies.json")
        raise ArgumentError, "locked mode requires the repository inventory sources"
      end
      document = RailsFormal::ML50Inventory.spdx
      return write(document, options, document.fetch("packages").size)
    end
    source = JSON.parse(File.read(options.fetch(:dependencies), encoding: "utf-8"))
    components = source.fetch("components")
    raise ArgumentError, "dependencies components must be a nonempty array" unless
      components.is_a?(Array) && !components.empty?

    normalized = components.map do |component|
      name = component["name"].to_s
      version = component["version"].to_s
      licenses = Array(component["license"]).map(&:to_s).reject(&:empty?)
      raise ArgumentError, "component needs name, version, and license" if
        name.empty? || version.empty? || licenses.empty?

      { "name" => name, "version" => version, "license" => licenses,
        "scope" => component["scope"], "role" => component["role"] }
    end
    document = {
      "schema_version" => 1,
      "kind" => "rails_formal_ml50_sbom",
      "format" => "spdx-json",
      "generated_at" => reproducible_timestamp(source),
      "source" => options.fetch(:dependencies).sub("#{File.expand_path(options[:root])}/", ""),
      "scope" => source["scope"] || "declared",
      "components" => normalized,
      "limitations" => [
        "This seed inventories reviewed toolchain declarations; language dependencies and lockfile components must be added before release."
      ]
    }
    write(document, options, normalized.length)
  rescue OptionParser::ParseError, JSON::ParserError, KeyError, ArgumentError, RuntimeError, SystemCallError => error
    warn "generate_ml50_sbom: #{error.message}"
    2
  end

  def write(document, options, count)
    if options[:output]
      FileUtils.mkdir_p(File.dirname(options[:output]))
      File.binwrite(options[:output], JSON.pretty_generate(document) + "\n")
      warn "ML50 SBOM: wrote #{count} components to #{options[:output]}"
    else
      puts JSON.pretty_generate(document)
    end
    0
  end
end

exit GenerateML50SBOM.run(ARGV) if $PROGRAM_NAME == __FILE__
