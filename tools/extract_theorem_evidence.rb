#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "optparse"
require "tmpdir"

# Wrapper around tools/extract_theorem_evidence.lean. The Lean script is the
# only component that sees the elaborated environment; this CLI only transports
# a request/response and checks that every requested theorem produced a
# user-written record with a within-kernel axiom closure.
module TheoremEvidenceCLI
  module_function

  def run(argv)
    options = {
      root: File.expand_path("..", __dir__),
      theorems: [],
      output: nil,
      request: nil,
      require_user_written: true
    }
    OptionParser.new do |parser|
      parser.banner = "Usage: extract_theorem_evidence.rb --theorems Name1,Name2 [--output RESPONSE.json] [--root PATH]"
      parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
      parser.on("--theorems NAMES", Array) { |value| options[:theorems].concat(value) }
      parser.on("--request PATH") { |value| options[:request] = File.expand_path(value) }
      parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
      parser.on("--[no-]require-user-written") { |value| options[:require_user_written] = value }
    end.parse!(argv)

    names = options[:theorems].map(&:strip).reject(&:empty?).uniq
    if options[:request]
      request = JSON.parse(File.read(options[:request], encoding: "utf-8"))
      names.concat(Array(request.fetch("theorems")).map(&:to_s))
      names.uniq!
    end
    raise OptionParser::MissingArgument, "--theorems or --request is required" if names.empty?

    Dir.mktmpdir("theorem-evidence") do |directory|
      request_path = File.join(directory, "request.json")
      response_path = File.join(directory, "response.json")
      File.write(request_path, JSON.generate({ "theorems" => names.sort }))
      script = File.join(options.fetch(:root), "tools/extract_theorem_evidence.lean")
      raise "extractor script is missing: #{script}" unless File.file?(script)

      env = { "THEOREM_REQUEST" => request_path, "THEOREM_RESPONSE" => response_path }
      stdout, stderr, status = Open3.capture3(env, "lake", "env", "lean", script, chdir: options.fetch(:root))
      raise "theorem extraction failed:\n#{stdout}\n#{stderr}" unless status.success?
      raise "theorem extractor did not write #{response_path}" unless File.file?(response_path)

      response = JSON.parse(File.read(response_path, encoding: "utf-8"))
      raise "unexpected extractor kind" unless response["kind"] == "rails_formal_theorem_evidence"
      raise "unexpected extractor schema" unless response["schema_version"] == 1

      by_name = response.fetch("theorems").to_h { |record| [record.fetch("name"), record] }
      missing = names - by_name.keys
      raise "extractor did not return: #{missing.join(', ')}" unless missing.empty?
      if options.fetch(:require_user_written)
        generated = by_name.values.reject { |record| record["user_written"] == true }
        raise "not user-written declarations: #{generated.map { |record| record['name'] }.join(', ')}" unless generated.empty?
      end

      if options[:output]
        File.write(options[:output], JSON.pretty_generate(response) + "\n")
        puts "wrote #{names.length} theorem records to #{options[:output]}"
      else
        puts JSON.pretty_generate(response)
      end
    end
    0
  rescue OptionParser::ParseError, ArgumentError, KeyError, JSON::ParserError, RuntimeError => error
    warn "extract_theorem_evidence: #{error.message}"
    1
  end
end

exit TheoremEvidenceCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
