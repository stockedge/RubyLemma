# frozen_string_literal: true
require "digest"
require "prism"
require_relative "gen_trim_examples"

module RailsFormal
  # Compare with a fresh parse of the complete file set, without executing Ruby.
  # A match establishes reproducible extraction only, not semantic preservation.
  module GenTrimReplay
    module_function

    def check(root, scan)
      root = File.realpath(root)
      files = scan.units.select { |unit| unit["origin"] == "file" }
      paths = Dir.glob("**/*.rb", base: root).sort.select do |rel|
        next false if rel.match?(%r{\A(?:vendor|tmp|node_modules|log|coverage)/})
        path = File.join(root, rel)
        File.file?(path) && File.realpath(path).start_with?(root + "/")
      end
      return unknown("source_set_changed") unless paths == files.map { |unit| unit.fetch("path") }

      index = GenTrimExamples::Index.new
      files.each do |unit|
        rel = unit.fetch("path")
        bytes = File.binread(File.join(root, rel))
        sha = Digest::SHA256.hexdigest(bytes)
        return unknown("source_changed") unless sha == unit.fetch("sha256")
        parsed = Prism.parse(bytes)
        return unknown("parse_failed") unless parsed.success?
        index.add(parsed.value, rel, sha)
      end
      rows = index.snapshot
      return unknown("row_mismatch") unless rows.eql?(scan.trim_snapshot)
      return unknown("no_examples") if rows.empty?
      {"status"=>"matched", "files"=>files.size, "examples"=>rows.values.sum(&:size)}
    rescue SystemCallError, ArgumentError, KeyError, TypeError, SystemStackError
      unknown("replay_failed")
    end

    def unknown(reason)
      {"status"=>"unknown", "reason"=>reason}
    end
  end
end
