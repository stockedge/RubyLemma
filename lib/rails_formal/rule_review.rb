# frozen_string_literal: true

require_relative "gap_198_rule_completeness"

module RailsFormal
  module RuleReview
    module_function

    # Read only the specs sections. A lock entry is not evidence of a load.
    def lockfile(root, node)
      result = node.slice("path", "sha256").merge("status" => "unresolved", "gems" => [])
      return result unless node["status"] == "analyzed"

      path = File.join(root, node.fetch("path"))
      raise ArgumentError, "lockfile path changed" unless File.realpath(path) == path && File.file?(path)
      bytes = File.binread(path)
      raise ArgumentError, "lockfile content changed" unless Digest::SHA256.hexdigest(bytes) == node.fetch("sha256")

      section = nil
      specs = false
      malformed = false
      bytes.each_line.with_index(1) do |line, number|
        if line.match?(/\A\S/)
          section = line.strip
          specs = false
        elsif line.start_with?("  specs:")
          specs = %w[GEM GIT PATH].include?(section) && line.strip == "specs:"
          malformed = true unless specs
        elsif !line.start_with?("    ")
          specs = false
        elsif specs && !line.start_with?("      ")
          match = line.chomp.match(/\A    ([\w.-]+) \(([\w.-]+)\)\z/)
          if match
            result["gems"] << { "name" => match[1], "version" => match[2], "line" => number }
          else
            malformed = true
          end
        end
      end
      result["gems"].clear if malformed
      result["status"] = "candidates" unless result["gems"].empty?
      result
    end

    def run(target)
      extraction = Gap198RuleCompleteness.extract(root: target)
      root = File.realpath(target)
      nodes = extraction.fetch("dependency_graph").fetch("nodes")
      locks = nodes.filter_map do |node|
        path = node["path"]
        next unless path && node["id"] == "file:#{path}" && %w[Gemfile.lock gems.locked].include?(File.basename(path))

        lockfile(root, node)
      end
      incomplete = extraction["status"] != "complete" || extraction.fetch("extracted_rules").empty? ||
                   extraction.dig("reuse", "business_rule_inventory", "status") == "unavailable" ||
                   locks.empty? || locks.any? { |lock| lock["status"] == "unresolved" }
      { "kind" => "static_rule_review", "schema_version" => 1,
        "status" => incomplete ? "incomplete" : "pending_review",
        "execution" => "not_run", "normative_approved" => false,
        "lockfiles" => locks, "extraction" => extraction }
    end
  end
end
