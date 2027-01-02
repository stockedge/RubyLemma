# frozen_string_literal: true

require_relative "gap_198_rule_completeness"
require_relative "spec_review"
require_relative "verification_portfolio"

module RailsFormal
  module RuleReview
    module_function

    # Read only the specs sections. A lock entry is not evidence of a load.
    def lockfile(root, node)
      result = node.slice("path", "sha256").merge("status" => "unresolved", "gems" => [])
      unless node["status"] == "analyzed"
        result["reason"] = "not_analyzed_by_static_inventory"
        return result
      end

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
      if malformed
        result["gems"].clear
        result["reason"] = "malformed_lockfile_specs"
      end
      result["status"] = "candidates" unless result["gems"].empty?
      result["reason"] ||= "no_resolved_gem_entries" if result["status"] == "unresolved"
      result.delete("reason") unless result["status"] == "unresolved"
      result
    end

    def incomplete_diagnostics(extraction, locks)
      diagnostics = []
      if extraction["status"] != "complete"
        diagnostics << {
          "code" => "extraction_incomplete",
          "message" => extraction["reason"] || "Static extraction did not complete.",
          "gaps" => Array(extraction["gaps"])
        }
      end

      rules = Array(extraction["extracted_rules"])
      if rules.empty?
        diagnostics << {
          "code" => "no_extracted_rules",
          "message" => "Static extraction found no business rules to review."
        }
      end

      inventory = extraction.dig("reuse", "business_rule_inventory")
      if inventory.is_a?(Hash) && inventory["status"] == "unavailable"
        diagnostics << {
          "code" => "business_inventory_unavailable",
          "message" => inventory["error"] || "Business rule inventory is unavailable."
        }
      end

      if locks.empty?
        diagnostics << {
          "code" => "lockfile_missing",
          "message" => "No supported lockfile was found in the static dependency inventory."
        }
      else
        locks.each do |lock|
          next unless lock["status"] == "unresolved"

          diagnostics << {
            "code" => "lockfile_unresolved",
            "path" => lock["path"],
            "reason" => lock["reason"] || "unresolved_lockfile",
            "message" => "Lockfile candidates could not be resolved from static input."
          }
        end
      end
      diagnostics
    end

    KIND_RISKS = {
      "authorization" => "authorization", "approval" => "approval",
      "calculation" => "computation", "db_constraint" => "crud",
      "external_contract" => "dependency_boundary"
    }.freeze

    def rule_lines(root, source, cache)
      path = source.fetch("path")
      raise ArgumentError, "invalid rule path" unless ReadOnlyInventory.relative_path?(path)

      lines = cache[path] ||= begin
        file = File.join(root, path)
        raise ArgumentError, "rule path changed" unless File.realpath(file) == file && File.file?(file)
        bytes = File.binread(file)
        raise ArgumentError, "rule content changed" unless Digest::SHA256.hexdigest(bytes) == source.fetch("sha256")

        bytes.force_encoding(Encoding::UTF_8).scrub.lines
      end
      lines[(source.fetch("line") - 1)...source.fetch("end_line")].to_a.join
    end

    def risk_review(root, extraction, baseline, digest)
      cache = {}
      rules = extraction.fetch("extracted_rules")
      properties = rules.map do |rule|
        source = rule.fetch("source")
        text = [source["path"], rule["owner"], rule["symbol"], rule_lines(root, source, cache)].join(" ")
        hints = SpecReview.risk_hints(text)
        kind = rule.fetch("kind")
        dimension = KIND_RISKS[kind]
        (hints[dimension] ||= []) << "kind:#{kind}" if dimension
        { "id" => rule.fetch("id"), "source" => source,
          "description" => [kind, rule["owner"], rule["symbol"]].compact.join(" "),
          "risk_terms" => hints, "risks" => hints.transform_values { "high" } }
      end
      registry = {
        "kind" => "rails_formal_property_registry", "schema_version" => 1, "commit" => nil,
        "evidence_sha256" => Digest::SHA256.hexdigest(JSON.generate(rules)),
        "risk_inputs_sha256" => Digest::SHA256.hexdigest(JSON.generate(extraction.fetch("dependency_graph"))),
        "properties" => properties
      }
      if baseline
        raise ArgumentError, "no rules to review" if properties.empty?
        SpecReview.apply_baseline(registry, baseline, digest)
      end
      properties.each do |property|
        risks = property.fetch("risks")
        missing = VerificationPortfolio::RISK_DIMENSIONS - risks.keys
        required = VerificationPortfolio.required_methods(risks)
        property.merge!("risk_review" => risks.empty? ? "unknown" : "pending",
                        "supplemental_review" => SpecReview.supplemental_review(risks, required),
                        "undeclared_risk_dimensions" => missing,
                        "required_methods" => required, "rationale" => VerificationPortfolio.rationale(risks),
                        "methods" => required.to_h { |method| [method, "not_run"] })
      end
      registry
    end

    def run(target, risk_baseline: nil, digest: nil)
      baseline = SpecReview.load_baseline(risk_baseline, digest) if risk_baseline
      extraction = Gap198RuleCompleteness.extract(root: target)
      root = File.realpath(target)
      nodes = extraction.fetch("dependency_graph").fetch("nodes")
      locks = nodes.filter_map do |node|
        path = node["path"]
        next unless path && node["id"] == "file:#{path}" && %w[Gemfile.lock gems.locked].include?(File.basename(path))

        lockfile(root, node)
      end
      diagnostics = incomplete_diagnostics(extraction, locks)
      { "kind" => "static_rule_review", "schema_version" => 1,
        "status" => diagnostics.empty? ? "pending_review" : "incomplete",
        "execution" => "not_run", "normative_approved" => false,
        "rule_risks" => risk_review(root, extraction, baseline, digest),
        "lockfiles" => locks, "extraction" => extraction, "diagnostics" => diagnostics }
    end
  end
end
