# frozen_string_literal: true

require_relative "extraction"
require "digest"

module ML50
  module FrameworkCoverage
    module_function

    # Independently authored from the source fixtures. Do not derive this
    # denominator from adapter rules or from a producer manifest.
    EXPECTED = {
      "aspnet_app/Controllers/LeaveController.cs" => ["Days > 0", "Days >= 1 and Days <= 365", "endpoint approve"],
      "django_app/app/models.py" => ["days >= 1"],
      "django_app/app/views.py" => ["leave.days > 0"],
      "django_app/app/urls.py" => ["endpoint leave/<int:request_id>/approve/"],
      "fastapi_app/app/main.py" => ["days >= 1", "days >= 1", "endpoint /leave/{request_id}/approve"],
      "fastapi_app/app/models.py" => ["days >= 1 and days <= 365"],
      "go_app/handlers/leave.go" => ["days > 0"],
      "go_app/main.go" => ["endpoint /leave/approve"],
      "node_app/server.js" => ["days >= 1", "endpoint /leave/approve"],
      "rails_app/config/routes.rb" => ["endpoint /leave_requests/:id/approve", "endpoint /leave_requests"],
      "rails_app/app/models/leave_request.rb" => ["days > 0", "days <= 365"],
      "rails_app/app/policies/leave_policy.rb" => ["request_days <= balance"],
      "spring_app/src/main/java/com/example/leave/LeaveController.java" =>
        ["days >= 1", "days > 0", "endpoint /leave/{id}/approve"],
      "spring_app/src/main/java/com/example/leave/LeavePolicy.java" => ["requestDays <= balance"]
    }.freeze

    def inventory(root)
      Dir.glob("**/*", File::FNM_DOTMATCH, base: root).sort.filter_map do |path|
        full = File.join(root, path)
        raise "symlink outside contract" if File.symlink?(full)
        next unless File.file?(full)
        [path, Digest::SHA256.hexdigest(File.binread(full).gsub("\r\n", "\n"))]
      end.to_h
    end

    def validate(root, manifest, pinned)
      files = inventory(root)
      raise "unreviewed source or dependency change" unless files == pinned
      sources = files.keys.grep(/\.(?:cs|go|java|js|py|rb)\z/)
      claimed = manifest.fetch("inventory").fetch("sources").map { |s| s.fetch("path") }
      raise "source inventory mismatch" unless sources == claimed.sort
      found = manifest.fetch("candidates").map { |c| [c.dig("span", "path"), c.dig("expression", "text")] }
      expected = EXPECTED.flat_map { |path, exprs| exprs.map { |text| [path, text] } }
      raise "business rule coverage mismatch" unless found.sort == expected.sort
      report = Extraction.validate(root: root, manifest: manifest)
      raise "unverified extraction #{report.fetch('blockers')}" unless report.fetch("ok") && report["status"] == "verified"
      { source_files: sources.size, files_with_rules: found.map(&:first).uniq.size,
        expected_rules: expected.size, matched_rules: found.size,
        endpoints: found.count { |_, expr| expr.start_with?("endpoint ") }, files: files,
        adapter_validation: report.fetch("coverage"), dependencies: manifest.dig("inventory", "dependencies") }
    end

    # Bind the Rails probe's observation to extracted source rules. The trusted
    # caller owns the independently reviewed expected observation matrix.
    def validate_rails_observation(root, manifest, observed, expected)
      rails = observed.fetch("rails")
      raise "Rails observation mismatch" unless rails == expected.fetch("rails")

      candidates = manifest.fetch("candidates").select { |candidate| candidate["framework"] == "rails" }
      required = EXPECTED.select { |path, _| path.start_with?("rails_app/") }
      required.each do |path, expressions|
        matches = candidates.select { |candidate| candidate.dig("span", "path") == path }
        expressions.each do |expression|
          expression_matches = matches.select { |item| item.dig("expression", "text") == expression }
          raise "Rails observation lacks unique extracted rule #{path}: #{expression}" unless expression_matches.one?
          candidate = expression_matches.first

          start_line = candidate.dig("span", "start_line")
          raise "Rails source span drift #{path}:#{start_line}" unless start_line.is_a?(Integer) && start_line.positive?
          line = File.readlines(File.join(root, path), chomp: true)[start_line - 1]
          source_fragment = case expression
                            when "days > 0" then "greater_than: 0"
                            when "days <= 365" then "less_than_or_equal_to: 365"
                            when "request_days <= balance" then expression
                            when "endpoint /leave_requests/:id/approve" then "/leave_requests/:id/approve"
                            when "endpoint /leave_requests" then "resources :leave_requests"
                            end
          unless line && Digest::SHA256.hexdigest(line) == candidate.dig("span", "line_sha256") && line.include?(source_fragment)
            raise "Rails source span drift #{path}:#{candidate.dig('span', 'start_line')}"
          end
        end
      end

      { rails_observations: rails.length, bound_rules: required.values.sum(&:length) }
    rescue KeyError, TypeError
      raise "Rails observation is incomplete"
    end
  end
end
