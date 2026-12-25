# frozen_string_literal: true

require_relative "extraction"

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
  end
end
