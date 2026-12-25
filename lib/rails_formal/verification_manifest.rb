# frozen_string_literal: true

require "digest"
require "json"
require "time"

module RailsFormal
  # Aggregates the results of independent CI jobs into one machine-readable
  # release gate. The manifest deliberately treats `skipped`, `cancelled`,
  # `timed_out`, `unknown`, an unexecuted target, an unverified evidence area,
  # and a cache entry that cannot be tied to its inputs as *not success*: a
  # partial run must never be summarized as a green one.
  module VerificationManifest
    SCHEMA_VERSION = 2
    RESULTS = %w[success failure cancelled timed_out skipped neutral action_required stale unknown].freeze
    TARGET_RESULTS = %w[passed failed cancelled timed_out skipped unknown].freeze
    REQUIRED_TARGET_RESULTS = %w[passed].freeze
    EVIDENCE_AREAS = %w[proof quint rubycore rails_replay pbt publish_safety].freeze
    CACHE_MODES = %w[hit miss disabled not_recorded].freeze
    CACHE_KEY_COMPONENTS = %w[toolchain inputs schema].freeze
    OPTIONAL_CACHE_KEY_COMPONENTS = %w[commit].freeze

    class InvalidManifest < ArgumentError; end

    module_function

    def build(document)
      validate_document!(document)
      required_areas = Array(document["required_areas"]).empty? ? EVIDENCE_AREAS : Array(document["required_areas"])
      jobs = document.fetch("jobs").map { |job| normalize_job(job) }
      required = jobs.select { |job| job.fetch("required") }
      optional = jobs.reject { |job| job.fetch("required") }
      job_blockers = required.flat_map { |job| blockers_for(job) }
      skips = top_level_skips(document) + jobs.flat_map { |job| job.fetch("skips").map { |skip| skip.merge("job" => job.fetch("id")) } }
      skip_blockers = skips.select { |skip| skip.fetch("required", true) }
      cache_issues = jobs.filter_map { |job| cache_issue(job) }
      areas = evidence_areas(jobs, required_areas)
      area_blockers = areas.filter_map do |area, report|
        next if report.fetch("status") == "verified"

        { "kind" => "area", "id" => area, "result" => report.fetch("status"),
          "reason" => required_reasons(area, report) }
      end
      blockers = (job_blockers + skip_blockers.map { |skip| skip_blocker(skip) } + area_blockers).uniq
      status = if !blockers.empty? || !cache_issues.empty?
        "failed"
      elsif required.any? && required.all? { |job| green_job?(job) }
        "passed"
      else
        "incomplete"
      end

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_verification_manifest",
        "generated_at" => Time.now.utc.iso8601,
        "workflow" => document.fetch("workflow"),
        "toolchain" => document.fetch("toolchain"),
        "commit" => document.fetch("workflow").fetch("commit"),
        "status" => status,
        "jobs" => jobs,
        "required_jobs" => required.map { |job| job.fetch("id") },
        "optional_jobs" => optional.map { |job| job.fetch("id") },
        "required_areas" => required_areas,
        "areas" => areas,
        "blockers" => blockers,
        "skips" => skips,
        "cache_issues" => cache_issues,
        "unverified" => unverified_entries(jobs, areas, skips, blockers, cache_issues),
        "diagnostics" => jobs.flat_map { |job| job.fetch("diagnostics").map { |path| { "job" => job.fetch("id"), "path" => path } } },
        "limitations" => Array(document["limitations"]),
        "summary" => summarize(status, required, required_areas, areas, blockers, cache_issues)
      }
    end

    def validate_document!(document)
      raise InvalidManifest, "manifest must be an object" unless document.is_a?(Hash)
      workflow = document["workflow"]
      raise InvalidManifest, "workflow must be an object" unless workflow.is_a?(Hash)
      %w[name commit].each do |key|
        value = workflow[key]
        raise InvalidManifest, "workflow.#{key} must be a nonempty string" unless value.is_a?(String) && !value.strip.empty?
      end
      toolchain = document["toolchain"]
      raise InvalidManifest, "toolchain must be an object" unless toolchain.is_a?(Hash)
      raise InvalidManifest, "toolchain must record at least ruby and lean" unless
        toolchain["ruby"].is_a?(String) && toolchain["lean"].is_a?(String)
      required_areas = Array(document["required_areas"])
      unknown_areas = required_areas - EVIDENCE_AREAS
      raise InvalidManifest, "unknown required evidence areas: #{unknown_areas.join(', ')}" unless unknown_areas.empty?
      jobs = document["jobs"]
      raise InvalidManifest, "jobs must be a nonempty array" unless jobs.is_a?(Array) && !jobs.empty?
      ids = jobs.map do |job|
        raise InvalidManifest, "each job must be an object" unless job.is_a?(Hash)
        id = job["id"]
        raise InvalidManifest, "each job needs a nonempty id" unless id.is_a?(String) && !id.strip.empty?
        id
      end
      raise InvalidManifest, "job ids must be unique" unless ids.uniq == ids
      raise InvalidManifest, "at least one required job is needed" unless jobs.any? { |job| job["required"] != false }
    end

    def top_level_skips(document)
      Array(document["skips"]).map do |skip|
        raise InvalidManifest, "each skip must be an object" unless skip.is_a?(Hash)

        { "check" => skip.fetch("check"), "reason" => skip["reason"], "required" => skip.fetch("required", true) }
      end
    end

    def normalize_job(job)
      result = job.fetch("result", "unknown").to_s
      raise InvalidManifest, "unknown job result #{result.inspect}" unless RESULTS.include?(result)

      required = job.fetch("required", true)
      raise InvalidManifest, "job #{job.fetch('id')} required must be boolean" unless [true, false].include?(required)

      timed_out = job.fetch("timed_out", false)
      raise InvalidManifest, "job #{job.fetch('id')} timed_out must be boolean" unless [true, false].include?(timed_out)

      timeout = job["timeout_minutes"]
      unless timeout.nil? || (timeout.is_a?(Integer) && timeout.positive?)
        raise InvalidManifest, "job #{job.fetch('id')} timeout_minutes must be a positive integer"
      end
      areas = Array(job["areas"]).map(&:to_s)
      unknown_areas = areas - EVIDENCE_AREAS
      raise InvalidManifest, "job #{job.fetch('id')} has unknown evidence areas: #{unknown_areas.join(', ')}" unless unknown_areas.empty?

      toolchain = job["toolchain"]
      raise InvalidManifest, "job #{job.fetch('id')} toolchain must be an object" unless toolchain.nil? || toolchain.is_a?(Hash)
      unless toolchain.nil?
        bad = toolchain.reject { |key, value| key.is_a?(String) && value.is_a?(String) && !value.strip.empty? }
        raise InvalidManifest, "job #{job.fetch('id')} toolchain entries must be nonempty strings" unless bad.empty?
      end

      {
        "id" => job.fetch("id"),
        "required" => required,
        "result" => result,
        "timeout_minutes" => timeout,
        "timed_out" => timed_out,
        "duration_seconds" => job["duration_seconds"],
        "areas" => areas.uniq,
        "toolchain" => toolchain || {},
        "targets" => normalize_targets(job),
        "skips" => normalize_skips(job),
        "artifacts" => Array(job["artifacts"]).map(&:to_s),
        "diagnostics" => Array(job["diagnostics"]).map(&:to_s),
        "cache" => normalize_cache(job["cache"]),
        "reason" => job["reason"]
      }
    end

    def normalize_targets(job)
      Array(job["targets"]).map do |target|
        raw = target.is_a?(String) ? { "id" => target, "status" => "auto" } : target
        raise InvalidManifest, "job #{job.fetch('id')} target must be an object or string" unless raw.is_a?(Hash)

        id = raw["id"]
        raise InvalidManifest, "job #{job.fetch('id')} target needs a nonempty id" unless id.is_a?(String) && !id.strip.empty?

        status = raw.fetch("status", "unknown").to_s
        raise InvalidManifest, "unknown target status #{status.inspect} for #{id}" unless (TARGET_RESULTS + ["auto"]).include?(status)

        status = resolve_target_status(status, job)
        { "id" => id, "status" => status, "required" => raw.fetch("required", true), "reason" => raw["reason"] }
      end
    end

    # A CI job result is only evidence for a target when the job itself
    # succeeded; `auto` therefore never turns a failed/timed-out job into a
    # passed target.
    def resolve_target_status(status, job)
      return status unless status == "auto"
      return "timed_out" if job.fetch("timed_out", false)
      return "passed" if job.fetch("result") == "success"

      "unknown"
    end

    def normalize_skips(job)
      Array(job["skips"]).map do |skip|
        raise InvalidManifest, "job #{job.fetch('id')} skip must be an object" unless skip.is_a?(Hash)

        { "check" => skip.fetch("check"), "reason" => skip["reason"], "required" => skip.fetch("required", true) }
      end
    end

    def normalize_cache(cache)
      return { "mode" => "not_recorded", "components" => [] } unless cache.is_a?(Hash)

      mode = cache.fetch("mode", "not_recorded").to_s
      raise InvalidManifest, "unknown cache mode #{mode.inspect}" unless CACHE_MODES.include?(mode)

      components = Array(cache["components"]).map(&:to_s).uniq
      unknown = components - (CACHE_KEY_COMPONENTS + OPTIONAL_CACHE_KEY_COMPONENTS)
      raise InvalidManifest, "unknown cache key components: #{unknown.join(', ')}" unless unknown.empty?

      {
        "mode" => mode,
        "key" => cache["key"],
        "components" => components,
        "inputs_sha256" => cache["inputs_sha256"],
        "expected_inputs_sha256" => cache["expected_inputs_sha256"],
        "observed_commit" => cache["observed_commit"],
        "expected_commit" => cache["expected_commit"],
        "observed_toolchain" => cache["observed_toolchain"],
        "expected_toolchain" => cache["expected_toolchain"],
        "note" => cache["note"]
      }
    end

    def blockers_for(job)
      blockers = []
      unless job.fetch("result") == "success"
        blockers << { "kind" => "job", "id" => job.fetch("id"), "result" => job.fetch("result"), "reason" => job["reason"] }
      end
      if job.fetch("timed_out")
        blockers << { "kind" => "timeout", "id" => job.fetch("id"), "result" => "timed_out",
                      "reason" => "job exceeded its recorded #{job['timeout_minutes'] || 'unknown'}-minute budget" }
      end
      if job.fetch("required")
        blockers << { "kind" => "job", "id" => job.fetch("id"), "result" => "unverified",
                      "reason" => "required job did not record any executed target" } if job.fetch("targets").empty?
        blockers << { "kind" => "job", "id" => job.fetch("id"), "result" => "unverified",
                      "reason" => "required job did not record an evidence area" } if job.fetch("areas").empty?
        unless job["timeout_minutes"]
          blockers << { "kind" => "job", "id" => job.fetch("id"), "result" => "unverified",
                        "reason" => "required job did not record its timeout budget" }
        end
        if job.fetch("toolchain").empty?
          blockers << { "kind" => "job", "id" => job.fetch("id"), "result" => "unverified",
                        "reason" => "required job did not record its toolchain" }
        end
        if job.fetch("result") != "success" && job.fetch("diagnostics").empty?
          blockers << { "kind" => "diagnostic", "id" => job.fetch("id"), "result" => "missing",
                        "reason" => "failed required job did not record a diagnostic artifact" }
        end
      end
      job.fetch("targets").each do |target|
        next if !target.fetch("required") || REQUIRED_TARGET_RESULTS.include?(target.fetch("status"))

        blockers << { "kind" => "target", "id" => "#{job.fetch('id')}:#{target.fetch('id')}",
                      "result" => target.fetch("status"), "reason" => target["reason"] }
      end
      job.fetch("skips").each do |skip|
        next unless skip.fetch("required", true)

        blockers << { "kind" => "skip", "id" => "#{job.fetch('id')}:#{skip.fetch('check')}",
                      "result" => "skipped", "reason" => skip["reason"] }
      end
      blockers
    end

    def green_job?(job)
      blockers_for(job).empty?
    end

    def evidence_areas(jobs, required_areas)
      required_areas.to_h do |area|
        declaring = jobs.select { |job| job.fetch("areas").include?(area) }
        required_declaring = declaring.select { |job| job.fetch("required") }
        failed = required_declaring.reject { |job| green_job?(job) }
        status = if required_declaring.empty?
          "unverified"
        elsif failed.empty?
          "verified"
        else
          "unverified"
        end
        [area, { "status" => status,
                 "jobs" => declaring.map { |job| job.fetch("id") },
                 "required_jobs" => required_declaring.map { |job| job.fetch("id") },
                 "blocked_by" => failed.map { |job| job.fetch("id") } }]
      end
    end

    def required_reasons(area, report)
      return "no required job records the #{area} evidence area" if report.fetch("required_jobs").empty?

      "required jobs did not succeed: #{report.fetch('blocked_by').join(', ')}"
    end

    def skip_blocker(skip)
      { "kind" => "skip", "id" => skip.fetch("check"), "result" => "skipped", "reason" => skip["reason"] }
    end

    def cache_issue(job)
      cache = job.fetch("cache")
      return nil if %w[disabled not_recorded].include?(cache.fetch("mode"))
      return "job #{job.fetch('id')} has a cache entry without a key" if cache["key"].to_s.strip.empty?

      missing = CACHE_KEY_COMPONENTS - cache.fetch("components")
      return "job #{job.fetch('id')} cache key is missing components: #{missing.join(', ')}" unless missing.empty?
      return "job #{job.fetch('id')} cache hit is missing input digest" if cache["inputs_sha256"].to_s.strip.empty?

      cache_binding_issue(job, cache)
    end

    def cache_binding_issue(job, cache)
      observed_commit = cache["observed_commit"]
      expected_commit = cache["expected_commit"]
      if cache.fetch("components").include?("commit") && observed_commit.to_s.strip.empty?
        return "job #{job.fetch('id')} cache key claims the commit component but records no observed commit"
      end
      if expected_commit && observed_commit && expected_commit != observed_commit
        return "job #{job.fetch('id')} cache was produced for commit #{expected_commit} but is being reused at #{observed_commit}"
      end
      expected_inputs = cache["expected_inputs_sha256"]
      if expected_inputs && expected_inputs != cache["inputs_sha256"]
        return "job #{job.fetch('id')} cache inputs #{cache['inputs_sha256']} do not match the expected #{expected_inputs}"
      end
      observed_toolchain = cache["observed_toolchain"]
      expected_toolchain = cache["expected_toolchain"]
      if expected_toolchain && observed_toolchain && expected_toolchain != observed_toolchain
        return "job #{job.fetch('id')} cache toolchain #{observed_toolchain} does not match the expected #{expected_toolchain}"
      end

      nil
    end

    def unverified_entries(jobs, areas, skips, blockers, cache_issues)
      entries = []
      jobs.each do |job|
        # Record every non-passed target, including an optional unknown target
        # on an otherwise green job. Optional means it does not block the
        # manifest; it does not mean the result disappears.
        job.fetch("targets").each do |target|
          next if target.fetch("status") == "passed"

          entries << { "kind" => "target", "id" => "#{job.fetch('id')}:#{target.fetch('id')}",
                       "status" => target.fetch("status"), "required" => target.fetch("required") }
        end
        next if green_job?(job)

        entries << { "kind" => "job", "id" => job.fetch("id"), "status" => job.fetch("result") }
        job.fetch("skips").each do |skip|
          next unless skip.fetch("required", true)

          entries << { "kind" => "skip", "id" => "#{job.fetch('id')}:#{skip.fetch('check')}", "status" => "skipped" }
        end
      end
      areas.each do |area, report|
        next if report.fetch("status") == "verified"

        entries << { "kind" => "area", "id" => area, "status" => report.fetch("status") }
      end
      skips.each do |skip|
        entries << { "kind" => "skip", "id" => skip.fetch("check"), "status" => "skipped", "required" => skip.fetch("required", true) }
      end
      blockers.each { |blocker| entries << blocker.slice("kind", "id", "result").merge("status" => blocker.fetch("result")) }
      cache_issues.each { |issue| entries << { "kind" => "cache", "status" => "unsafe_cache_reuse", "reason" => issue } }
      entries.uniq
    end

    def summarize(status, required, required_areas, areas, blockers, cache_issues)
      verified_areas = areas.count { |_area, report| report.fetch("status") == "verified" }
      unknown_targets = required.sum do |job|
        job.fetch("targets").count { |target| %w[unknown timed_out].include?(target.fetch("status")) }
      end
      {
        "required_count" => required.length,
        "passed_required_count" => required.count { |job| green_job?(job) },
        "required_area_count" => required_areas.length,
        "verified_area_count" => verified_areas,
        "blocker_count" => blockers.length,
        "cache_issue_count" => cache_issues.length,
        "unknown_target_count" => unknown_targets,
        "message" => if status == "passed"
          "all #{required.length} required jobs and #{verified_areas}/#{required_areas.length} evidence areas passed; see limitations for bounded claims"
        elsif status == "failed"
          "#{blockers.length} blocker(s) and #{cache_issues.length} cache issue(s) were found; #{verified_areas}/#{required_areas.length} evidence areas verified"
        else
          "manifest is incomplete; no required jobs were recorded"
        end
      }
    end

    def render_markdown(manifest)
      lines = [
        "# Verification Manifest",
        "",
        "- **Status**: `#{manifest.fetch('status')}`",
        "- **Workflow**: #{manifest.dig('workflow', 'name')}",
        "- **Commit**: `#{manifest.fetch('commit')}`",
        "- **Generated**: #{manifest.fetch('generated_at')}",
        "- **Message**: #{manifest.dig('summary', 'message')}",
        "",
        "## Required evidence areas",
        "",
        "| Area | Status | Required jobs |",
        "|---|---|---|"
      ]
      manifest.fetch("areas").each do |area, report|
        lines << "| #{area} | `#{report.fetch('status')}` | #{report.fetch('required_jobs').join(', ')} |"
      end
      lines.concat(["", "## Jobs", "",
                    "| Job | Required | Result | Timed out | Areas | Targets | Skips | Cache | Artifacts |",
                    "|---|---|---|---|---|---|---|---|---|"])
      manifest.fetch("jobs").each do |job|
        cache = job.fetch("cache")
        cache_text = cache.fetch("mode")
        cache_text += " (`#{cache['key']}`)" if cache["key"]
        passed_targets = job.fetch("targets").count { |target| target.fetch("status") == "passed" }
        lines << "| #{job.fetch('id')} | #{job.fetch('required')} | `#{job.fetch('result')}` | #{job.fetch('timed_out')} | " \
                 "#{job.fetch('areas').join(', ')} | #{passed_targets}/#{job.fetch('targets').length} passed | " \
                 "#{job.fetch('skips').length} | #{cache_text} | #{job.fetch('artifacts').length} |"
      end
      lines.concat(["", "## Blockers", ""])
      lines.concat(manifest.fetch("blockers").empty? ? ["None recorded."] :
        manifest.fetch("blockers").map { |blocker| "- `#{blocker.fetch('kind')}` `#{blocker['id']}`: #{blocker.fetch('result')} #{blocker['reason']}" })
      lines.concat(["", "## Unverified / incomplete", ""])
      if manifest.fetch("unverified").empty?
        lines << "None recorded."
      else
        manifest.fetch("unverified").each do |entry|
          identifier = entry["id"] ? "`#{entry['id']}`" : entry.fetch("reason")
          lines << "- `#{entry.fetch('kind')}` #{identifier}: #{entry.fetch('status')}"
        end
      end
      lines.concat(["", "## Diagnostics", ""])
      lines.concat(manifest.fetch("diagnostics").empty? ? ["None recorded."] :
        manifest.fetch("diagnostics").map { |entry| "- `#{entry['job']}`: `#{entry['path']}`" })
      lines.concat(["", "## Limitations", ""])
      lines.concat(manifest.fetch("limitations").map { |item| "- #{item}" })
      lines << ""
      lines.join("\n")
    end
  end
end
