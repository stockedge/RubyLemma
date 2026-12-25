# frozen_string_literal: true

require "json"
require "open3"

module RailsFormal
  module ML50HostedCI
    module_function

    POLICY = "rails_formal/assurance/trusted_runners.json"

    # Actions allocates IDs after the advertised commit exists. Permit only a
    # direct child adding IDs, with identical source, signer keys and authority.
    def approval_only?(root, head, commit, policy, ids)
      return false unless commit.is_a?(String) && commit.match?(/\A[0-9a-f]{40}\z/)
      parents, status = Open3.capture2("git", "rev-list", "--parents", "-1", head, chdir: root)
      return false unless status.success? && parents.split == [head, commit]
      files, status = Open3.capture2("git", "diff", "--name-only", "--no-renames", commit, head, chdir: root)
      return false unless status.success? && files.lines.map(&:chomp) == [POLICY]
      blob, _, status = Open3.capture3("git", "cat-file", "blob", "#{commit}:#{POLICY}", chdir: root, binmode: true)
      return false unless status.success?
      previous = JSON.parse(blob)
      old = previous.fetch("hosted_ci").fetch("allowed_run_ids")
      current = policy.fetch("hosted_ci").fetch("allowed_run_ids")
      return false unless old.is_a?(Array) && current.is_a?(Array) && (old - current).empty?
      return false unless (current - old).sort == ids.uniq.sort

      previous["hosted_ci"]["allowed_run_ids"] = current
      previous.eql?(policy)
    end

    def fetch(path)
      output, _, status = Open3.capture3("gh", "api", "--hostname", "github.com", path, binmode: true)
      raise ArgumentError, "GitHub Actions metadata unavailable" unless status.success?
      JSON.parse(output)
    end

    def verify!(records, repository, fetcher: method(:fetch))
      records.group_by { |r| r.fetch("run_id").to_s }.each do |id, group|
        raise ArgumentError, "invalid hosted run ID" unless id.match?(/\A[1-9]\d*\z/)
        path = "repos/#{repository}/actions/runs/#{id}"
        run = fetcher.call(path)
        attempt = run.fetch("run_attempt")
        commit = group.first.fetch("commit")
        unless run["id"].eql?(id.to_i) && run.dig("repository", "full_name") == repository &&
               run["head_sha"] == commit && run["status"] == "completed" && run["conclusion"] == "success" &&
               attempt.is_a?(Integer) && attempt.positive? &&
               group.all? { |r| r["commit"] == commit && r["run_attempt"].eql?(attempt) }
          raise ArgumentError, "hosted CI identity, revision, attempt or result differs for #{id}"
        end
        jobs = []
        total = nil
        loop do
          page = fetcher.call("#{path}/attempts/#{attempt}/jobs?per_page=100&page=#{jobs.size / 100 + 1}")
          total ||= page.fetch("total_count")
          batch = page.fetch("jobs")
          unless total.is_a?(Integer) && total.positive? && page["total_count"].eql?(total) &&
                 batch.is_a?(Array) && batch.size == [100, total - jobs.size].min
            raise ArgumentError, "incomplete hosted CI jobs for #{id}"
          end
          jobs.concat(batch)
          break if jobs.size == total
        end
        raise ArgumentError, "duplicate hosted job" unless jobs.map { |j| j.fetch("id") }.uniq.size == total
        group.each do |record|
          raise ArgumentError, "missing hosted job claims" unless record.fetch("jobs").is_a?(Array) && !record["jobs"].empty?
          record.fetch("jobs").each do |claim|
            matches = jobs.select { |j| j["name"] == claim.fetch("id") }
            job = matches.first
            unless matches.one? && job["run_id"].eql?(id.to_i) && job["run_attempt"].eql?(attempt) &&
                   job["head_sha"] == commit && job["status"] == "completed" && job["conclusion"] == "success" &&
                   job["steps"].is_a?(Array) && !job["steps"].empty? &&
                   job["steps"].all? { |s| s["status"] == "completed" && s["conclusion"] == "success" } &&
                   job["steps"].map { |s| s.fetch("name") } == claim.fetch("steps").map { |s| s.fetch("name") }
              raise ArgumentError, "hosted job or step differs for #{id}/#{claim['id']}"
            end
          end
        end
        # A rerun can start while the attempt's job pages are being read.
        fields = %w[id repository head_sha run_attempt status conclusion]
        unless fetcher.call(path).slice(*fields).eql?(run.slice(*fields))
          raise ArgumentError, "hosted CI run changed during verification for #{id}"
        end
      end
    end
  end
end
