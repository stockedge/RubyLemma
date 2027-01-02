# frozen_string_literal: true

require "fileutils"
require "tmpdir"

module RailsFormal
  module RequestMinimum
    module_function

    IDENTITY = %w[label verb path expected_status].freeze

    def search(target)
      attempts = []
      result = { status: "incomplete", attempts: attempts, close_allowed: false }
      prefix = (0...target).to_a
      (0..target).each do |size|
        prefix.combination(size) do |prior|
          indices = prior + [target]
          2.times do |round|
            return result.merge(status: "budget_exhausted") if attempts.size >= 8

            outcome = yield indices
            attempts << { indices: indices, outcome: outcome }
            break if round.zero? && outcome == :different
            return result unless outcome == :same
            return result.merge(status: "shortest_reproduced", indices: indices) if round == 1
          end
        end
      end
      result
    end

    def replay(root, manifest, input, expected, timeout)
      Dir.mktmpdir("rf198-subset") do |dir|
        app = File.join(dir, "app")
        output = File.join(dir, "results")
        manifest.each do |row|
          path = row.fetch("path")
          source = File.join(root, path)
          return :unknown unless File.realpath(source) == source && File.expand_path(source).start_with?(root + "/")

          bytes = File.binread(source)
          return :unknown unless Digest::SHA256.hexdigest(bytes) == row.fetch("sha256")

          dest = File.join(app, path)
          FileUtils.mkdir_p(File.dirname(dest))
          File.binwrite(dest, path == RailsAppReplay::PROBES ? JSON.generate(input) : bytes)
        end
        return :unknown if RailsAppReplay.run(app, output, io: nil, timeout: timeout) == 2

        report = JSON.parse(File.binread(File.join(output, "report.json")))
        observed = report.dig("request_replay", "authenticated_replay")
        return :unknown unless observed && observed["source"] == RailsAppReplay::PROBES &&
                               %w[counterexample matched_on_probes].include?(observed["status"])

        rows = observed.fetch("probes")
        return :unknown unless rows.size == expected.size && rows.each_with_index.all? do |row, i|
          row.slice(*IDENTITY) == expected[i].slice(*IDENTITY) && row["status"].is_a?(Integer) &&
            [true, false].include?(row["matched"])
        end
        return :different unless rows.take(rows.size - 1).all? { |row| row["matched"] }
        return :different unless rows.last["matched"] == false && rows.last["status"] == expected.last["status"]

        return :different unless rows.last["body_difference"].eql?(expected.last["body_difference"])
        return :different unless rows.last["authenticated"] == expected.last["authenticated"]
        return :different unless rows.last.dig("state", "matched") == expected.last.dig("state", "matched")

        :same
      end
    rescue ArgumentError, SystemCallError, JSON::ParserError, Timeout::Error, KeyError
      :unknown
    end

    def write(root, output, manifest, requests, digest, timeout)
      name = RailsAppReplay::PROBES
      return unless requests && requests["source"] == name && requests["status"] == "counterexample"

      rows = requests.fetch("probes")
      target = rows.index { |row| row["matched"] != true }
      return unless target && rows[target]["matched"] == false

      failure = rows[target]
      return unless failure["expected_status"].is_a?(Integer) && failure["status"].is_a?(Integer)
      return if failure.dig("body_difference", "invalid_expectation")
      return unless failure["expected_status"] != failure["status"] || failure["body_difference"]

      bytes = File.binread(File.join(root, name))
      sha = Digest::SHA256.hexdigest(bytes)
      raise ArgumentError, "probe input changed" unless manifest.find { |r| r["path"] == name }.fetch("sha256") == sha

      spec = JSON.parse(bytes)
      probes = spec.fetch("probes")
      return unless probes.size == rows.size

      deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + timeout
      subset = ->(ids) { spec.merge("probes" => probes.values_at(*ids)) }
      result = search(target) do |ids|
        remaining = deadline - Process.clock_gettime(Process::CLOCK_MONOTONIC)
        next :unknown unless remaining.positive?

        replay(root, manifest, subset.call(ids), rows.values_at(*ids), remaining)
      end
      raise ArgumentError, "tracked inputs changed during search" unless RuntimeSourceManifest.build(root) == manifest

      result[:input] = subset.call(result[:indices]) if result[:indices]
      result.merge!(target: failure.slice(*IDENTITY, "status", "authenticated", "body_difference"),
                    state_matched: failure.dig("state", "matched"), report_sha256: digest, probes_sha256: sha,
                    scope: "ordered_subsequence_ending_at_first_http_mismatch")
      File.open(File.join(output, "request_minimum.json"), "wbx") { |f| f.write(JSON.pretty_generate(result)) }
    end
  end
end
