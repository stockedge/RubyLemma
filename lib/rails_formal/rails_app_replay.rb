# frozen_string_literal: true

require_relative "runtime_source_manifest"
require_relative "../../tools/rails_formal"

module RailsFormal
  module RailsAppReplay
    module_function

    TOOL = File.expand_path("../../tools/replay_model_rules.rb", __dir__)

    PROBES = "rails_formal_request_probes.json"
    SPEC = <<~'RUBY'
      # frozen_string_literal: true

      require "rails_formal/rails_app_replay"

      RSpec.describe "Rails request regression (pending business review)" do
        it "replays the original scenarios and database expectations in order" do
          app = File.realpath(ENV.fetch("RF198_APP"))
          runner = RailsFormal::RailsAppReplay
          digest = "__PROBE_DIGEST__"
          expect(Digest::SHA256.file(File.join(app, runner::PROBES)).hexdigest).to eq(digest), "request probes changed"
          Dir.mktmpdir("rf198-regression") do |dir|
            output = File.join(dir, "replay")
            code = runner.run(app, output, io: nil)
            expect(code).not_to eq(2), "Rails replay could not complete"
            report = JSON.parse(File.binread(File.join(output, "report.json")))
            manifest = report.fetch("runtime_evidence_provenance").fetch("application_source_manifest")
            expect(manifest.find { |row| row["path"] == runner::PROBES }.fetch("sha256")).to eq(digest)
            requests = report.fetch("request_replay").fetch("authenticated_replay")
            rows = requests.fetch("probes")
            expect(rows.size).to eq(__PROBE_COUNT__)
            failures = rows.reject { |row| row["matched"] == true }
            expect(failures.map { |row| row.slice("label", "expected_status", "status") }).to be_empty
            expect(code).to eq(0), "application verification incomplete"
          end
        end
      end
    RUBY

    def write_regression(output, requests, manifest, report_digest)
      return unless requests && requests["source"] == PROBES && requests["status"] == "counterexample"

      rows = requests.fetch("probes")
      return if rows.empty? || rows.any? { |row| !row["status"].is_a?(Integer) }

      differences = rows.each_with_index.filter_map do |row, index|
        next unless row["matched"] == false

        row.slice("label", "verb", "path", "expected_status", "status").merge("index" => index)
      end
      return if differences.empty?

      digest = manifest.find { |row| row["path"] == PROBES }.fetch("sha256")
      spec = SPEC.sub("__PROBE_DIGEST__", digest).sub("__PROBE_COUNT__", rows.size.to_s)
      name = "request_regression_spec.rb"
      metadata = { path: name, sha256: Digest::SHA256.hexdigest(spec), report_sha256: report_digest,
                   probes_sha256: digest, execution: "not_run", scope: "full_request_sequence",
                   differences: differences }
      File.open(File.join(output, name), "wbx") { |file| file.write(spec) }
      File.open(File.join(output, "request_regression.json"), "wbx") { |file| file.write(JSON.pretty_generate(metadata)) }
    end

    def run(app, output, timeout: 300, io: $stdout, minimize: false)
      root = File.realpath(app)
      %w[config/environment.rb Gemfile Gemfile.lock rails_formal_request_probes.json].each do |path|
        raise ArgumentError, "missing #{path}" unless File.file?(File.join(root, path))
      end
      before = RuntimeSourceManifest.build(root)
      Dir.mkdir(output, 0o700)
      env = { "BUNDLE_GEMFILE" => nil, "BUNDLE_FROZEN" => "true",
              "RUBYLIB" => File.expand_path("..", __dir__),
              "RUBYOPT" => "-rrails_formal/rails_probe_network" }
      args = [RbConfig.ruby, TOOL, "--root", root, "--all-models", "--allow-execution"]
      out, err, code = RailsFormalCLI.capture(args, chdir: root, timeout: timeout, env: env)
      unless [0, 1].include?(code) && !out.empty?
        warn "Rails replay incomplete: #{err}"
        return 2
      end

      report = JSON.parse(out)
      recorded = report.dig("runtime_evidence_provenance", "application_source_manifest")
      unless before == recorded && before == RuntimeSourceManifest.build(root)
        raise ArgumentError, "tracked application inputs changed during replay"
      end

      path = File.expand_path("report.json", output)
      File.open(path, "wbx") { |file| file.write(out) }
      requests = report.dig("request_replay", "authenticated_replay")
      write_regression(output, requests, before, Digest::SHA256.hexdigest(out))
      if minimize
        require_relative "request_minimum"
        RequestMinimum.write(root, output, before, requests, Digest::SHA256.hexdigest(out), timeout)
      end
      io&.puts(path)
      matched = code.zero? && report["application_verification"] == "matched_on_probes" &&
                requests && requests["status"] == "matched_on_probes" &&
                requests["probes"].is_a?(Array) && !requests["probes"].empty? &&
                requests["probes"].all? { |row| row["matched"] == true }
      matched ? 0 : 1
    end
  end
end
