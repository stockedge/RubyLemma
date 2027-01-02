# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "support/local_gem_dependencies"

class Rf33InstalledRequestTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)

  def run_ruby(dir, env, *args)
    log, status = Open3.capture2e(env, RbConfig.ruby, *args, chdir: dir)
    assert status.success?, log
  end

  def check_json_keys(app, controller, original)
    guard = "!key.nil? &&"
    assert_equal 1, original.scan(guard).size
    [original, original.sub(guard, "key &&")].each_with_index do |source, index|
      File.binwrite(controller, source)
      db = "json#{index}.sqlite3"
      env = { "RAILS_ENV" => "test", "DATABASE_URL" => "sqlite3:#{db}", "BUNDLE_GEMFILE" => File.join(app, "Gemfile") }
      path = File.join(app, "json#{index}.json")
      log, status = Open3.capture2e(env, RbConfig.ruby, "-S", "bundle", "exec", "rspec", "spec/request_key_json_spec.rb",
                                   "--seed", "33", "--format", "json", "--out", path, chdir: app)
      assert_equal index, status.exitstatus, log.lines.last(10).join
      assert File.size?(File.join(app, db))
      report = JSON.parse(File.binread(path))
      assert_equal [15, index, 0, 0], report.fetch("summary").fetch_values(
        "example_count", "failure_count", "pending_count", "errors_outside_of_examples_count"
      )
      next if index.zero?

      failed = report.fetch("examples").select { |example| example.fetch("status") == "failed" }
      assert_equal ["rejects false before writing a request or audit"], failed.map { |example| example.fetch("description") }
      assert_includes failed.first.dig("exception", "message"), "[201, 1, 1, 0]"
    end
  ensure
    File.binwrite(controller, original)
  end

  def test_installed_conflict_prefix_against_changed_rails_controller
    Dir.mktmpdir("rf33-install") do |dir|
      home = File.join(dir, "gems")
      package = File.join(dir, "rubylemma.gem")
      env = { "RUBYOPT" => nil, "RUBYLIB" => nil, "BUNDLE_GEMFILE" => nil, "RUBYGEMS_GEMDEPS" => nil }
      run_ruby(ROOT, env, "-S", "gem", "build", "rubylemma.gemspec", "--output", package)
      local_repo = File.join(dir, "local-gems")
      install_env = { "GEM_HOME" => home, "GEM_PATH" => home }
      staged = LocalGemDependencies.stage!(package: package, local_repo: local_repo, env: install_env)
      assert_equal 0, staged.fetch(:status).exitstatus, "#{staged.fetch(:stdout)}#{staged.fetch(:stderr)}"
      install_out, install_err, install_status = LocalGemDependencies.install!(package: package, gem_home: home,
                                                                              bindir: File.join(home, "bin"),
                                                                              local_repo: local_repo, env: install_env)
      assert_equal 0, install_status.exitstatus, "#{install_out}#{install_err}"
      env["GEM_HOME"] = home
      env["GEM_PATH"] = [home, *Gem.path].join(File::PATH_SEPARATOR)
      File.write(File.join(dir, "record.rb"), <<~'RUBY')
        at_exit do
          File.write("activated.txt", Gem.loaded_specs.fetch("rubylemma").full_gem_path)
          File.write("driver.txt", RailsFormal::RequestSample.method(:run).source_location.first)
        end
      RUBY
      run_ruby(dir, env, "-r./record.rb", "-x", File.join(home, "bin/rubylemma"),
               "replay-request-sample", "--allow-execution", "results")
      installed = File.realpath(File.read(File.join(dir, "activated.txt")))
      assert_equal File.realpath(File.join(home, "gems")), File.dirname(installed)
      assert_equal File.realpath(File.join(installed, "lib/rails_formal/request_sample.rb")),
                   File.realpath(File.read(File.join(dir, "driver.txt")))
      results = File.join(dir, "results")
      report = JSON.parse(File.binread(File.join(results, "report.json")))
      assert_equal 0, report.dig("ci", "strict_exit_code")
      assert_equal "reject_changed_days", report.dig("conflict_review", "recommendation")
      assert_equal "pending", report.dig("conflict_review", "decision")
      observations, conflict = %w[observations.json conflict_replay.json].map do |name|
        bytes = File.binread(File.join(results, name))
        assert_equal report.fetch("sample_artifacts").fetch(name), Digest::SHA256.hexdigest(bytes)
        JSON.parse(bytes)
      end
      start = conflict.fetch("start_index")
      assert_operator start, :>=, 0
      assert_equal 0, start % 5
      prefix = observations.fetch("traces").flatten.slice(start, 2)
      assert_equal [201, 409], prefix.map { |r| r.fetch("status") }
      assert_equal 1, prefix.map { |r| r.fetch("key") }.uniq.size
      assert_equal 2, prefix.map { |r| r.fetch("days") }.uniq.size

      app = File.join(dir, "consumer")
      FileUtils.cp_r(File.join(installed, "rails_example"), app)
      controller = File.join(app, "app/controllers/rails_leave_requests_controller.rb")
      original = File.binread(controller)
      check_json_keys(app, controller, original)
      assert_equal 1, original.scan("status: :conflict").size
      changed = original.sub("status: :conflict", "status: :ok")
      refute_equal original, changed
      input_path = File.join(results, "conflict_inputs.json")
      assert_equal report.fetch("sample_artifacts").fetch("conflict_inputs.json"), Digest::SHA256.file(input_path).hexdigest
      assert_equal prefix.map { |r| r.slice("key", "days") }, JSON.parse(File.binread(input_path))
      FileUtils.cp(input_path, File.join(app, "prefix.json"))
      File.write(File.join(app, "probe.rb"), <<~'RUBY')
        require_relative "spec/rails_helper"
        include LeaveApprovalRSpecDSL
        inputs = JSON.parse(File.binread("prefix.json"))
        initial(total: 4, request_days: inputs.first.fetch("days"))
        rack = Rack::MockRequest.new(Rails.application)
        states = inputs.map do |input|
          params = { employee_id: @owner.id, requested_days: input.fetch("days"), idempotency_key: input.fetch("key") }
          response = rack.post("/leave/requests", params: params, "example.current_user" => @owner)
          row = LeaveRequestRecord.sole
          [row.request_key, response.status, row.requested_days, LeaveAuditRecord.count, @owner.reload.leave_used]
        end
        File.binwrite(ARGV.fetch(0), JSON.generate(states))
      RUBY
      [original, changed].each_with_index do |source, i|
        File.binwrite(controller, source)
        db = "requests#{i}.sqlite3"
        options = { "RAILS_ENV" => "test", "DATABASE_URL" => "sqlite3:#{db}", "BUNDLE_GEMFILE" => File.join(app, "Gemfile") }
        run_ruby(app, options, "-S", "bundle", "exec", "ruby", "probe.rb", "#{i}.json")
        assert File.size?(File.join(app, db))
        states = JSON.parse(File.binread(File.join(app, "#{i}.json")))
        assert_equal(i.zero? ? observations.fetch("quint").slice(start, 2) : conflict.fetch("prefix_states"), states)
        assert_equal [201, i.zero? ? 409 : 200], states.map { |state| state.fetch(1) }
        assert_equal [[prefix.first.fetch("key"), prefix.first.fetch("days"), 1, 0]],
                     states.map { |key, _, days, audits, used| [key, days, audits, used] }.uniq
      end
    end
  end
end
