# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "digest"
require "tmpdir"
require_relative "../lib/rails_formal/gap_211_pbt_reliability"
require_relative "../lib/rails_formal/request_sample"
require_relative "../tools/rails_formal"

class Gap211RailsReplayTest < Minitest::Test
  PBT = RailsFormal::Gap211PbtReliability
  SAMPLE = RailsFormal::RequestSample
  CONTROLLER = "app/controllers/rails_leave_requests_controller.rb"
  REPLAY_TIMEOUT_ENV = "RAILS_REPLAY_TIMEOUT_SECONDS"
  DEFAULT_REPLAY_TIMEOUT = 90
  ADAPTER = <<~'RUBY'
    require_relative "spec/rails_helper"
    require "active_support/testing/time_helpers"
    module Gap211Target
      extend LeaveApprovalRSpecDSL
      extend ActiveSupport::Testing::TimeHelpers

      def self.call(input, environment)
        raise "unexpected operations" unless environment.fetch("operation_order") == %w[create_request approve retry_approve]
        raise "unsupported retry input" unless input.fetch_values("role", "action", "already_approved",
          "other_tenant_records", "used") == [1, "retry", true, 0, 0]
        srand(environment.fetch("random_seed"))
        travel_to(Time.iso8601(environment.fetch("clock")), with_usec: true) do
          amount = input.fetch("amount")
          # The model starts at retry. Reserve the initial approval's charge so
          # that the retry has exactly the remaining budget of the model.
          initial(total: input.fetch("total") + amount, request_days: amount)
          raise "unexpected initial balance" unless used.zero?
          create_request(request_id: 1, employee_id: 1, actor_id: 1, idempotency_key: "retry")
          raise "create failed" unless status == 201
          path = "/leave/requests/#{@requests.fetch(1).id}/approve"
          first, approved = rails_request("POST", path, {}, @manager)
          before = used
          raise "first approval failed" unless first == 200 && approved.fetch("replayed") == false && before == amount
          code, body = rails_request("POST", path, {}, @manager)
          raise "not a successful retry" unless code == 200 && body.fetch("replayed") == true
          after = used
          File.binwrite("observed.json", JSON.generate(pid: Process.pid, clock: Time.now.utc.iso8601,
            before: before, after: after, first: approved, retry: body))
          { "approved" => body.fetch("status") == "approved", "used" => after - before }
        end
      end
    end
  RUBY

  def replay(dir, spec, mutant)
    SAMPLE::FILES.grep(%r{\Arails_example/}).each do |path|
      destination = File.join(dir, path.delete_prefix("rails_example/"))
      FileUtils.mkdir_p(File.dirname(destination))
      FileUtils.cp(File.join(SAMPLE::ROOT, path), destination)
    end
    file = File.join(dir, CONTROLLER)
    if mutant
      source = File.binread(file)
      guard = "if request.approved?\n"
      assert_equal 1, source.scan(guard).size
      File.binwrite(file, source.sub(guard, guard + "        owner.update!(leave_used: owner.leave_used + request.requested_days)\n"))
    end
    File.binwrite(File.join(dir, "target.rb"), ADAPTER)
    File.binwrite(File.join(dir, "generated_spec.rb"), spec)
    env = { "RAILS_ENV" => "test", "BUNDLE_GEMFILE" => File.join(dir, "Gemfile"),
            "DATABASE_URL" => "sqlite3:retry.sqlite3" }
    argv = rspec_command("generated_spec.rb") + ["--format", "json", "--out", "result.json"]
    out, err, code = RailsFormalCLI.capture(argv, env: env, chdir: dir, timeout: replay_timeout_seconds)
    File.binwrite(File.join(dir, "output.log"), out + err)
    result = File.join(dir, "result.json")
    assert File.file?(result), (out + err).lines.last(12).join
    doc = JSON.parse(File.binread(result))
    assert_equal 1, doc.fetch("examples").size, doc.inspect[0, 800]
    assert_equal 0, doc.dig("summary", "errors_outside_of_examples_count")
    example = doc.fetch("examples").first
    assert_equal mutant ? 1 : 0, code, example.inspect[0, 800]
    assert_equal mutant ? "failed" : "passed", example.fetch("status")
    assert File.size?(File.join(dir, "retry.sqlite3"))
    observed = JSON.parse(File.binread(File.join(dir, "observed.json")))
    hashes = [CONTROLLER, "generated_spec.rb", "target.rb", "result.json", "observed.json", "Gemfile.lock"].to_h do |name|
      [name, Digest::SHA256.file(File.join(dir, name)).hexdigest]
    end
    hashes["output.log"] = Digest::SHA256.file(File.join(dir, "output.log")).hexdigest
    record = { run_id: File.basename(dir), argv: argv, exit: code, sha256: hashes, observed: observed,
               counterexample_sha256: Digest::SHA256.file(File.join(File.dirname(dir), "counterexample.json")).hexdigest }
    File.binwrite(File.join(dir, "run.json"), JSON.pretty_generate(record))
    [observed, example]
  end

  # Load the locked bundle in this Ruby process and invoke the exact installed
  # RSpec executable. This avoids the extra Ruby started by `bundle exec` on
  # Windows while retaining Bundler isolation and RSpec's JSON output.
  def rspec_command(spec)
    [RbConfig.ruby, "-rbundler/setup", "-e",
     'load Gem.bin_path("rspec-core", "rspec")', spec]
  end

  def replay_timeout_seconds(raw = ENV[REPLAY_TIMEOUT_ENV])
    return DEFAULT_REPLAY_TIMEOUT if raw.nil?
    unless /\A[0-9]+\z/.match?(raw)
      raise ArgumentError, "#{REPLAY_TIMEOUT_ENV} must be an integer from 90 to 600"
    end

    seconds = Integer(raw, 10)
    return seconds if (DEFAULT_REPLAY_TIMEOUT..600).cover?(seconds)

    raise ArgumentError, "#{REPLAY_TIMEOUT_ENV} must be an integer from 90 to 600"
  end

  def test_replay_timeout_override_is_bounded_and_defaults_to_90_seconds
    assert_equal 90, replay_timeout_seconds(nil)
    ["90", "480", "600"].each { |raw| assert_equal raw.to_i, replay_timeout_seconds(raw) }
    ["", "abc", "89", "601", "90.5"].each do |raw|
      error = assert_raises(ArgumentError) { replay_timeout_seconds(raw) }
      assert_includes error.message, REPLAY_TIMEOUT_ENV
    end
  end

  def test_generated_rspec_detects_double_charge_then_passes_on_the_original_rails_controller
    counterexample = PBT.find_counterexample(seed: 211)
    assert counterexample.dig("shrink", "strictly_reduced")
    assert_equal "approval_retry_consumption_invariant", counterexample.fetch("property")
    spec = PBT.generate_regression_test(counterexample, format: :rspec)
    parent = ENV["GAP211_RAILS_EVIDENCE"]
    Dir.mkdir(parent, 0o700) if parent
    Dir.mktmpdir("rails-retry") do |tmp|
      root = parent || tmp
      File.binwrite(File.join(root, "counterexample.json"), JSON.pretty_generate(counterexample))
      ids = []
      [true, false].each do |mutant|
        reference = nil
        10.times do |i|
          dir = File.join(root, "#{mutant ? 'mutant' : 'original'}-#{i}")
          observed, example = replay(dir, spec, mutant)
          ids << observed.fetch("pid")
          reference ||= observed.except("pid")
          assert_equal reference, observed.except("pid"), "inconsistent replay in #{File.basename(dir)}"
          assert_equal 1, observed.dig("retry", "leave_used")
          assert_equal counterexample.dig("environment", "clock"), observed.fetch("clock")
          assert_equal 1, observed.fetch("before")
          assert_equal mutant ? 2 : 1, observed.fetch("after")
          next unless mutant

          assert_equal "RSpec::Expectations::ExpectationNotMetError", example.dig("exception", "class")
          assert_includes example.dig("exception", "message"), "property violation #{counterexample.fetch('id')}: expected used 0 but got 1"
        end
      end
      assert_equal 20, ids.uniq.size
      records = Dir.glob("*/run.json", base: root).map do |path|
        JSON.parse(File.binread(File.join(root, path)))
      end
      assert_equal 20, records.map { |row| row.fetch("run_id") }.uniq.size
      assert_equal [Digest::SHA256.hexdigest(spec)], records.map { |row| row.dig("sha256", "generated_spec.rb") }.uniq
      assert_equal 2, records.map { |row| row.dig("sha256", CONTROLLER) }.uniq.size
    end
  end
end
