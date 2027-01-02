# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/request_sample"
require_relative "../tools/rails_formal"

class Rf33ConcurrentRequestTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  CONSUMER_GEMFILE = File.join(ROOT, "rails_example/Gemfile")
  BUNDLER_VERSION = File.binread("#{CONSUMER_GEMFILE}.lock").match(/^BUNDLED WITH\s+([^\s]+)/)[1]
  BUNDLER = Gem.bin_path("bundler", "bundle", "= #{BUNDLER_VERSION}")

  def replay_timeout
    raw = ENV["RAILS_REPLAY_TIMEOUT_SECONDS"]
    return 90 if raw.nil?
    raise ArgumentError, "RAILS_REPLAY_TIMEOUT_SECONDS must be an integer in 90..600" unless /\A[0-9]+\z/.match?(raw)

    seconds = raw.to_i
    raise ArgumentError, "RAILS_REPLAY_TIMEOUT_SECONDS must be an integer in 90..600" unless (90..600).cover?(seconds)

    seconds
  end

  PROBE = <<~'RUBY'
    require_relative "spec/rails_helper"
    include LeaveApprovalRSpecDSL

    def overlap(days)
      initial(total: 4, request_days: 1)
      pool = ActiveRecord::Base.connection_pool
      arrivals = Queue.new
      release = Queue.new
      # Every HTTP request must enter Rails before any action can proceed.
      listener = ActiveSupport::Notifications.subscribe("start_processing.action_controller") do |*args|
        next unless args.last[:action] == "create"

        arrivals << pool.lease_connection.raw_connection.object_id
        raise "peer did not arrive" unless release.pop(timeout: 15)
      end
      workers = days.map do |n|
        Thread.new do
          pool.with_connection do
            actor = EmployeeRecord.find(1)
            payload = JSON.generate(employee_id: 1, requested_days: n, idempotency_key: "shared")
            response = Rack::MockRequest.new(Rails.application).post(
              "/leave/requests", "CONTENT_TYPE" => "application/json", "example.current_user" => actor, input: payload
            )
            [n, response.status, JSON.parse(response.body)]
          end
        end
      end
      connections = workers.map do
        arrivals.pop(timeout: 10) || raise("#{days.length} Rails actions did not overlap for #{days.inspect}")
      end
      workers.size.times { release << true }
      responses = workers.map(&:value)
      { connections: connections.uniq.size, responses: responses,
        requests: LeaveRequestRecord.pluck(:id, :employee_id, :request_key, :requested_days),
        audits: LeaveAuditRecord.pluck(:event, :actor_id, :employee_id, :request_id),
        used: @owner.reload.leave_used }
    ensure
      release&.close
      ActiveSupport::Notifications.unsubscribe(listener) if listener
    end

    schedules = [[1, 1], [1, 2], [1, 1, 2], [1, 2, 1], [2, 1, 1]]
    File.binwrite("observed.json", JSON.generate(schedules.map { |days| overlap(days) }))
  RUBY

  def replay(mutant: false)
    Dir.mktmpdir("rf33-overlap") do |dir|
      RailsFormal::RequestSample::FILES.grep(%r{^rails_example/}).each do |path|
        target = File.join(dir, path.delete_prefix("rails_example/"))
        FileUtils.mkdir_p(File.dirname(target))
        FileUtils.cp(File.join(ROOT, path), target)
      end
      if mutant
        file = File.join(dir, "app/controllers/rails_leave_requests_controller.rb")
        source = File.binread(file)
        guard = "request.ensure_same_payload!(days)"
        assert_equal 1, source.scan(guard).size
        File.binwrite(file, source.sub(guard, "nil"))
      end
      env = { "RAILS_ENV" => "test", "BUNDLE_GEMFILE" => File.join(dir, "Gemfile"),
              "DATABASE_URL" => "sqlite3:race.sqlite3?pool=4&timeout=5000",
              "RAILS_REPLAY_TIMEOUT_SECONDS" => replay_timeout.to_s }
      out, err, code = RailsFormalCLI.capture([RbConfig.ruby, BUNDLER, "exec", RbConfig.ruby, "-e", PROBE],
                                              env: env, chdir: dir,
                                              timeout: replay_timeout)
      assert_equal 0, code, err.lines.first(12).join + out.lines.last(5).join
      assert File.size?(File.join(dir, "race.sqlite3"))
      JSON.parse(File.binread(File.join(dir, "observed.json")))
    end
  end

  def check_pair(row, days)
    assert_equal 2, row.fetch("connections")
    responses = row.fetch("responses")
    assert_equal days, responses.map(&:first)
    created, others = responses.partition { |_, status, _| status == 201 }
    assert_equal 1, created.size
    winner, _, body = created.first
    id = body.fetch("request_id")
    assert_kind_of Integer, id
    assert_equal({ "request_id" => id, "status" => "pending", "requested_days" => winner }, body)
    assert_equal [[id, 1, "shared", winner]], row.fetch("requests")
    assert_equal [["leave_requested", 1, 1, id]], row.fetch("audits")
    assert_equal 0, row.fetch("used")
    [body, others.fetch(0).drop(1)]
  end

  def check_schedule(row, days)
    assert_equal days.length, row.fetch("connections")
    responses = row.fetch("responses")
    assert_equal days, responses.map(&:first)
    created, = responses.partition { |_, status, _| status == 201 }
    assert_equal 1, created.size
    winner, _, body = created.first
    id = body.fetch("request_id")
    assert_kind_of Integer, id
    assert_equal({ "request_id" => id, "status" => "pending", "requested_days" => winner }, body)
    assert_equal [[id, 1, "shared", winner]], row.fetch("requests")
    assert_equal [["leave_requested", 1, 1, id]], row.fetch("audits")
    assert_equal 0, row.fetch("used")

    responses.group_by(&:first).each do |requested_days, attempts|
      if requested_days == winner
        expected_statuses = Array.new(attempts.length - 1, 200) + [201]
        assert_equal expected_statuses.sort, attempts.map { |_, status, _| status }.sort
        assert attempts.all? { |_, _, response_body| response_body == body }
      else
        assert attempts.all? do |_, status, response_body|
          status == 409 && response_body == { "error" => "idempotency key payload conflict" }
        end
      end
    end
  end

  def check_pair_result(row, days)
    winner, conflict = check_pair(row, days)
    expected_conflict = if days.uniq.one?
                          [200, winner]
                        else
                          [409, { "error" => "idempotency key payload conflict" }]
                        end
    assert_equal expected_conflict, conflict
  end

  def test_same_key_replays_only_the_same_payload
    rows = replay
    assert_equal 5, rows.size
    check_pair_result(rows.first, [1, 1])
    check_pair_result(rows.fetch(1), [1, 2])
    [[1, 1, 2], [1, 2, 1], [2, 1, 1]].each_with_index do |days, index|
      check_schedule(rows.fetch(index + 2), days)
    end
  end

  def test_removed_payload_guard_mutation_is_rejected_by_independent_invariants
    rows = replay(mutant: true)
    assert_equal 5, rows.size
    check_pair_result(rows.first, [1, 1])
    winner, conflict = check_pair(rows.fetch(1), [1, 2])
    expected_conflict = [409, { "error" => "idempotency key payload conflict" }]
    assert_equal [200, winner], conflict
    refute_equal expected_conflict, conflict

    [[1, 1, 2], [1, 2, 1], [2, 1, 1]].each_with_index do |days, index|
      row = rows.fetch(index + 2)
      responses = row.fetch("responses")
      winning = responses.find { |_, status, _| status == 201 }
      refute_nil winning
      winner_days, _, winning_body = winning
      conflicting = responses.select { |requested_days, _, _| requested_days != winner_days }
      refute_empty conflicting
      assert conflicting.all? { |_, status, body| status == 200 && body == winning_body }
      refute conflicting.all? { |_, status, body| [status, body] == expected_conflict }
    end
  end
end
