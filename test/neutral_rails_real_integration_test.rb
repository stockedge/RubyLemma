# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"

class NeutralRailsRealIntegrationTest < Minitest::Test
  APP_ROOT = File.expand_path("fixtures/rails_demo/neutral_rails_consumer", __dir__)

  def test_rack_requests_preserve_authorization_database_and_replay_behavior
    Dir.mktmpdir("neutral-real-rails") do |parent|
      app_root = File.join(parent, "app")
      FileUtils.cp_r(APP_ROOT, app_root)
      script = <<~'RUBY'
        require "json"
        require "rack/mock"
        require File.join(Dir.pwd, "config/environment")

        ApplicationController.define_method(:current_user) do
          User.find_by(id: request.get_header("HTTP_X_ACTOR_ID"))
        end
        db = ActiveRecord::Base.connection_db_config.database
        abort "unexpected database" unless File.expand_path(db) == Rails.root.join("db/neutral_consumer_test.sqlite3").to_s
        load Rails.root.join("db/schema.rb")
        Tenant.create!(key: "tenant_a")
        Tenant.create!(key: "tenant_b")
        User.create!(id: 1, tenant_key: "tenant_a", role: "member", name: "Requester")
        User.create!(id: 2, tenant_key: "tenant_a", role: "manager", name: "Manager")
        User.create!(id: 4, tenant_key: "tenant_b", role: "manager", name: "Foreign manager")
        ApprovalRequest.create!(id: 100, tenant_key: "tenant_a", requester_id: 1,
                                amount: 2, status: "pending")

        rack = Rack::MockRequest.new(Rails.application)
        denied = rack.post("/requests/100/approve", "HTTP_X_ACTOR_ID" => "4")
        denied_state = [ApprovalRequest.find(100).status, AuditEvent.count]
        sync = lambda do |actor|
          rack.post("/syncs", "HTTP_X_ACTOR_ID" => actor,
                    params: { request_id: 100 })
        end
        exceptions = []
        trace = TracePoint.new(:raise) do |event|
          error = event.raised_exception
          exceptions << error.class.name if error.is_a?(SyncService::NotApprovedError)
        end
        conflict = trace.enable { sync.call("2") }
        premature = [exceptions, conflict.status, JSON.parse(conflict.body)]
        premature_state = [SyncRecord.count, AuditEvent.count, ApprovalRequest.find(100).status]
        first = rack.post("/requests/100/approve", "HTTP_X_ACTOR_ID" => "2")
        replay = rack.post("/requests/100/approve", "HTTP_X_ACTOR_ID" => "2")
        approval_audits = AuditEvent.count
        sync_attempts = %w[4 1 2 2].map do |actor|
          response = sync.call(actor)
          body = JSON.parse(response.body) unless response.body.empty?
          [response.status, body, SyncRecord.count, AuditEvent.count]
        end
        created = rack.post("/requests", "HTTP_X_ACTOR_ID" => "1",
                            params: { tenant_key: "tenant_a", amount: "17" })
        puts JSON.generate(
          rails_version: Rails.version, sqlite_version: SQLite3::SQLITE_VERSION,
          premature: premature, premature_state: premature_state, sync_attempts: sync_attempts,
          created: [created.status, JSON.parse(created.body)],
          requests: ApprovalRequest.order(:id).pluck(:id, :requester_id, :amount, :status),
          syncs: SyncRecord.pluck(:id, :tenant_key, :request_id, :status),
          events: AuditEvent.order(:id).pluck(:event, :tenant_key, :actor_id, :request_id),
          denied_status: denied.status,
          denied_state: denied_state,
          first_status: first.status,
          first_body: JSON.parse(first.body),
          replay_status: replay.status,
          replay_body: JSON.parse(replay.body),
          final_status: ApprovalRequest.find(100).status,
          approved_by_id: ApprovalRequest.find(100).approved_by_id,
          audit_count: approval_audits
        )
      RUBY
      env = { "DATABASE_URL" => nil, "BUNDLE_GEMFILE" => File.join(app_root, "Gemfile"), "RAILS_ENV" => "test" }
      stdout, stderr, status = Open3.capture3(env, RbConfig.ruby, "-rbundler/setup", "-",
                                               chdir: app_root, stdin_data: script)
      assert status.success?, "real Rails child failed (#{status.exitstatus}): #{stderr}\n#{stdout}"
      refute_empty stdout.strip, stderr
      observation = JSON.parse(stdout.lines.last)
      assert_equal 403, observation.fetch("denied_status")
      assert_equal ["pending", 0], observation.fetch("denied_state")
      assert_equal 200, observation.fetch("first_status")
      assert_equal({ "request_id" => 100, "tenant_key" => "tenant_a", "status" => "approved",
                     "replayed" => false }, observation.fetch("first_body"))
      assert_equal 200, observation.fetch("replay_status")
      assert_equal true, observation.dig("replay_body", "replayed")
      assert_equal "approved", observation.fetch("final_status")
      assert_equal 2, observation.fetch("approved_by_id")
      assert_equal 1, observation.fetch("audit_count")
      assert_equal [["SyncService::NotApprovedError"], 409, { "error" => "conflict" }], observation.fetch("premature")
      assert_equal [0, 0, "pending"], observation.fetch("premature_state")
      synced = { "sync_id" => 1, "request_id" => 100, "tenant_key" => "tenant_a",
                 "status" => "synced", "replayed" => false }
      assert_equal [[403, nil, 0, 1], [403, nil, 0, 1], [200, synced, 1, 2],
                    [200, synced.merge("replayed" => true), 1, 2]], observation.fetch("sync_attempts")
      assert_equal [[1, "tenant_a", 100, "synced"]], observation.fetch("syncs")
      assert_equal [201, { "request_id" => 101, "tenant_key" => "tenant_a", "amount" => 17,
                           "status" => "pending" }], observation.fetch("created")
      assert_equal [[100, 1, 2, "approved"], [101, 1, 17, "pending"]], observation.fetch("requests")
      assert_equal [["approved", "tenant_a", 2, 100], ["synced", "tenant_a", 2, 100],
                    ["requested", "tenant_a", 1, 101]], observation.fetch("events")
      if (output = ENV["ML50_RAILS_REPORT"])
        File.open(output, "wbx") { |file| file.write(JSON.generate(observation)) }
      end
    end
  end
end
