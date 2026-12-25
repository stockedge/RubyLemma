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
        first = rack.post("/requests/100/approve", "HTTP_X_ACTOR_ID" => "2")
        replay = rack.post("/requests/100/approve", "HTTP_X_ACTOR_ID" => "2")
        puts JSON.generate(
          denied_status: denied.status,
          denied_state: denied_state,
          first_status: first.status,
          first_body: JSON.parse(first.body),
          replay_status: replay.status,
          replay_body: JSON.parse(replay.body),
          final_status: ApprovalRequest.find(100).status,
          approved_by_id: ApprovalRequest.find(100).approved_by_id,
          audit_count: AuditEvent.count
        )
      RUBY
      env = { "BUNDLE_GEMFILE" => File.join(app_root, "Gemfile"), "RAILS_ENV" => "test" }
      stdout, stderr, status = Open3.capture3(env, "bundle", "exec", RbConfig.ruby, "-e", script,
                                               chdir: app_root)
      assert status.success?, "real Rails child failed (#{status.exitstatus}): #{stderr}\n#{stdout}"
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
    end
  end
end
