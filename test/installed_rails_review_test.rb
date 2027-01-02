# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "support/local_gem_dependencies"

class InstalledRailsReviewTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  SAMPLE = File.join(ROOT, "test/fixtures/rails_demo/neutral_rails_consumer")
  CLEAN_ENV = { "RUBYOPT" => nil, "RUBYLIB" => nil, "BUNDLE_GEMFILE" => nil, "RUBYGEMS_GEMDEPS" => nil }.freeze

  def capture(dir, *argv, env: CLEAN_ENV, code: 0)
    out, err, status = Open3.capture3(env, *argv, chdir: dir)
    assert_equal code, status.exitstatus, "#{err}\n#{out[0, 500]}"
    out
  end

  def install(dir)
    home = File.join(dir, "gems")
    package = File.join(dir, "rubylemma.gem")
    capture(ROOT, RbConfig.ruby, "-S", "gem", "build", "rubylemma.gemspec", "--output", package)
    local_repo = File.join(dir, "local-gems")
    install_env = { "GEM_HOME" => home, "GEM_PATH" => home }
    staged = LocalGemDependencies.stage!(package: package, local_repo: local_repo, env: install_env)
    assert_equal 0, staged.fetch(:status).exitstatus, "#{staged.fetch(:stdout)}#{staged.fetch(:stderr)}"
    install_out, install_err, install_status = LocalGemDependencies.install!(package: package, gem_home: home,
                                                                            bindir: File.join(home, "bin"),
                                                                            local_repo: local_repo, env: install_env)
    assert_equal 0, install_status.exitstatus, "#{install_out}#{install_err}"
    File.write(File.join(dir, "activation.rb"), <<~'RUBY')
      destination = ENV.fetch("ACTIVATION_FILE")
      at_exit { File.write(destination, Gem.loaded_specs.fetch("rubylemma").full_gem_path) }
    RUBY
    home
  end

  def inspect_checkout(dir, home, app, revision, name)
    env = CLEAN_ENV.merge("GEM_HOME" => home, "GEM_PATH" => [home, *Gem.path].join(File::PATH_SEPARATOR))
    env["ACTIVATION_FILE"] = File.join(dir, "activated-#{name}")
    workspace = File.join(dir, "review-#{name}")
    out = capture(dir, RbConfig.ruby, "-r./activation.rb", "-x", File.join(home, "bin/rubylemma"),
                  "inspect-specs", app, workspace, env: env, code: 1)
    assert_equal File.realpath(File.join(home, "gems")), File.dirname(File.realpath(File.read(env.fetch("ACTIVATION_FILE"))))
    summary = JSON.parse(out)
    assert_equal "pending_review", summary.fetch("status")
    review = File.join(workspace, "review.json")
    assert_equal Digest::SHA256.file(review).hexdigest, summary.fetch("review_sha256")
    document = JSON.parse(File.binread(review))
    assert_equal "not_run", document.fetch("execution")
    assert_equal false, document.fetch("normative_approved")
    assert_equal revision, document.dig("target", "commit")
    registry = JSON.parse(File.binread(File.join(workspace, "registry.json")))
    assert_equal revision, registry.fetch("commit")
    rows = document.fetch("expectations").select { |r| r["actual"] == "ApprovalPolicy.can_approve?(foreign, pending)" }
    assert_equal 1, rows.size
    assert_equal "test/approval_test.rb", rows.first.dig("source", "path")
    assert_equal "false", rows.first.fetch("expected")
    manifest = JSON.parse(File.binread(File.join(workspace, "manifest.json")))
    assert_equal document.fetch("manifest_checksum"), manifest.fetch("manifest_checksum")
    assert_equal registry.fetch("evidence_sha256"), manifest.dig("stages", "evidence", "output_sha256")
    [registry.fetch("evidence_sha256"), JSON.parse(rows.first.fetch("expected"))]
  end

  def test_foreign_manager_denial_and_cross_tenant_write_on_separate_revisions
    Dir.mktmpdir("installed-review") do |dir|
      home = install(dir)
      app = File.join(dir, "external consumer")
      FileUtils.cp_r(SAMPLE, app)
      capture(app, "git", "init", "-q")
      policy = File.join(app, "app/verified/approval_authorization.rb")
      evidence = %w[original mutated].map do |name|
        broken = name == "mutated"
        if broken
          source = File.binread(policy)
          guard = "actor.tenant_key == request.tenant_key"
          assert_equal 1, source.scan(guard).size
          File.binwrite(policy, source.sub(guard, "true"))
        end
        capture(app, "git", "-c", "core.autocrlf=false", "add", ".")
        capture(app, "git", "-c", "user.name=Fixture", "-c", "user.email=test@example.invalid",
                "commit", "--no-gpg-sign", "-qm", name)
        revision = capture(app, "git", "rev-parse", "HEAD").strip
        digest, expected_permission = inspect_checkout(dir, home, app, revision, name)
        out = capture(ROOT, RbConfig.ruby, "tools/rails_demo.rb", "--workspace", File.join(dir, name),
                      "--consumer", app, "--allow-execution", "--real-rails", code: broken ? 1 : 0)
        report = JSON.parse(out)
        target = report.fetch("targets").fetch("neutral_consumer")
        assert_equal revision, target.dig("repository", "commit")
        assert_equal "isolated_sqlite", target.dig("execution", "runtime", "database_engine")
        assert target.dig("execution", "runtime", "network_probe", "blocked")
        row = target.fetch("paths").find { |path| path["id"] == "consumer_cross_tenant_approve_deny" }
        assert_includes row.fetch("source_spans").map { |span| span["sha256"] }, Digest::SHA256.file(policy).hexdigest
        assert_equal 403, row.dig("expected", "http_status")
        status = row.dig("observed", "http_status")
        assert_equal (broken ? 200 : 403), status
        assert_equal broken, (expected_permission != (status == 200))
        if broken
          assert_equal 1, row.dig("observed", "db_delta", "audit_events", "inserted")
          assert_includes report.fetch("counterexamples").map { |c| c["path_id"] }, row.fetch("id")
        else
          assert_equal({}, row.dig("observed", "db_delta"))
        end
        assert_empty capture(app, "git", "status", "--porcelain")
        digest
      end
      refute_equal evidence.first, evidence.last
    end
  end
end
