# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/read_only_inventory"
require_relative "../lib/rails_formal/validation"

class ReadOnlyInventoryTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  TOOL = File.join(ROOT, "tools", "rails_inventory.rb")
  I = RailsFormal::ReadOnlyInventory

  def setup
    @temp_dirs = []
  end

  def teardown
    @temp_dirs.reverse_each { |dir| FileUtils.rm_rf(dir) if File.exist?(dir) }
  end

  def with_checkout(git: true)
    dir = Dir.mktmpdir("rf01-inventory")
    @temp_dirs << dir
    if git
      git(dir, "init")
      git(dir, "config", "core.autocrlf", "false")
      git(dir, "config", "user.email", "ci@example.test")
      git(dir, "config", "user.name", "CI Test")
    end
    yield dir
  end

  def git(dir, *args)
    stdout, stderr, status = Open3.capture3("git", "-C", dir, *args)
    raise "git #{args.join(' ')} failed: #{stderr}" unless status.success?

    stdout.strip
  end

  def write(dir, relative, content)
    path = File.join(dir, relative)
    FileUtils.mkdir_p(File.dirname(path))
    File.write(path, content)
    path
  end

  def test_checkout_identity_ignores_foreign_git_environment
    with_checkout do |root|
      with_checkout do |other|
        [root, other].each_with_index do |dir, index|
          write(dir, "policy.rb", "true")
          git(dir, "add", "policy.rb")
          git(dir, "commit", "-m", "policy #{index}")
        end
        head = git(root, "rev-parse", "HEAD")
        foreign = git(other, "rev-parse", "HEAD")
        refute_equal head, foreign
        write(root, "extra.rb", "false")
        env = { "GIT_DIR" => File.join(other, ".git"), "GIT_WORK_TREE" => other,
                "GIT_INDEX_FILE" => File.join(other, ".git/index") }
        code = <<~'RUBY'
          require_relative "lib/rails_formal/read_only_inventory"
          require_relative "lib/rails_formal/leave_replay"
          root = ARGV.fetch(0)
          state = RailsFormal::ReadOnlyInventory.repository_state(root)
          revision = RailsFormal::LeaveReplay.source_revision(File.join(root, "policy.rb"), "true")
          puts JSON.generate([state["commit"], state["dirty"], revision])
        RUBY
        out, err, status = Open3.capture3(env, RbConfig.ruby, "-e", code, root, chdir: ROOT)
        assert status.success?, err
        assert_equal [head, true, head], JSON.parse(out)
      end
    end
  end

  def test_replaced_blob_does_not_identify_modified_bytes_as_committed
    require_relative "../lib/rails_formal/leave_replay"
    with_checkout do |root|
      file = write(root, "policy.rb", "true")
      git(root, "add", "policy.rb")
      git(root, "commit", "-m", "original")
      head = git(root, "rev-parse", "HEAD")
      original = git(root, "rev-parse", "HEAD:policy.rb")
      write(root, "policy.rb", "false")
      replacement = git(root, "hash-object", "-w", "policy.rb")
      git(root, "replace", original, replacement)
      assert_equal "false", git(root, "cat-file", "blob", "HEAD:policy.rb")
      assert_equal "unknown", RailsFormal::LeaveReplay.source_revision(file, File.binread(file))
      write(root, "policy.rb", "true")
      assert_equal head, RailsFormal::LeaveReplay.source_revision(file, File.binread(file))
    end
  end

  def populate(dir)
    write(dir, "Gemfile", "source \"https://rubygems.org\"\ngem \"rails\"\n")
    write(dir, "Gemfile.lock", <<~LOCK)
      GEM
        remote: https://rubygems.org/
        specs:
          rails (8.0.5.2)
          rack (3.2.9)

      PLATFORMS
        ruby

      DEPENDENCIES
        rails
    LOCK
    write(dir, "config/application.rb", "class Application; end\n")
    write(dir, "config/routes.rb", <<~RUBY)
      Rails.application.routes.draw do
        get "/orders", to: "orders#index"
        post "/orders", to: "orders#create"
      end
    RUBY
    write(dir, "config/database.yml", "test:\n  adapter: sqlite3\n  database: db/test.sqlite3\n")
    write(dir, "app/models/order.rb", <<~RUBY)
      class Order
        before_save :normalize
        def normalize; end
      end
    RUBY
    write(dir, "app/policies/order_policy.rb", "class OrderPolicy; end\n")
    write(dir, "app/services/payment_service.rb", "class PaymentService; end\n")
    write(dir, "app/jobs/sync_job.rb", "class SyncJob; end\n")
    write(dir, "app/controllers/orders_controller.rb", <<~RUBY)
      class OrdersController
        before_action :authenticate
      end
    RUBY
    write(dir, "db/schema.rb", "ActiveRecord::Schema.define do\nend\n")
    write(dir, "db/migrate/20261215000001_create_orders.rb", "class CreateOrders; end\n")
    write(dir, "spec/order_spec.rb", "RSpec.describe Order do\nend\n")
    write(dir, "test/order_test.rb", "class OrderTest; end\n")
    write(dir, "sig/order.rbs", "class Order\n  def normalize: () -> void\nend\n")
    write(dir, "app/views/orders/index.html.erb", "<h1>Orders</h1>\n")
    write(dir, "README.md", "# Neutral fixture\n")
    write(dir, "app/models/broken.rb", "class Broken\n")
    write(dir, "app/models/dynamic_model.rb", <<~RUBY)
      class DynamicModel
        define_method(:computed) { 1 }
      end
    RUBY
  end

  def run_cli(*args)
    Open3.capture3(RbConfig.ruby, TOOL, *args, chdir: ROOT)
  end

  def test_inventory_reports_commit_dirty_categories_declarations_and_balanced_denominators
    with_checkout do |dir|
      populate(dir)
      git(dir, "add", ".")
      git(dir, "commit", "-m", "neutral fixture")
      commit = git(dir, "rev-parse", "HEAD")

      document = I.scan(root: dir, repository: "neutral-fixture")
      RailsFormal::Validation.read_only_inventory!(document)

      assert_equal "rails_formal_read_only_inventory", document.fetch("kind")
      assert_equal "static_read_only", document.fetch("mode")
      assert_equal commit, document.dig("repository", "commit")
      assert_equal true, document.dig("repository", "git_repository")
      assert_equal false, document.dig("repository", "dirty")
      assert_equal "clean", document.dig("repository", "dirty_state")
      assert_equal true, document.dig("safety", "static_read_only")
      assert_equal false, document.dig("safety", "target_ruby_executed")
      assert_equal 0, document.dig("safety", "network_connections")
      assert_equal 0, document.dig("safety", "production_connections")
      assert_equal 0, document.dig("safety", "external_llm_calls")

      categories = document.dig("inventory", "categories")
      I::REQUIRED_CATEGORIES.each { |category| assert categories.key?(category), "missing category #{category}" }
      assert_equal 1, categories.dig("route", "files").length
      assert_equal 2, categories.dig("route", "declarations").length
      assert_equal 1, categories.dig("model", "files").count { |file| file.fetch("path") == "app/models/order.rb" }
      assert_equal 2, categories.dig("callback", "declarations").length
      assert_equal %w[before_action before_save],
                   categories.dig("callback", "declarations").map { |row| row.fetch("macro") }.sort
      assert_equal 1, categories.dig("policy", "files").length
      assert_equal 1, categories.dig("service", "files").length
      assert_equal 1, categories.dig("job", "files").length
      assert_equal 1, categories.dig("schema", "files").length
      assert_equal 1, categories.dig("migration", "files").length
      assert_equal 2, categories.dig("spec", "files").length
      assert_equal 2, categories.dig("lockfile", "files").length
      assert_equal 1, categories.dig("rbs", "files").length
      assert_equal 2, categories.dig("config", "files").length
      assert_equal %w[get post],
                   categories.dig("route", "declarations").map { |row| row.fetch("http_method") }.sort

      dynamic = categories.dig("model", "files").find { |file| file.fetch("path") == "app/models/dynamic_model.rb" }
      assert_equal "dynamic", dynamic.fetch("status")
      assert_equal ["define_method"], dynamic.fetch("dynamic_constructs").map { |row| row.fetch("construct") }
      broken = categories.dig("model", "files").find { |file| file.fetch("path") == "app/models/broken.rb" }
      assert_equal "unparsed", broken.fetch("status")
      assert_match(/prism_parse_error/, broken.fetch("reason"))

      denominators = document.fetch("denominators")
      files = denominators.fetch("files")
      assert_equal true, files.fetch("balanced")
      assert_equal files.fetch("total"),
                   files.values_at("analyzed", "unparsed", "dynamic", "out_of_scope").sum
      assert_equal 1, files.fetch("unparsed")
      assert_equal 1, files.fetch("dynamic")
      assert_equal 2, files.fetch("out_of_scope")
      assert_equal files.fetch("total"), files.fetch("categories").values.sum { |row| row.fetch("total") }
      assert_includes denominators.fetch("display"), "unparsed=1"
      assert_includes denominators.fetch("display"), "dynamic=1"
      assert_includes denominators.fetch("display"), "out_of_scope=2"
      assert_equal 4, denominators.dig("declarations", "total")
      assert_equal 2, denominators.dig("declarations", "categories", "route", "total")
      assert_equal 2, denominators.dig("declarations", "categories", "callback", "total")
      assert_equal true, denominators.dig("declarations", "balanced")

      # Report is portable and does not leak the host checkout path or VCS metadata.
      assert_equal "neutral-fixture", document.dig("repository", "name")
      refute_includes JSON.generate(document), dir
      assert document.dig("inventory", "out_of_scope").none? { |row| row.fetch("path").start_with?(".git/") }
      assert document.dig("inventory", "categories").values.flat_map { |row| row.fetch("files") }
                     .none? { |row| row.fetch("path").start_with?(".git/") }
    end
  end

  def test_reports_dirty_state_for_tracked_and_untracked_changes
    with_checkout do |dir|
      populate(dir)
      git(dir, "add", ".")
      git(dir, "commit", "-m", "neutral fixture")
      write(dir, "app/models/order.rb", "class Order\n  before_save :changed\nend\n")
      write(dir, "app/models/untracked.rb", "class Untracked; end\n")

      document = I.scan(root: dir)
      assert_equal true, document.dig("repository", "dirty")
      assert_equal "dirty", document.dig("repository", "dirty_state")
      assert_equal 2, document.dig("repository", "dirty_entry_count")
      paths = document.dig("repository", "dirty_entries").map { |row| row.fetch("path") }
      assert_includes paths, "app/models/order.rb"
      assert_includes paths, "app/models/untracked.rb"
    end
  end

  def test_static_scan_never_executes_target_ruby_or_modifies_checkout
    with_checkout do |dir|
      populate(dir)
      marker = File.join(dir, "executed.marker")
      write(dir, "app/models/execution_trap.rb", <<~RUBY)
        File.write(#{marker.inspect}, "executed")
        raise "target Ruby code must not be loaded"
      RUBY
      git(dir, "add", ".")
      git(dir, "commit", "-m", "trap fixture")
      before = git(dir, "status", "--porcelain")
      digest_before = Dir.glob(File.join(dir, "**", "*"), File::FNM_DOTMATCH)
                         .select { |path| File.file?(path) && !path.include?("#{File::SEPARATOR}.git#{File::SEPARATOR}") }
                         .map { |path| [path.delete_prefix("#{dir}/"), Digest::SHA256.file(path).hexdigest] }.sort

      document = I.scan(root: dir)

      refute File.exist?(marker), "target Ruby code was executed"
      assert_equal before, git(dir, "status", "--porcelain")
      digest_after = Dir.glob(File.join(dir, "**", "*"), File::FNM_DOTMATCH)
                        .select { |path| File.file?(path) && !path.include?("#{File::SEPARATOR}.git#{File::SEPARATOR}") }
                        .map { |path| [path.delete_prefix("#{dir}/"), Digest::SHA256.file(path).hexdigest] }.sort
      assert_equal digest_before, digest_after
      assert_equal "analyzed", document.dig("inventory", "categories", "model", "files")
                                   .find { |row| row.fetch("path") == "app/models/execution_trap.rb" }.fetch("status")
    end
  end

  def test_rejects_symlink_when_platform_permits_creating_one
    with_checkout do |dir|
      populate(dir)
      target = File.join(dir, "app/models/order.rb")
      link = File.join(dir, "app/models/link.rb")
      begin
        File.symlink(target, link)
      rescue Errno::EACCES, Errno::EPERM, NotImplementedError
        skip "symlink creation is not permitted on this platform"
      end
      error = assert_raises(I::PolicyViolation) { I.scan(root: dir) }
      assert_equal "symlink", error.code
      assert_equal "app/models/link.rb", error.path
    end
  end

  def test_rejects_secret_path_and_secret_content_without_echoing_secret
    with_checkout do |dir|
      populate(dir)
      write(dir, ".env", "OPENAI_API_KEY=sk-1234567890abcdefghijklmnop\n")
      error = assert_raises(I::PolicyViolation) { I.scan(root: dir) }
      assert_equal "secret_path", error.code
      assert_equal ".env", error.path
      refute_includes error.message, "sk-1234567890"

      File.delete(File.join(dir, ".env"))
      write(dir, "config/database.yml", "production:\n  password: super_secret_db_password_198\n")
      error = assert_raises(I::PolicyViolation) { I.scan(root: dir) }
      assert_equal "secret_assignment", error.code
      assert_equal "config/database.yml", error.path
      refute_includes error.message, "super_secret_db_password_198"

      File.delete(File.join(dir, "config/database.yml"))
      write(dir, "config/application.rb", "SECRET_KEY_BASE = \"8f3a9c11d2e4b7a0c5f6d9e8b1a2c3d4\"\n")
      cli_out, cli_err, status = run_cli("--root", dir)
      assert_equal 3, status.exitstatus
      assert_empty cli_out
      assert_includes cli_err, "secret_assignment"
      refute_includes cli_err, "8f3a9c11d2e4b7a0c5f6d9e8b1a2c3d4"
    end
  end

  def test_cli_rejects_forbidden_llm_execution_and_production_options
    with_checkout do |dir|
      populate(dir)
      [
        ["--provider", "openai"], ["--send-to-llm"], ["--execute"],
        ["--run-tests"], ["--connect", "postgres://prod"], ["--production"]
      ].each do |args|
        stdout, stderr, status = run_cli("--root", dir, *args)
        assert_equal 3, status.exitstatus, "#{args.inspect} should be a policy rejection"
        assert_empty stdout
        assert_includes stderr, "rejected"
        assert_includes stderr, "forbidden_option"
      end
    end
  end

  def test_cli_help_output_and_exit_codes_and_output_outside_checkout
    stdout, stderr, status = run_cli("--help")
    assert_equal 0, status.exitstatus, stderr
    assert_includes stdout, "Usage: ruby tools/rails_inventory.rb --root CHECKOUT"
    assert_includes stdout, "never executes target Ruby code"
    assert_includes stdout, "0 success, 2 invalid input/options, 3 policy rejection, 124 timeout"

    with_checkout do |dir|
      populate(dir)
      git(dir, "add", ".")
      git(dir, "commit", "-m", "neutral fixture")
      commit = git(dir, "rev-parse", "HEAD")
      output_dir = Dir.mktmpdir("rf01-output")
      @temp_dirs << output_dir
      output = File.join(output_dir, "inventory.json")
      stdout, stderr, status = run_cli("--root", dir, "--revision", commit, "--require-revision",
                                       "--repository", "neutral", "--output", output)
      assert_equal 0, status.exitstatus, stderr
      summary = JSON.parse(stdout)
      assert_equal commit, summary.dig("repository", "commit")
      assert_equal true, summary.dig("denominators", "files", "balanced")
      assert_equal Digest::SHA256.file(output).hexdigest, summary.fetch("output_sha256")
      saved = JSON.parse(File.read(output))
      RailsFormal::Validation.read_only_inventory!(saved)
      assert_equal summary.fetch("denominators"), saved.fetch("denominators")

      stdout, stderr, status = run_cli("--root", dir, "--revision", "0" * 40)
      assert_equal 2, status.exitstatus
      assert_includes stderr, "revision mismatch"

      stdout, stderr, status = run_cli("--root", dir, "--require-revision")
      assert_equal 2, status.exitstatus
      assert_includes stderr, "requires --revision"

      stdout, stderr, status = run_cli("--root", dir, "--timeout", "0")
      assert_equal 2, status.exitstatus
      assert_includes stderr, "timeout must be a positive integer"

      stdout, stderr, status = run_cli("--root", dir, "--output", File.join(dir, "report.json"))
      assert_equal 3, status.exitstatus
      assert_empty stdout
      assert_includes stderr, "output_inside_target"
      refute File.exist?(File.join(dir, "report.json"))

      stdout, stderr, status = run_cli("--root", File.join(dir, "missing"))
      assert_equal 2, status.exitstatus
      assert_includes stderr, "does not exist"
    end
  end

  def test_cli_text_format_displays_all_denominators
    with_checkout do |dir|
      populate(dir)
      stdout, stderr, status = run_cli("--root", dir, "--format", "text")
      assert_equal 0, status.exitstatus, stderr
      assert_includes stdout, "mode: static_read_only"
      assert_includes stdout, "analyzed="
      assert_includes stdout, "unparsed=1"
      assert_includes stdout, "dynamic=1"
      assert_includes stdout, "out_of_scope=2"
      assert_includes stdout, "callback:"
    end
  end

  def test_non_git_checkout_is_reported_as_unversioned
    with_checkout(git: false) do |dir|
      populate(dir)
      document = I.scan(root: dir)
      assert_equal false, document.dig("repository", "git_repository")
      assert_nil document.dig("repository", "commit")
      assert_equal "unversioned", document.dig("repository", "dirty_state")
      assert_nil document.dig("repository", "dirty")
      assert_equal true, document.dig("denominators", "files", "balanced")
    end
  end
end
