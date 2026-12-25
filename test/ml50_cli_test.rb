# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require "fileutils"
require_relative "ml50_test_helper"

class ML50CliTest < Minitest::Test
  include ML50TestHelper

  def run_cli(*args)
    Open3.capture3(RbConfig.ruby, File.join(root, "tools/ml50.rb"), *args, chdir: root)
  end

  def test_validate_and_check_commands_pass
    %w[validate check].each do |command|
      stdout, stderr, status = run_cli(command)
      assert status.success?, "#{command} failed: #{stdout}#{stderr}"
      assert_includes stdout, "ml50: valid"
      assert_includes stdout, "languages=50"
      assert_includes stdout, "capability_cells=200"
      assert_includes stdout, "success=0"
    end
  end

  def test_list_json_contains_fifty_languages_and_blocked_cells
    Dir.mktmpdir do |directory|
      path = File.join(directory, "matrix.json")
      stdout, stderr, status = run_cli("list", "--json", path)
      assert status.success?, "#{stdout}#{stderr}"
      document = JSON.parse(File.read(path))
      assert_equal 50, document.fetch("languages").length
      assert_equal 0, document.dig("summary", "success_cells")
      assert_equal 200, document.dig("summary", "capability_cells")
      assert_equal 8, document.dig("summary", "quickstarts", "passed")
      assert_equal 41, document.dig("summary", "quickstarts", "blocked")
    end
  end

  def test_dashboard_json_reports_the_provisional_snapshot_and_december_diff
    Dir.mktmpdir do |directory|
      path = File.join(directory, "dashboard.json")
      stdout, stderr, status = run_cli("dashboard", "--json", path)
      assert status.success?, "#{stdout}#{stderr}"
      document = JSON.parse(File.read(path))
      assert_equal "provisional", document.fetch("status")
      assert_equal "2026-08", document.fetch("observed_month")
      assert_equal 50, document.dig("summary", "languages")
      assert_equal "unapproved", document.dig("december_observation", "status")
      refute document.dig("december_observation", "applied")
      assert_equal 7, document.dig("december_observation", "diff_vs_provisional", "added").length
    end
  end

  def test_check_fails_on_a_stale_generated_matrix
    Dir.mktmpdir do |directory|
      FileUtils.mkdir_p(File.join(directory, "rails_formal"))
      FileUtils.cp_r(File.join(root, "rails_formal/ml50"), File.join(directory, "rails_formal/ml50"))
      matrix_path = File.join(directory, "rails_formal/ml50/capability_matrix.json")
      document = JSON.parse(File.read(matrix_path))
      document.fetch("summary")["success_cells"] = 200
      File.write(matrix_path, JSON.pretty_generate(document) + "\n")
      stdout, stderr, status = run_cli("check", "--root", directory)
      refute status.success?
      assert_includes "#{stdout}#{stderr}", "is stale"
    end
  end

  def test_validate_command_rejects_duplicate_ids_from_a_temporary_root
    Dir.mktmpdir do |directory|
      FileUtils.mkdir_p(File.join(directory, "rails_formal"))
      FileUtils.cp_r(File.join(root, "rails_formal/ml50"), File.join(directory, "rails_formal/ml50"))
      snapshot_path = File.join(directory, "rails_formal/ml50/snapshot.json")
      document = JSON.parse(File.read(snapshot_path))
      document.fetch("languages")[1]["ml50_id"] = "ML50-L01"
      File.write(snapshot_path, JSON.pretty_generate(document) + "\n")
      stdout, stderr, status = run_cli("validate", "--root", directory, "--allow-stale")
      refute status.success?
      assert_includes "#{stdout}#{stderr}", "ML50 IDs must be unique"
    end
  end
end
