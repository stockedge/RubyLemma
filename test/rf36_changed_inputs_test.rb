# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"

class Rf36ChangedInputsTest < Minitest::Test
  CLI = ENV.fetch("RF36_TEST_CLI", File.expand_path("../bin/rubylemma", __dir__))

  def replay(command, *args)
    Dir.mktmpdir do |dir|
      %w[neutral_policy.rb leave_service.rb].each do |name|
        FileUtils.cp(File.join(__dir__, "fixtures/rf36", name), dir)
      end
      output = File.join(dir, "out")
      Open3.popen3(RbConfig.ruby, CLI, command, "--allow-execution", *args, "out", chdir: dir) do |stdin, stdout, stderr, thread|
        stdin.close
        # Both commands create their output directory after taking the snapshots.
        sleep 0.05 until File.directory?(output) || !thread.alive?
        assert thread.alive?, "replay ended before the edit"
        yield dir
        log = stdout.read + stderr.read
        report = JSON.parse(File.binread(File.join(output, "report.json")))
        assert_equal 1, thread.value.exitstatus, log
        assert_equal false, report.fetch("normative_approved")
        report
      end
    end
  end

  def test_policy_saved_during_replay
    report = replay("replay-leave", "neutral_policy.rb") do |dir|
      File.binwrite(File.join(dir, "neutral_policy.rb"), "raise 'edited'")
    end
    assert report.fetch("runs").all? { |row| row.fetch("complete") }
    assert_equal ["policy"], report.fetch("changed_inputs")
    assert_equal false, report.fetch("execution_complete")
  end

  def test_service_removed_during_native_replay
    report = replay("replay-native-leave", "--policy", "neutral_policy.rb", "--service", "leave_service.rb") do |dir|
      File.unlink(File.join(dir, "leave_service.rb"))
    end
    assert_equal "matched", report.dig("external_policy", "database", "status")
    assert_equal ["service"], report.fetch("changed_inputs")
    assert_equal "incomplete", report.fetch("status")
  end
end
